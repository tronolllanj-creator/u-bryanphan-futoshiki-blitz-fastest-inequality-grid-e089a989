import os, sys

def solve():
    input_dir = os.environ.get('MAKEFUN_INPUT_DIR', '/input')
    output_dir = os.environ.get('MAKEFUN_OUTPUT_DIR', '/output')
    in_files = [f for f in os.listdir(input_dir) if f.endswith('.in')] if os.path.exists(input_dir) else []
    if in_files:
        in_path = os.path.join(input_dir, in_files[0])
        out_path = os.path.join(output_dir, in_files[0][:-3] + '.out')
        with open(in_path, 'rb') as f:
            data = f.read()
        os.makedirs(output_dir, exist_ok=True)
    else:
        data = sys.stdin.buffer.read()
        out_path = None

    tokens = map(int, data.split())
    try:
        T = next(tokens)
    except StopIteration:
        return

    out_lines = []
    _append_out_lines = out_lines.append
    cache = {}

    for _ in range(T):
        N = next(tokens)
        K = next(tokens)
        NN = N * N
        grid = [next(tokens) for _ in range(NN)]
        ineqs = []
        for _ in range(K):
            r1 = next(tokens)
            c1 = next(tokens)
            r2 = next(tokens)
            c2 = next(tokens)
            ineqs.append((r1 * N + c1, r2 * N + c2))

        if N not in cache:
            peers = []
            rows = [[] for _ in range(N)]
            cols = [[] for _ in range(N)]
            for i in range(NN):
                r, c = divmod(i, N)
                p = set()
                for cc in range(N):
                    p.add(r * N + cc)
                for rr in range(N):
                    p.add(rr * N + c)
                p.remove(i)
                peers.append(tuple(p))
                rows[r].append(i)
                cols[c].append(i)
            
            gt_mask = [0] * (N + 2)
            lt_mask = [0] * (N + 2)
            full_mask = (1 << (N + 1)) - 2
            for v in range(1, N + 1):
                gt_mask[v] = sum(1 << x for x in range(v + 1, N + 1))
                lt_mask[v] = sum(1 << x for x in range(1, v))
            
            cache[N] = (peers, rows, cols, gt_mask, lt_mask, full_mask)
        
        peers, rows, cols, gt_mask, lt_mask, full_mask = cache[N]

        less = [[] for _ in range(NN)]
        greater = [[] for _ in range(NN)]
        deg = [0] * NN
        for i, j in ineqs:
            less[i].append(j)
            greater[j].append(i)
            deg[i] += 1
            deg[j] += 1

        min_v = [1] * NN
        max_v = [N] * NN
        for _ in range(N):
            changed = False
            for i in range(NN):
                for j in less[i]:
                    if min_v[j] <= min_v[i]:
                        min_v[j] = min_v[i] + 1
                        changed = True
                for j in greater[i]:
                    if max_v[j] >= max_v[i]:
                        max_v[j] = max_v[i] - 1
                        changed = True
            if not changed:
                break

        init_doms = [0] * NN
        for i in range(NN):
            g = grid[i]
            lo = min_v[i]
            hi = max_v[i]
            m = 0
            for v in range(lo, hi + 1):
                m |= (1 << v)
            if g != 0:
                init_doms[i] = (1 << g) & m
            else:
                init_doms[i] = m

        def propagate(doms, queue):
            qset = set(queue)
            while queue:
                i = queue.pop(0)
                qset.discard(i)
                di = doms[i]
                if di == 0:
                    return False
                
                if di.bit_count() == 1:
                    v_bit = di
                    for p in peers[i]:
                        if doms[p] & v_bit:
                            doms[p] ^= v_bit
                            if doms[p] == 0:
                                return False
                            if p not in qset:
                                qset.add(p)
                                queue.append(p)
                
                min_i = di.bit_length() - 1
                max_i = di.bit_length() - 1
                # fast min/max
                # bit_length gives position of highest bit. For exact min/max:
                temp_di = di
                low_bit_val = temp_di & -temp_di
                min_val = low_bit_val.bit_length() - 1
                # max val
                max_val = di.bit_length() - 1

                for j in less[i]:
                    # j must be > i, so j's domain must be & gt_mask[min_val]
                    allowed = gt_mask[min_val]
                    if doms[j] & ~allowed:
                        doms[j] &= allowed
                        if doms[j] == 0:
                            return False
                        if j not in qset:
                            qset.add(j)
                            queue.append(j)
                for j in greater[i]:
                    # j must be < i, so j's domain must be & lt_mask[max_val]
                    allowed = lt_mask[max_val]
                    if doms[j] & ~allowed:
                        doms[j] &= allowed
                        if doms[j] == 0:
                            return False
                        if j not in qset:
                            qset.add(j)
                            queue.append(j)
            
            # Hidden singles
            for unit in rows + cols:
                once = 0
                twice = 0
                for idx in unit:
                    d = doms[idx]
                    twice |= once & d
                    once |= d
                hidden = once & ~twice
                if hidden:
                    singles_to_set = []
                    for idx in unit:
                        if doms[idx].bit_count() > 1 and (doms[idx] & hidden):
                            # check intersection
                            common = doms[idx] & hidden
                            while common:
                                b = common & -common
                                common ^= b
                                # find which idx has b
                                for uidx in unit:
                                    if doms[uidx] & b:
                                        singles_to_set.append((uidx, b))
                                        hidden ^= b
                                        break
                    if singles_to_set:
                        for idx, b in singles_to_set:
                            if doms[idx] != b:
                                doms[idx] = b
                                if idx not in qset:
                                    qset.add(idx)
                                    queue.append(idx)
                        return propagate(doms, queue)
            return True

        init_queue = list(range(NN))
        if not propagate(init_doms, init_queue):
            continue

        ans = None
        def search(doms):
            nonlocal ans
            if ans is not None:
                return
            
            # find MRV
            min_count = 999
            best_i = -1
            for i in range(NN):
                bc = doms[i].bit_count()
                if bc == 1:
                    continue
                if bc == 0:
                    return
                # score: bit_count - weight * degree
                score = bc
                if score < min_count:
                    min_count = score
                    best_i = i
            
            if best_i == -1:
                ans = doms
                return
            
            d = doms[best_i]
            while d:
                b = d & -d
                d ^= b
                next_doms = list(doms)
                next_doms[best_i] = b
                if propagate(next_doms, [best_i]):
                    search(next_doms)
                    if ans is not None:
                        return

        search(init_doms)

        if ans is not None:
            for r in range(N):
                row_vals = []
                for c in range(N):
                    val = ans[r * N + c].bit_length() - 1
                    row_vals.append(str(val))
                out_lines.append(' '.join(row_vals))


    output_data = '\n'.join(out_lines) + '\n'
    if out_path:
        with open(out_path, 'w') as f:
            f.write(output_data)
    else:
        sys.stdout.write(output_data)

if __name__ == '__main__':
    solve()

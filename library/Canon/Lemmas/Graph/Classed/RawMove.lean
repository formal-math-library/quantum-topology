import Canon.Lemmas.Graph.Classed.Basic

/-!
# The numbers of a multigraph with classes, and the moved graphs in closed form

A program handles a multigraph with classes through numbers: the number of its vertices and,
for every edge, the numbers of its two ends and of its class (`Graph.Classed.raw`). This file
writes the graphs `Graph.Classed.thicken k G`, `Graph.Classed.stretch k G` and
`Graph.Classed.move L G` in these numbers, without iteration.

* `Graph.Classed.rawThicken φ`: after the edges, `φ e` more copies of every edge `e`.
* `Graph.Classed.rawStretch φ`: the edge `e = (u, v)` is replaced by a path of `φ e + 1` edges
  through `φ e` new vertices, numbered from the number of the vertices on in the order of the
  edges; the first edge of the path stays at the place of `e`, the others are put after the
  edges, path after path.
* `Graph.Classed.raw_thicken`, `Graph.Classed.raw_stretch`, `Graph.Classed.raw_move`: the
  numbers of the moved graphs.
-/

namespace Graph

namespace Classed

variable {r : ℕ}

/-- The numbers of a multigraph with classes: the number of its vertices and, for every edge,
the numbers of its two ends and of its class. -/
def raw (G : Classed r) : ℕ × List (ℕ × ℕ × ℕ) :=
  (G.1, G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ)))

/-! ### The two steps on numbers -/

/-- A second edge beside the `i`-th edge, on numbers. -/
def rawDouble (i : ℕ) (H : ℕ × List (ℕ × ℕ × ℕ)) : ℕ × List (ℕ × ℕ × ℕ) :=
  (H.1, H.2 ++ (H.2[i]?).toList)

/-- The `i`-th edge cut in two by a new vertex, on numbers. -/
def rawSubdivide (i : ℕ) (H : ℕ × List (ℕ × ℕ × ℕ)) : ℕ × List (ℕ × ℕ × ℕ) :=
  match H.2[i]? with
  | none => H
  | some e => (H.1 + 1, H.2.set i (e.1, H.1, e.2.2) ++ [(e.2.1, H.1, e.2.2)])

/-- The numbers of the graph with a second edge beside the `i`-th edge. -/
theorem raw_double (i : ℕ) (G : Classed r) : (G.double i).raw = rawDouble i G.raw := by
  unfold double raw rawDouble
  dsimp only
  rw [List.map_append, List.getElem?_map]
  cases G.2[i]? <;> rfl

/-- The numbers of the graph with the `i`-th edge cut in two. -/
theorem raw_subdivide (i : ℕ) (G : Classed r) : (G.subdivide i).raw = rawSubdivide i G.raw := by
  unfold subdivide raw rawSubdivide
  dsimp only
  rw [List.getElem?_map]
  cases h : G.2[i]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some, List.map_append, List.map_set, List.map_map, List.map_cons,
      List.map_nil, Fin.val_last, Fin.val_castSucc, Prod.mk.injEq, true_and]
    rfl

/-- The numbers of a graph made by steps iterated along a list of places are made by the steps
on numbers. -/
theorem raw_foldl_iterate {op : ℕ → Classed r → Classed r}
    {rop : ℕ → ℕ × List (ℕ × ℕ × ℕ) → ℕ × List (ℕ × ℕ × ℕ)}
    (h : ∀ i G, (op i G).raw = rop i G.raw) (t : ℕ → ℕ) (l : List ℕ) (G : Classed r) :
    (l.foldl (fun H i => (op i)^[t i] H) G).raw = l.foldl (fun H i => (rop i)^[t i] H) G.raw := by
  induction l generalizing G with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    exact (Function.Semiconj.iterate_right (f := raw) (h i) (t i)) G

/-! ### Parallel edges in closed form -/

/-- After the edges, `φ e` more copies of every edge `e`, in the order of the edges. -/
def rawThicken (φ : ℕ × ℕ × ℕ → ℕ) (H : ℕ × List (ℕ × ℕ × ℕ)) : ℕ × List (ℕ × ℕ × ℕ) :=
  (H.1, H.2 ++ H.2.flatMap fun e => List.replicate (φ e) e)

/-- The step of a second edge beside the `i`-th edge, made `s` times, puts `s` copies of that
edge at the end. -/
theorem iterate_rawDouble (i s N : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    (rawDouble i)^[s] (N, L) = (N, L ++ (L[i]?).toList.flatMap (List.replicate s)) := by
  induction s with
  | zero =>
    cases L[i]? <;> simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold rawDouble
    dsimp only
    cases h : L[i]? with
    | none => simp [h]
    | some e =>
      have hi : i < L.length := (List.getElem?_eq_some_iff.1 h).1
      rw [List.getElem?_append_left hi, h]
      simp [List.replicate_succ']

/-- The steps of `Graph.Classed.thicken` on numbers give the closed form, when the number of
the steps at a place is the value of `φ` at the edge of that place. -/
theorem foldl_iterate_rawDouble (φ : ℕ × ℕ × ℕ → ℕ) (w : ℕ → ℕ) (N : ℕ) (l : List (ℕ × ℕ × ℕ))
    (hw : ∀ i e, l[i]? = some e → w i = φ e) :
    (List.range l.length).foldl (fun H i => (rawDouble i)^[w i] H) (N, l) =
      rawThicken φ (N, l) := by
  have key : ∀ m ≤ l.length, (List.range m).foldl (fun H i => (rawDouble i)^[w i] H) (N, l) =
      (N, l ++ (l.take m).flatMap fun e => List.replicate (φ e) e) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < l.length := hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hm'.le,
        iterate_rawDouble, List.getElem?_append_left hm', List.take_add_one, List.flatMap_append,
        List.getElem?_eq_getElem hm', hw m _ (List.getElem?_eq_getElem hm')]
      simp
  rw [key l.length le_rfl, List.take_length]
  rfl

/-! ### Paths in closed form -/

/-- The first edge of the path that replaces the edge `e`, when the new vertices of the path
are numbered from `M` on: the edge itself if it is not cut, and else the edge from its first
end to the last new vertex. -/
def stretchHead (φ : ℕ × ℕ × ℕ → ℕ) (M : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if φ e = 0 then e else (e.1, M + φ e - 1, e.2.2)

/-- The other edges of the path that replaces the edge `e`, when the new vertices of the path
are numbered from `M` on: the edge from the second end to the first new vertex, then the edges
between consecutive new vertices. -/
def stretchTail (φ : ℕ × ℕ × ℕ → ℕ) (M : ℕ) (e : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  if φ e = 0 then [] else
    (e.2.1, M, e.2.2) :: (List.range (φ e - 1)).map fun j => (M + j, M + j + 1, e.2.2)

/-- Every edge `e` is replaced by a path of `φ e + 1` edges through `φ e` new vertices. The new
vertices are numbered from the number of the vertices on, in the order of the edges; the first
edge of every path stays at the place of its edge, and the other edges are put after the edges,
path after path. -/
def rawStretch (φ : ℕ × ℕ × ℕ → ℕ) (H : ℕ × List (ℕ × ℕ × ℕ)) : ℕ × List (ℕ × ℕ × ℕ) :=
  (H.1 + (H.2.map φ).sum,
    ((List.range H.2.length).flatMap fun i =>
        (H.2[i]?).toList.map (stretchHead φ (H.1 + ((H.2.take i).map φ).sum))) ++
      (List.range H.2.length).flatMap fun i =>
        (H.2[i]?).toList.flatMap (stretchTail φ (H.1 + ((H.2.take i).map φ).sum)))

/-- The step that cuts the `i`-th edge `e`, made `s + 1` times: a path of `s + 2` edges through
the `s + 1` new vertices. -/
theorem iterate_rawSubdivide (i s N : ℕ) (L : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ)
    (h : L[i]? = some e) :
    (rawSubdivide i)^[s + 1] (N, L) =
      (N + (s + 1), L.set i (e.1, N + s, e.2.2) ++
        (e.2.1, N, e.2.2) :: (List.range s).map fun j => (N + j, N + j + 1, e.2.2)) := by
  have hi : i < L.length := (List.getElem?_eq_some_iff.1 h).1
  induction s with
  | zero =>
    rw [Function.iterate_one]
    unfold rawSubdivide
    simp only [h]
    rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    have hi' : i < (L.set i (e.1, N + s, e.2.2)).length := by
      rw [List.length_set]
      exact hi
    have h' : (L.set i (e.1, N + s, e.2.2) ++
        (e.2.1, N, e.2.2) :: (List.range s).map fun j => (N + j, N + j + 1, e.2.2))[i]? =
        some (e.1, N + s, e.2.2) := by
      rw [List.getElem?_append_left hi', List.getElem?_set_self hi]
    unfold rawSubdivide
    simp only [h']
    rw [List.set_append_left _ _ hi', List.set_set, List.range_succ, List.map_append,
      List.append_assoc]
    rfl

/-- One round of the steps of `Graph.Classed.stretch` on numbers: the `m`-th edge `e`, at its
place after `m` first edges of paths and before the other edges, is replaced by its path. -/
theorem iterate_rawSubdivide_append (φ : ℕ × ℕ × ℕ → ℕ) (M : ℕ) (e : ℕ × ℕ × ℕ)
    (A R B : List (ℕ × ℕ × ℕ)) :
    (rawSubdivide A.length)^[φ e] (M, A ++ (e :: R ++ B)) =
      (M + φ e, (A ++ [stretchHead φ M e]) ++ (R ++ (B ++ stretchTail φ M e))) := by
  unfold stretchHead stretchTail
  rcases Nat.eq_zero_or_pos (φ e) with h0 | hpos
  · rw [h0, if_pos rfl, if_pos rfl, Function.iterate_zero, id, Nat.add_zero, List.append_nil,
      List.append_assoc, List.singleton_append, List.cons_append]
  · obtain ⟨s, hs⟩ : ∃ s, φ e = s + 1 := ⟨φ e - 1, by omega⟩
    have hne : ¬s + 1 = 0 := by omega
    have hget : (A ++ (e :: R ++ B))[A.length]? = some e := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have h1 : M + (s + 1) - 1 = M + s := by omega
    rw [hs, if_neg hne, if_neg hne, iterate_rawSubdivide _ s M _ e hget,
      List.set_append_right _ _ le_rfl, Nat.sub_self, Nat.add_sub_cancel, h1]
    simp only [List.cons_append, List.set_cons_zero, List.append_assoc, List.nil_append]

/-- The steps of `Graph.Classed.stretch` on numbers give the closed form, when the number of
the steps at a place is the value of `φ` at the edge of that place. -/
theorem foldl_iterate_rawSubdivide (φ : ℕ × ℕ × ℕ → ℕ) (w : ℕ → ℕ) (N : ℕ)
    (l : List (ℕ × ℕ × ℕ)) (hw : ∀ i e, l[i]? = some e → w i = φ e) :
    (List.range l.length).foldl (fun H i => (rawSubdivide i)^[w i] H) (N, l) =
      rawStretch φ (N, l) := by
  have key : ∀ m ≤ l.length,
      ((List.range m).flatMap fun i =>
        (l[i]?).toList.map (stretchHead φ (N + ((l.take i).map φ).sum))).length = m ∧
      (List.range m).foldl (fun H i => (rawSubdivide i)^[w i] H) (N, l) =
        (N + ((l.take m).map φ).sum,
          ((List.range m).flatMap fun i =>
              (l[i]?).toList.map (stretchHead φ (N + ((l.take i).map φ).sum))) ++
            (l.drop m ++ (List.range m).flatMap fun i =>
              (l[i]?).toList.flatMap (stretchTail φ (N + ((l.take i).map φ).sum)))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < l.length := hm
      obtain ⟨hlen, hfold⟩ := ih hm'.le
      have he : l[m]? = some l[m] := List.getElem?_eq_getElem hm'
      refine ⟨?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.length_append, hlen]
        simp [he]
      · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold,
          List.flatMap_append, List.flatMap_append, List.take_add_one, List.map_append,
          List.sum_append, hw m _ he, List.drop_eq_getElem_cons hm']
        have h := iterate_rawSubdivide_append φ (N + ((l.take m).map φ).sum) l[m]
          ((List.range m).flatMap fun i =>
            (l[i]?).toList.map (stretchHead φ (N + ((l.take i).map φ).sum)))
          (l.drop (m + 1))
          ((List.range m).flatMap fun i =>
            (l[i]?).toList.flatMap (stretchTail φ (N + ((l.take i).map φ).sum)))
        rw [hlen] at h
        rw [h]
        simp [he, Nat.add_assoc]
  obtain ⟨-, h⟩ := key l.length le_rfl
  rw [h, List.take_length, List.drop_length, List.nil_append]
  rfl

/-! ### The numbers of the moved graphs -/

/-- The number of the steps at the `i`-th edge of a graph, for a function `k` of the classes
that is `k'` on the numbers of the classes. -/
theorem weight_sub_one_eq (G : Classed r) (k : Fin r → ℕ) (k' : ℕ → ℕ)
    (hk : ∀ c : Fin r, k' c = k c) (i : ℕ) (e : ℕ × ℕ × ℕ) (h : G.raw.2[i]? = some e) :
    G.weight k i - 1 = k' e.2.2 - 1 := by
  unfold raw at h
  rw [List.getElem?_map] at h
  unfold weight
  cases h' : G.2[i]? with
  | none =>
    rw [h'] at h
    exact absurd h (by simp)
  | some e₀ =>
    rw [h', Option.map_some, Option.some.injEq] at h
    rw [Option.map_some, Option.getD_some, ← h, hk]

/-- **The numbers of the graph with parallel edges**: after the edges of `G`, `k c - 1` more
copies of every edge of class `c`. -/
theorem raw_thicken (k : Fin r → ℕ) (k' : ℕ → ℕ) (hk : ∀ c : Fin r, k' c = k c)
    (G : Classed r) : (G.thicken k).raw = rawThicken (fun e => k' e.2.2 - 1) G.raw := by
  have hlen : G.2.length = G.raw.2.length := by
    unfold raw
    rw [List.length_map]
  unfold thicken
  rw [raw_foldl_iterate raw_double, hlen]
  exact foldl_iterate_rawDouble _ _ G.raw.1 G.raw.2 (weight_sub_one_eq G k k' hk)

/-- **The numbers of the graph with paths**: every edge of class `c` of `G` is replaced by a
path of `k c` edges, as `Graph.Classed.rawStretch` writes it. -/
theorem raw_stretch (k : Fin r → ℕ) (k' : ℕ → ℕ) (hk : ∀ c : Fin r, k' c = k c)
    (G : Classed r) : (G.stretch k).raw = rawStretch (fun e => k' e.2.2 - 1) G.raw := by
  have hlen : G.2.length = G.raw.2.length := by
    unfold raw
    rw [List.length_map]
  unfold stretch
  rw [raw_foldl_iterate raw_subdivide, hlen]
  exact foldl_iterate_rawSubdivide _ _ G.raw.1 G.raw.2 (weight_sub_one_eq G k k' hk)

/-- A list of uniform moves on numbers: `(false, k)` puts `k - 1` more copies of every edge,
`(true, k)` replaces every edge by a path of `k` edges. -/
def rawMove (L : List (Bool × ℕ)) (H : ℕ × List (ℕ × ℕ × ℕ)) : ℕ × List (ℕ × ℕ × ℕ) :=
  L.foldl (fun H op =>
    if op.1 then rawStretch (fun _ => op.2 - 1) H else rawThicken (fun _ => op.2 - 1) H) H

/-- **The numbers of the graph after a list of uniform moves.** -/
theorem raw_move (L : List (Bool × ℕ)) (G : Classed r) : (G.move L).raw = rawMove L G.raw := by
  unfold move rawMove
  induction L generalizing G with
  | nil => rfl
  | cons op L ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    by_cases h : op.1 = true
    · rw [if_pos h, if_pos h]
      exact raw_stretch (fun _ => op.2) (fun _ => op.2) (fun _ => rfl) G
    · rw [if_neg h, if_neg h]
      exact raw_thicken (fun _ => op.2) (fun _ => op.2) (fun _ => rfl) G

end Classed

end Graph

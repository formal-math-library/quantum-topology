import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.PlanarEdgeList
import Canon.Lemmas.Graph.PlaneFrontier
import Canon.Lemmas.Graph.Transfer.Basic

/-!
# The multigraph of a word of neighbour letters is planar

A word of letters over a row of sites `Fin m` builds a layered multigraph
(`Graph.Transfer.wordEdges`). When every edge letter of the word acts on two sites that are
neighbours in the row, the multigraph is planar: it is drawn layer by layer below a frontier
that carries the present vertices of the sites in the order of the row, and every letter is
one, two or three steps of the calculus of `Graph.IsPlaneFrontier`.

* `Graph.Transfer.Letter.IsNeighbour`: the letters that act on neighbouring sites.
* `Graph.IsPlaneFrontier.edge_ofFn`, `Graph.IsPlaneFrontier.lift_ofFn`,
  `Graph.IsPlaneFrontier.cut_ofFn`: the three letters on a frontier that is the list of the
  values of a function on the row.
* `Graph.Transfer.exists_isPlaneFrontier_edgesFrom`: the invariant of the recursion
  `Graph.Transfer.edgesFrom`.
* `Graph.Transfer.isPlanarInstance_toSym_of_wordEdges`: a multigraph with classes whose edges
  are those of a word of neighbour letters is a planar instance.
* `Graph.Transfer.isPlanarInstance_toSym_of_edgesFrom_val`: the same for a word that starts
  with every site on a vertex of its own.
-/

namespace Graph

section Row

variable {α : Type*} {m n : ℕ}

/-- The list of the values of a function on `Fin m`, cut at the place `i`. -/
theorem ofFn_eq_take_append_cons_drop (g : Fin m → α) (i : Fin m) :
    List.ofFn g = (List.ofFn g).take i ++ g i :: (List.ofFn g).drop (i + 1) := by
  have hi : (i : ℕ) < (List.ofFn g).length := by simp
  conv_lhs => rw [← List.take_append_drop i (List.ofFn g), List.drop_eq_getElem_cons hi]
  simp

/-- The list of the values of a function on `Fin m` after one value is changed. -/
theorem ofFn_update_eq_take_append_cons_drop (g : Fin m → α) (i : Fin m) (v : α) :
    List.ofFn (Function.update g i v) =
      (List.ofFn g).take i ++ v :: (List.ofFn g).drop (i + 1) := by
  have hi : (i : ℕ) < (List.ofFn g).length := by simp
  have h := List.set_eq_take_append_cons_drop (l := List.ofFn g) (i := i) (a := v)
  rw [if_pos hi] at h
  rw [← h]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply]
    by_cases hk : (i : ℕ) = k
    · rw [if_pos hk, if_pos (Fin.ext hk.symm)]
    · rw [if_neg hk, if_neg fun h' => hk (congrArg Fin.val h').symm]

/-- The list of the values of a function on `Fin m`, cut at two neighbouring places. -/
theorem ofFn_eq_take_append_cons_cons_drop (g : Fin m → α) {i j : Fin m}
    (hij : (j : ℕ) = i + 1) :
    List.ofFn g = (List.ofFn g).take i ++ g i :: g j :: (List.ofFn g).drop (i + 2) := by
  have hm : (i : ℕ) + 1 < m := by
    have := j.isLt
    omega
  have hj : (i : ℕ) + 1 < (List.ofFn g).length := by simpa using hm
  conv_lhs => rw [ofFn_eq_take_append_cons_drop g i, List.drop_eq_getElem_cons hj]
  have hj' : j = ⟨(i : ℕ) + 1, hm⟩ := Fin.ext hij
  rw [hj']
  simp

namespace IsPlaneFrontier

variable {es : List (Fin n × Fin n)}

/-- An edge between the vertices of two sites that follow each other in the row may be added
to a multigraph that is plane with the frontier of the vertices of the sites. -/
theorem edge_ofFn {g : Fin m → Fin n} {i j : Fin m} (hij : (j : ℕ) = i + 1)
    (h : IsPlaneFrontier es (List.ofFn g)) :
    IsPlaneFrontier (es ++ [(g i, g j)]) (List.ofFn g) := by
  rw [ofFn_eq_take_append_cons_cons_drop g hij] at h ⊢
  exact h.edge

/-- A site may be put on a vertex `v` that meets no edge and carries no site. -/
theorem cut_ofFn {g : Fin m → Fin n} (i : Fin m) {v : Fin n} (hv : v ∉ List.ofFn g)
    (hv' : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) (h : IsPlaneFrontier es (List.ofFn g)) :
    IsPlaneFrontier es (List.ofFn (Function.update g i v)) := by
  rw [ofFn_update_eq_take_append_cons_drop]
  rw [ofFn_eq_take_append_cons_drop g i] at h hv
  refine h.drop.fresh (fun hh => hv ?_) hv'
  rcases List.mem_append.1 hh with hh | hh
  · exact List.mem_append_left _ hh
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hh)

/-- A site may be put on a vertex `v` that meets no edge and carries no site, with an edge from
its old vertex to `v`. -/
theorem lift_ofFn {g : Fin m → Fin n} (i : Fin m) {v : Fin n} (hv : v ∉ List.ofFn g)
    (hv' : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) (h : IsPlaneFrontier es (List.ofFn g)) :
    IsPlaneFrontier (es ++ [(g i, v)]) (List.ofFn (Function.update g i v)) := by
  rw [ofFn_update_eq_take_append_cons_drop]
  rw [ofFn_eq_take_append_cons_drop g i] at h hv
  have k1 : IsPlaneFrontier es
      (((List.ofFn g).take i ++ [g i]) ++ v :: (List.ofFn g).drop (i + 1)) :=
    IsPlaneFrontier.fresh (by simpa using h) (by simpa using hv) hv'
  rw [List.append_assoc, List.singleton_append] at k1
  exact k1.edge.drop

end IsPlaneFrontier

/-- The multigraph without edges is plane with a frontier that repeats one vertex. -/
theorem isPlaneFrontier_nil_replicate (u : Fin n) (k : ℕ) :
    IsPlaneFrontier ([] : List (Fin n × Fin n)) (List.replicate k u) := by
  induction k with
  | zero => exact isPlaneFrontier_nil n
  | succ k ih =>
    cases k with
    | zero =>
      exact (isPlaneFrontier_nil n).fresh (l₁ := []) (l₂ := []) List.not_mem_nil
        fun e he => absurd he List.not_mem_nil
    | succ k => exact ih.dup (l₁ := [])

/-- The multigraph without edges is plane with a frontier of pairwise different vertices. -/
theorem isPlaneFrontier_nil_ofFn {g : Fin m → Fin n} (hg : Function.Injective g) :
    IsPlaneFrontier ([] : List (Fin n × Fin n)) (List.ofFn g) := by
  induction m with
  | zero => exact isPlaneFrontier_nil n
  | succ m ih =>
    have h := ih (hg.comp (Fin.castSucc_injective m))
    rw [List.ofFn_succ', List.concat_eq_append]
    rw [← List.append_nil (List.ofFn (g ∘ Fin.castSucc))] at h
    refine h.fresh ?_ fun e he => absurd he List.not_mem_nil
    rw [List.append_nil]
    intro hh
    obtain ⟨k, hk⟩ := (List.mem_ofFn' _ _).1 hh
    exact (Fin.castSucc_lt_last k).ne (hg hk)

end Row

namespace Transfer

variable {ι : Type*} {m n : ℕ}

/-- A letter over the row of sites `Fin m` is a neighbour letter when it is a new vertex over a
site, or an edge between two sites that are neighbours in the row, in either order. -/
def Letter.IsNeighbour : Letter (Fin m) ι → Prop
  | .edge i j _ => (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  | .lift _ _ => True
  | .cut _ => True

/-- **The invariant of the recursion for the edges of a word.** Let `N` vertices be there, the
site `s` on the vertex `g s`, and let the multigraph of the edges `es` so far be plane with the
frontier of the vertices of the sites in the order of the row. Then the edges that a word of
neighbour letters adds can be written, each with its two ends in a suitable order, as a list
`es'` such that the multigraph of `es ++ es'` is plane with the empty frontier. -/
theorem exists_isPlaneFrontier_edgesFrom (w : List (Letter (Fin m) ι))
    (hw : ∀ l ∈ w, l.IsNeighbour) (N : ℕ) (f : Fin m → ℕ) (g : Fin m → Fin n)
    (hg : ∀ i, (g i : ℕ) = f i) (hf : ∀ i, f i < N) (hN : N + newVertices w ≤ n)
    (es : List (Fin n × Fin n)) (hes : ∀ e ∈ es, (e.1 : ℕ) < N ∧ (e.2 : ℕ) < N)
    (h : IsPlaneFrontier es (List.ofFn g)) :
    ∃ es' : List (Fin n × Fin n),
      es'.map (fun p => s((p.1 : ℕ), (p.2 : ℕ))) =
          (edgesFrom w N f).map (fun e => s(e.1, e.2.1)) ∧
        IsPlaneFrontier (es ++ es') [] := by
  induction w generalizing N f g es with
  | nil =>
    have hdrop : ∀ F : List (Fin n), IsPlaneFrontier es F → IsPlaneFrontier es [] := by
      intro F
      induction F with
      | nil => exact id
      | cons u F ih => exact fun hF => ih (hF.drop (l₁ := []))
    exact ⟨[], rfl, by rw [List.append_nil]; exact hdrop _ h⟩
  | cons l w ih =>
    have hw' : ∀ l ∈ w, l.IsNeighbour := fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    have hl : l.IsNeighbour := hw l List.mem_cons_self
    have hfresh : ∀ hNn : N < n, (⟨N, hNn⟩ : Fin n) ∉ List.ofFn g ∧
        ∀ e ∈ es, e.1 ≠ (⟨N, hNn⟩ : Fin n) ∧ e.2 ≠ ⟨N, hNn⟩ := by
      refine fun hNn => ⟨fun hh => ?_, fun e he => ⟨fun hh => ?_, fun hh => ?_⟩⟩
      · obtain ⟨k, hk⟩ := (List.mem_ofFn' _ _).1 hh
        have := hf k
        rw [← hg, hk] at this
        exact lt_irrefl N this
      · have := (hes e he).1
        rw [hh] at this
        exact lt_irrefl N this
      · have := (hes e he).2
        rw [hh] at this
        exact lt_irrefl N this
    have hg' : ∀ (i : Fin m) (hNn : N < n) (k : Fin m),
        ((Function.update g i ⟨N, hNn⟩ k : Fin n) : ℕ) = Function.update f i N k := by
      intro i hNn k
      by_cases hk : k = i
      · rw [hk, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hg]
    have hf' : ∀ (i k : Fin m), Function.update f i N k < N + 1 := by
      intro i k
      by_cases hk : k = i
      · rw [hk, Function.update_self]
        exact Nat.lt_succ_self N
      · rw [Function.update_of_ne hk]
        exact (hf k).trans (Nat.lt_succ_self N)
    have hes' : ∀ e ∈ es, (e.1 : ℕ) < N + 1 ∧ (e.2 : ℕ) < N + 1 := fun e he =>
      ⟨(hes e he).1.trans (Nat.lt_succ_self N), (hes e he).2.trans (Nat.lt_succ_self N)⟩
    cases l with
    | edge i j x =>
      have key : ∃ p : Fin n × Fin n, s((p.1 : ℕ), (p.2 : ℕ)) = s(f i, f j) ∧
          ((p.1 : ℕ) < N ∧ (p.2 : ℕ) < N) ∧ IsPlaneFrontier (es ++ [p]) (List.ofFn g) := by
        rcases hl with hl | hl
        · exact ⟨(g i, g j), by rw [hg, hg],
            ⟨by rw [hg]; exact hf i, by rw [hg]; exact hf j⟩, h.edge_ofFn hl⟩
        · exact ⟨(g j, g i), by rw [hg, hg]; exact Sym2.eq_swap,
            ⟨by rw [hg]; exact hf j, by rw [hg]; exact hf i⟩, h.edge_ofFn hl⟩
      obtain ⟨p, hp, hpN, hplane⟩ := key
      obtain ⟨es', h1, h2⟩ := ih hw' N f g hg hf hN (es ++ [p]) (fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact hes e he
        · rw [List.mem_singleton] at he
          rw [he]
          exact hpN) hplane
      refine ⟨p :: es', ?_, ?_⟩
      · change s((p.1 : ℕ), (p.2 : ℕ)) :: es'.map (fun p => s((p.1 : ℕ), (p.2 : ℕ))) =
          s(f i, f j) :: (edgesFrom w N f).map fun e => s(e.1, e.2.1)
        rw [hp, h1]
      · rwa [List.append_assoc, List.singleton_append] at h2
    | lift i x =>
      have hN' : N + 1 + newVertices w ≤ n := by
        have : N + (newVertices w + 1) ≤ n := hN
        omega
      have hNn : N < n := by omega
      obtain ⟨es', h1, h2⟩ := ih hw' (N + 1) (Function.update f i N)
        (Function.update g i ⟨N, hNn⟩) (hg' i hNn) (hf' i) hN' (es ++ [(g i, ⟨N, hNn⟩)])
        (fun e he => by
          rcases List.mem_append.1 he with he | he
          · exact hes' e he
          · rw [List.mem_singleton] at he
            rw [he]
            exact ⟨by rw [hg]; exact (hf i).trans (Nat.lt_succ_self N), Nat.lt_succ_self N⟩)
        (h.lift_ofFn i (hfresh hNn).1 (hfresh hNn).2)
      refine ⟨(g i, ⟨N, hNn⟩) :: es', ?_, ?_⟩
      · change s((g i : ℕ), N) :: es'.map (fun p => s((p.1 : ℕ), (p.2 : ℕ))) =
          s(f i, N) :: (edgesFrom w (N + 1) (Function.update f i N)).map fun e => s(e.1, e.2.1)
        rw [hg, h1]
      · rwa [List.append_assoc, List.singleton_append] at h2
    | cut i =>
      have hN' : N + 1 + newVertices w ≤ n := by
        have : N + (newVertices w + 1) ≤ n := hN
        omega
      have hNn : N < n := by omega
      exact ih hw' (N + 1) (Function.update f i N) (Function.update g i ⟨N, hNn⟩) (hg' i hNn)
        (hf' i) hN' es hes' (h.cut_ofFn i (hfresh hNn).1 (hfresh hNn).2)

/-- The multigraph of the edges that a word of neighbour letters adds to a plane start is a
planar instance: let `N` vertices be there without edges, the site `s` on the vertex `g s`, and
let the empty multigraph be plane with the frontier of these vertices in the order of the row.
Then a multigraph with classes on the `N` vertices and the new ones of the word, whose edges
are those that the word adds, is a planar instance. -/
theorem isPlanarInstance_toSym_of_edgesFrom {r : ℕ} (w : List (Letter (Fin m) (Fin r)))
    (hw : ∀ l ∈ w, l.IsNeighbour) (N : ℕ) (f : Fin m → ℕ) (hf : ∀ i, f i < N)
    (G : Classed r) (hn : G.1 = N + newVertices w) (g : Fin m → Fin G.1)
    (hg : ∀ i, (g i : ℕ) = f i)
    (hstart : IsPlaneFrontier ([] : List (Fin G.1 × Fin G.1)) (List.ofFn g))
    (hG : edgesFrom w N f = G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    IsPlanarInstance G.toSym := by
  obtain ⟨es', h1, h2⟩ := exists_isPlaneFrontier_edgesFrom w hw N f g hg hf
    (le_of_eq hn.symm) [] (fun e he => absurd he List.not_mem_nil) hstart
  rw [List.nil_append] at h2
  refine IsPlanar.toGraph_of_map_eq ?_ h2.isPlanar_of_nil
  apply List.map_injective_iff.2 (Sym2.map.injective Fin.val_injective)
  have h3 : (es'.map fun p => s(p.1, p.2)).map (Sym2.map Fin.val) =
      es'.map fun p => s((p.1 : ℕ), (p.2 : ℕ)) := by
    rw [List.map_map]
    rfl
  have h4 : ((G.toSym.2.map fun e => (e.inf, e.sup)).map fun p => s(p.1, p.2)).map
      (Sym2.map Fin.val) = G.2.map fun e => s((e.1.1 : ℕ), (e.1.2 : ℕ)) := by
    change (((G.2.map fun e => s(e.1.1, e.1.2)).map fun e => (e.inf, e.sup)).map
      fun p => s(p.1, p.2)).map (Sym2.map Fin.val) = _
    rw [List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    change s(((e.1.1 ⊓ e.1.2 : Fin G.1) : ℕ), ((e.1.1 ⊔ e.1.2 : Fin G.1) : ℕ)) =
      s((e.1.1 : ℕ), (e.1.2 : ℕ))
    rcases le_total e.1.1 e.1.2 with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    · rw [inf_eq_right.2 h, sup_eq_left.2 h]
      exact Sym2.eq_swap
  have h5 : (edgesFrom w N f).map (fun e => s(e.1, e.2.1)) =
      G.2.map fun e => s((e.1.1 : ℕ), (e.1.2 : ℕ)) := by
    rw [hG, List.map_map]
    rfl
  exact h3.trans ((h1.trans h5).trans h4.symm)

/-- **The multigraph of a word of neighbour letters is planar.** A multigraph with classes
whose vertices and edges are those of a word over the row of sites `Fin m`, every letter of
which is a neighbour letter, is a planar instance. -/
theorem isPlanarInstance_toSym_of_wordEdges {r : ℕ} (w : List (Letter (Fin m) (Fin r)))
    (hw : ∀ l ∈ w, l.IsNeighbour) (G : Classed r) (hn : G.1 = wordVertices w)
    (hG : wordEdges w = G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    IsPlanarInstance G.toSym := by
  have hpos : 0 < G.1 := by
    rw [hn]
    exact Nat.succ_pos _
  refine isPlanarInstance_toSym_of_edgesFrom w hw 1 (fun _ => 0) (fun _ => Nat.zero_lt_one) G
    (by rw [hn, wordVertices, Nat.add_comm]) (fun _ => ⟨0, hpos⟩) (fun _ => rfl) ?_ hG
  rw [List.ofFn_const]
  exact isPlaneFrontier_nil_replicate _ _

/-- **The multigraph of a word of neighbour letters that starts with every site on a vertex of
its own is planar.** A multigraph with classes whose edges are those that a word over the row
of sites `Fin m`, every letter of which is a neighbour letter, adds when the site `i` starts on
the vertex `i`, on these `m` vertices and the new ones of the word, is a planar instance. -/
theorem isPlanarInstance_toSym_of_edgesFrom_val {r : ℕ} (w : List (Letter (Fin m) (Fin r)))
    (hw : ∀ l ∈ w, l.IsNeighbour) (G : Classed r) (hn : G.1 = m + newVertices w)
    (hG : edgesFrom w m (fun i => (i : ℕ)) =
      G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    IsPlanarInstance G.toSym :=
  isPlanarInstance_toSym_of_edgesFrom w hw m (fun i => (i : ℕ)) (fun i => i.isLt) G hn
    (fun i => ⟨i, lt_of_lt_of_le i.isLt (by rw [hn]; exact Nat.le_add_right _ _)⟩)
    (fun _ => rfl) (isPlaneFrontier_nil_ofFn fun _ _ hij => Fin.ext (Fin.mk.inj hij)) hG

end Transfer

end Graph

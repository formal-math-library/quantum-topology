import Canon.Jacobi.Insertion
import Canon.Lemmas.Jacobi.Kirchhoff
import Canon.Lemmas.Jacobi.Connected

/-!
# Insertion at a vertex and the relations in the ambient diagram

The insertion of a diagram with three legs at a trivalent vertex `v` of a diagram `D` is
compatible with the moves of `D`: a transposition of two half-edges of `D` becomes the
transposition of their ends, a transposition of two slots of `v` becomes the transposition of two
legs of the inserted diagram, and a renaming of the vertices of `D` becomes a renaming. The
Kirchhoff law holds at the inserted diagram. Hence the insertion of an antisymmetric element does
not depend on the vertex inside a connected component.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V W L : Type*} [DecidableEq V]

/-- The insertion of `E` at the vertex `v` of `D` is the only diagram in which the ends of the
half-edges of `D` are paired as in `D` and the inner edges of `E` are kept. -/
theorem eq_replaceVertex (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (X : Diagram (W ⊕ {u : V // u ≠ v}) L)
    (h1 : ∀ (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L),
      X.pair (replaceVertexEnd v E x y) = replaceVertexEnd v E x (D.pair y))
    (h2 : ∀ w i w' i', E.pair (Sum.inl (w, i)) = Sum.inl (w', i') →
      X.pair (Sum.inl (Sum.inl w, i)) = Sum.inl (Sum.inl w', i')) :
    X = D.replaceVertex v E hE := by
  ext x
  rw [replaceVertex_pair]
  rcases exists_replaceVertexEnd_or v E x with ⟨y, hy⟩ | ⟨w, i, w', i', rfl, h⟩
  · rw [← hy, replaceVertexFun_replaceVertexEnd D v hE x x, h1]
  · rw [replaceVertexFun_of_vertex D v E h, h2 _ _ _ _ h]

/-- In the insertion the ends of the half-edges of `D` are paired as in `D`. -/
theorem replaceVertex_pair_replaceVertexEnd (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (x x' : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L) :
    (D.replaceVertex v E hE).pair (replaceVertexEnd v E x y) = replaceVertexEnd v E x' (D.pair y) := by
  rw [replaceVertex_pair, replaceVertexFun_replaceVertexEnd D v hE x x']

/-- In the insertion the inner edges of `E` are kept. -/
theorem replaceVertex_pair_of_vertex (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) {w w' : W} {i i' : Fin 3}
    (h : E.pair (Sum.inl (w, i)) = Sum.inl (w', i')) :
    (D.replaceVertex v E hE).pair (Sum.inl (Sum.inl w, i)) = Sum.inl (Sum.inl w', i') := by
  rw [replaceVertex_pair, replaceVertexFun_of_vertex D v E h]

/-- The end of a half-edge of `D` is not a half-edge of an inner edge of `E`. -/
theorem replaceVertexEnd_ne_of_vertex (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L) {w w' : W} {i i' : Fin 3}
    (h : E.pair (Sum.inl (w, i)) = Sum.inl (w', i')) :
    replaceVertexEnd v E x y ≠ Sum.inl (Sum.inl w, i) := by
  rcases y with ⟨u, k⟩ | m
  · by_cases hu : u = v
    · subst hu
      obtain ⟨⟨w'', i''⟩, hk⟩ := hE k
      rw [replaceVertexEnd_self _ _ _ hk]
      intro h'
      have h'' : (w'', i'') = (w, i) := by simpa using h'
      rw [← h'', ← hk, E.pair_pair] at h
      simp at h
    · rw [replaceVertexEnd_of_ne _ _ _ hu]
      simp
  · simp

variable [DecidableEq W] [DecidableEq L]

/-- A transposition of two half-edges of `D` becomes, after insertion, the transposition of
their ends. -/
theorem replaceVertex_conj_swap (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (a b : HalfEdge V L) :
    (D.conj (swap a b)).replaceVertex v E hE =
      (D.replaceVertex v E hE).conj (swap (replaceVertexEnd v E x a) (replaceVertexEnd v E x b)) := by
  symm
  refine eq_replaceVertex _ v hE _ (fun x' y => ?_) (fun w i w' i' h => ?_)
  · have hinj := replaceVertexEnd_injective (L := L) v hE x
    rw [replaceVertexEnd_congr v hE x' x, replaceVertexEnd_congr v hE x' x, map_pair, symm_swap,
      hinj.swap_apply, replaceVertex_pair_replaceVertexEnd D v hE x x, hinj.swap_apply, map_pair,
      symm_swap]
  · have h' : E.pair (Sum.inl (w', i')) = Sum.inl (w, i) := by rw [← h, E.pair_pair]
    rw [map_pair, symm_swap,
      swap_apply_of_ne_of_ne (replaceVertexEnd_ne_of_vertex v hE x a h).symm
        (replaceVertexEnd_ne_of_vertex v hE x b h).symm,
      replaceVertex_pair_of_vertex D v hE h,
      swap_apply_of_ne_of_ne (replaceVertexEnd_ne_of_vertex v hE x a h').symm
        (replaceVertexEnd_ne_of_vertex v hE x b h').symm]

omit [DecidableEq W] in
/-- The ends of the half-edges of `D` after a transposition of two legs of the inserted diagram
are the ends of the half-edges with the two corresponding slots of `v` exchanged. -/
theorem replaceVertexEnd_relabelLegs_swap (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (i j : Fin 3) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L) :
    replaceVertexEnd v (E.relabelLegs (swap i j)) x y =
      replaceVertexEnd v E x (swap (Sum.inl (v, i)) (Sum.inl (v, j)) y) := by
  rcases y with ⟨u, k⟩ | m
  · by_cases hu : u = v
    · subst hu
      have hs : swap (Sum.inl (u, i) : HalfEdge V L) (Sum.inl (u, j)) (Sum.inl (u, k)) =
          Sum.inl (u, swap i j k) := by
        have hinj : Function.Injective (fun k : Fin 3 => (Sum.inl (u, k) : HalfEdge V L)) :=
          fun a b hab => by simpa using hab
        exact hinj.swap_apply i j k
      obtain ⟨⟨w, i0⟩, hk⟩ := hE (swap i j k)
      have hk' : (E.relabelLegs (swap i j)).pair (Sum.inr k) = Sum.inl (w, i0) := by
        have := relabelLegs_pair_inr (swap i j) E (swap i j k)
        rw [swap_apply_self, hk] at this
        exact this
      rw [hs, replaceVertexEnd_self _ _ _ hk, replaceVertexEnd_self _ _ _ hk']
    · rw [swap_apply_of_ne_of_ne (by simp [hu]) (by simp [hu])]
      rw [replaceVertexEnd_of_ne _ _ _ hu, replaceVertexEnd_of_ne _ _ _ hu]
  · rfl

omit [DecidableEq V] [DecidableEq W] [DecidableEq L] in
/-- Renaming the legs keeps every leg on a trivalent vertex. -/
theorem LegsOnVertices.relabelLegs {M M' : Type*} {E : Diagram W M} (hE : E.LegsOnVertices)
    (e : M ≃ M') : (E.relabelLegs e).LegsOnVertices := by
  intro l
  obtain ⟨p, hp⟩ := hE (e.symm l)
  refine ⟨p, ?_⟩
  have := relabelLegs_pair_inr e E (e.symm l)
  rw [e.apply_symm_apply, hp] at this
  exact this

omit [DecidableEq W] in
/-- A transposition of two slots of `v` in `D` amounts to the transposition of the two
corresponding legs of the inserted diagram. -/
theorem replaceVertex_conj_swap_slots_self (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (i j : Fin 3) :
    (D.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))).replaceVertex v E hE =
      D.replaceVertex v (E.relabelLegs (swap i j)) (hE.relabelLegs _) := by
  refine eq_replaceVertex _ v (hE.relabelLegs _) _ (fun x y => ?_) (fun w k w' k' h => ?_)
  · rw [replaceVertexEnd_relabelLegs_swap v hE, replaceVertexEnd_relabelLegs_swap v hE,
      replaceVertex_pair_replaceVertexEnd _ v hE x x, map_pair, symm_swap, swap_apply_self]
  · refine replaceVertex_pair_of_vertex _ v hE ?_
    rw [relabelLegs_pair_inl] at h
    rcases hp : E.pair (Sum.inl (w, k)) with p | l
    · rw [hp] at h
      rw [← h]; rfl
    · rw [hp] at h
      exact absurd h (by rw [legEquiv, Equiv.sumCongr_apply, Sum.map_inr]; simp)

/-- The bijection between the vertices other than `v` and those other than `f v`. -/
def subtypeNeEquiv {V' : Type*} (f : V ≃ V') (v : V) : {u : V // u ≠ v} ≃ {u : V' // u ≠ f v} :=
  f.subtypeEquiv fun _ => f.injective.ne_iff.symm

omit [DecidableEq W] [DecidableEq L] in
/-- The ends of the half-edges after a renaming of the vertices of `D`. -/
theorem replaceVertexEnd_vertexEquiv {V' : Type*} [DecidableEq V'] (f : V ≃ V') (v : V)
    {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (x : HalfEdge (W ⊕ {u : V' // u ≠ f v}) L) (x' : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    (y : HalfEdge V L) :
    replaceVertexEnd (f v) E x (vertexEquiv L f y) =
      vertexEquiv L (Equiv.sumCongr (Equiv.refl W) (subtypeNeEquiv f v))
        (replaceVertexEnd v E x' y) := by
  rcases y with ⟨u, k⟩ | m
  · by_cases hu : u = v
    · subst hu
      obtain ⟨⟨w, i0⟩, hk⟩ := hE k
      rw [vertexEquiv_inl, replaceVertexEnd_self _ _ _ hk, replaceVertexEnd_self _ _ _ hk]
      rfl
    · rw [vertexEquiv_inl, replaceVertexEnd_of_ne _ _ _ hu,
        replaceVertexEnd_of_ne _ _ _ (f.injective.ne hu)]
      rfl
  · rfl

omit [DecidableEq W] [DecidableEq L] in
/-- Insertion commutes with renaming the vertices of the ambient diagram. -/
theorem replaceVertex_relabel {V' : Type*} [DecidableEq V'] (D : Diagram V L) (f : V ≃ V') (v : V)
    {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices) :
    (D.relabel f).replaceVertex (f v) E hE =
      (D.replaceVertex v E hE).relabel (Equiv.sumCongr (Equiv.refl W) (subtypeNeEquiv f v)) := by
  symm
  refine eq_replaceVertex _ (f v) hE _ (fun x y => ?_) (fun w k w' k' h => ?_)
  · obtain ⟨y, rfl⟩ := (vertexEquiv L f).surjective y
    obtain ⟨x', rfl⟩ :=
      (vertexEquiv L (Equiv.sumCongr (Equiv.refl W) (subtypeNeEquiv f v))).surjective x
    rw [replaceVertexEnd_vertexEquiv f v hE _ x', relabel, map_pair_apply,
      replaceVertex_pair_replaceVertexEnd D v hE x' x', relabel, map_pair_apply,
      replaceVertexEnd_vertexEquiv f v hE _ x']
  · have := map_pair_apply (vertexEquiv L (Equiv.sumCongr (Equiv.refl W) (subtypeNeEquiv f v)))
      (D.replaceVertex v E hE) (Sum.inl (Sum.inl w, k))
    rw [replaceVertex_pair_of_vertex D v hE h] at this
    exact this

omit [DecidableEq V] [DecidableEq W] [DecidableEq L] in
/-- Whether every leg is on a trivalent vertex does not depend on the names of the legs. -/
theorem legsOnVertices_relabelLegs_iff {M M' : Type*} {E : Diagram W M} (e : M ≃ M') :
    (E.relabelLegs e).LegsOnVertices ↔ E.LegsOnVertices := by
  refine ⟨fun h => ?_, fun h => h.relabelLegs e⟩
  have h' := h.relabelLegs e.symm
  have : (E.relabelLegs e).relabelLegs e.symm = E := by
    rw [Diagram.relabelLegs, Diagram.relabelLegs, map_map]
    have : (legEquiv W e).trans (legEquiv W e.symm) = Equiv.refl _ := by
      ext x; rcases x with p | l <;> simp [legEquiv]
    rw [this, map_refl]
  rwa [this] at h'

section cls

variable {R : Type*} [CommRing R] [Fintype V] [Fintype W]

omit [DecidableEq W] in
/-- Insertion commutes with renaming the vertices of the ambient diagram. -/
theorem insertCls_relabel_ambient {V' : Type*} [DecidableEq V'] [Fintype V'] (D : Diagram V L)
    (f : V ≃ V') (v : V) (E : Diagram W (Fin 3)) :
    insertCls R (D.relabel f) (f v) E = insertCls R D v E := by
  by_cases hE : E.LegsOnVertices
  · rw [insertCls_of_legsOnVertices _ _ hE, insertCls_of_legsOnVertices _ _ hE,
      replaceVertex_relabel, cls_relabel]
  · rw [insertCls_of_not_legsOnVertices _ _ hE, insertCls_of_not_legsOnVertices _ _ hE]

/-- A transposition of two slots of a vertex other than `v` changes the sign of the insertion at
`v`. -/
theorem insertCls_conj_swap_slots_of_ne (D : Diagram V L) {v w : V} (hw : w ≠ v)
    (E : Diagram W (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    insertCls R (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v E = - insertCls R D v E := by
  by_cases hE : E.LegsOnVertices
  · obtain ⟨⟨w0, i0⟩, -⟩ := hE 0
    rw [insertCls_of_legsOnVertices _ _ hE, insertCls_of_legsOnVertices _ _ hE,
      replaceVertex_conj_swap D v hE (Sum.inl (Sum.inl w0, i0)), replaceVertexEnd_of_ne _ _ _ hw,
      replaceVertexEnd_of_ne _ _ _ hw]
    exact cls_swap_slots _ _ hij
  · rw [insertCls_of_not_legsOnVertices _ _ hE, insertCls_of_not_legsOnVertices _ _ hE, neg_zero]

omit [DecidableEq W] in
/-- A transposition of two slots of `v` amounts to the transposition of two legs of the inserted
diagram. -/
theorem insertCls_conj_swap_slots_self (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (i j : Fin 3) :
    insertCls R (D.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) v E =
      insertCls R D v (E.relabelLegs (swap i j)) := by
  by_cases hE : E.LegsOnVertices
  · rw [insertCls_of_legsOnVertices _ _ hE, insertCls_of_legsOnVertices _ _ (hE.relabelLegs _),
      replaceVertex_conj_swap_slots_self]
  · rw [insertCls_of_not_legsOnVertices _ _ hE, insertCls_of_not_legsOnVertices]
    rwa [legsOnVertices_relabelLegs_iff]

/-- The Kirchhoff law at the inserted diagram: moving a loop vertex `n` onto the three edges at
the vertex `v` and then inserting at `v` gives classes with sum zero. -/
theorem insertCls_kirchhoff [Invertible (2 : R)] (D : Diagram V L) {v n : V} (hvn : v ≠ n)
    (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) (E : Diagram W (Fin 3)) :
    ∑ l : Fin 3, insertCls R (D.conj (swap (Sum.inl (v, l)) (Sum.inl (n, 2)))) v E = 0 := by
  classical
  by_cases hE : E.LegsOnVertices
  swap
  · simp [insertCls_of_not_legsOnVertices _ _ hE]
  obtain ⟨⟨w0, i0⟩, -⟩ := hE 0
  set x : HalfEdge (W ⊕ {u : V // u ≠ v}) L := Sum.inl (Sum.inl w0, i0) with hx
  set B := D.replaceVertex v E hE with hB
  set n' : W ⊕ {u : V // u ≠ v} := Sum.inr ⟨n, hvn.symm⟩ with hn'
  have hend : ∀ k, replaceVertexEnd (L := L) v E x (Sum.inl (n, k)) = Sum.inl (n', k) := fun k =>
    replaceVertexEnd_of_ne _ _ _ hvn.symm k
  have hloop' : B.pair (Sum.inl (n', 1)) = Sum.inl (n', 2) := by
    rw [← hend 1, hB, replaceVertex_pair_replaceVertexEnd D v hE x x, hloop, hend]
  have hterm : ∀ l : Fin 3,
      insertCls R (D.conj (swap (Sum.inl (v, l)) (Sum.inl (n, 2)))) v E =
        (B.conj (swap (replaceVertexEnd v E x (Sum.inl (v, l))) (Sum.inl (n', 2)))).cls R := fun l => by
    rw [insertCls_of_legsOnVertices _ _ hE, replaceVertex_conj_swap D v hE x, hend]
  simp only [hterm]
  set S : Finset (W ⊕ {u : V // u ≠ v}) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ with hS
  have hnS : ∀ k, (Sum.inl (n', k) : HalfEdge (W ⊕ {u : V // u ≠ v}) L) ∉ slotsOf L S := by
    intro k hk
    obtain ⟨u, hu, j, hj⟩ := mem_slotsOf.mp hk
    simp only [hS, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hu
    obtain ⟨w, rfl⟩ := hu
    simp [hn'] at hj
  -- the half-edges of the inner edges of `E`
  let P : HalfEdge (W ⊕ {u : V // u ≠ v}) L → Prop := fun h =>
    ∃ w i w' i', h = Sum.inl (Sum.inl w, i) ∧ E.pair (Sum.inl (w, i)) = Sum.inl (w', i')
  have htot : ∑ h ∈ slotsOf L S, (B.conj (swap h (Sum.inl (n', 2)))).cls R = 0 := by
    rw [sum_slotsOf]
    refine Finset.sum_eq_zero fun u hu => kirchhoff_vertex B hloop' ?_
    rintro rfl
    simp [hS, hn'] at hu
  have hint : ∑ h ∈ (slotsOf L S).filter P, (B.conj (swap h (Sum.inl (n', 2)))).cls R = 0 := by
    refine kirchhoff_sum B hloop' _ (fun h hh => ?_) (fun h => hnS 1 (Finset.mem_filter.mp h).1)
      (fun h => hnS 2 (Finset.mem_filter.mp h).1)
    rw [Finset.mem_filter] at hh ⊢
    obtain ⟨-, w, i, w', i', rfl, hp⟩ := hh
    rw [hB, replaceVertex_pair_of_vertex D v hE hp]
    refine ⟨mem_slotsOf.mpr ⟨Sum.inl w', by simp [hS], i', rfl⟩, w', i', w, i, rfl, ?_⟩
    rw [← hp, E.pair_pair]
  rw [← Finset.sum_filter_add_sum_filter_not (slotsOf L S) P, hint, zero_add] at htot
  rw [← htot]
  refine Finset.sum_bij (fun l _ => replaceVertexEnd v E x (Sum.inl (v, l))) (fun l _ => ?_)
    (fun a _ b _ hab => ?_) (fun h hh => ?_) (fun l _ => rfl)
  · obtain ⟨⟨w, i⟩, hl⟩ := hE l
    rw [replaceVertexEnd_self _ _ _ hl, Finset.mem_filter]
    refine ⟨mem_slotsOf.mpr ⟨Sum.inl w, by simp [hS], i, rfl⟩, ?_⟩
    rintro ⟨w1, i1, w', i', h1, h2⟩
    have h3 : (w, i) = (w1, i1) := by simpa using h1
    rw [← h3, ← hl, E.pair_pair] at h2
    simp at h2
  · have := replaceVertexEnd_injective (L := L) v hE x hab
    simpa using this
  · rw [Finset.mem_filter] at hh
    obtain ⟨hh1, hh2⟩ := hh
    obtain ⟨u, hu, i, rfl⟩ := mem_slotsOf.mp hh1
    simp only [hS, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hu
    obtain ⟨w, rfl⟩ := hu
    rcases hp : E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · exact absurd ⟨w, i, w', i', rfl, hp⟩ hh2
    · exact ⟨l, Finset.mem_univ _, replaceVertexEnd_self _ _ _ ((E.pair_eq_iff).mp hp).symm⟩

/-- IHX in the ambient diagram, away from the vertex of insertion. -/
theorem insertCls_ihx_ambient (D : Diagram V L) {v w x : V} (hvw : v ≠ w) (hv : v ≠ x)
    (hw : w ≠ x) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (E : Diagram W (Fin 3)) :
    insertCls R D x E =
      insertCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) x E +
        insertCls R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) x E := by
  by_cases hE : E.LegsOnVertices
  · obtain ⟨⟨w0, i0⟩, -⟩ := hE 0
    rw [insertCls_of_legsOnVertices _ _ hE, insertCls_of_legsOnVertices _ _ hE,
      insertCls_of_legsOnVertices _ _ hE, replaceVertex_conj_swap D x hE (Sum.inl (Sum.inl w0, i0)),
      replaceVertex_conj_swap D x hE (Sum.inl (Sum.inl w0, i0)), replaceVertexEnd_of_ne _ _ _ hv,
      replaceVertexEnd_of_ne _ _ _ hw, replaceVertexEnd_of_ne _ _ _ hw]
    refine cls_ihx _ (by simp [hvw]) ?_
    have := replaceVertex_pair_replaceVertexEnd D x hE (Sum.inl (Sum.inl w0, i0))
      (Sum.inl (Sum.inl w0, i0)) (Sum.inl (v, 0))
    rwa [h, replaceVertexEnd_of_ne _ _ _ hv, replaceVertexEnd_of_ne _ _ _ hw] at this
  · simp [insertCls_of_not_legsOnVertices _ _ hE]

end cls

section insertAt

variable {R : Type*} [CommRing R] [Fintype V]

omit [DecidableEq W] in
/-- Insertion of an element commutes with renaming the vertices of the ambient diagram. -/
theorem insertAt_relabel {V' : Type*} [DecidableEq V'] [Fintype V'] (D : Diagram V L)
    (f : V ≃ V') (v : V) : insertAt R (D.relabel f) (f v) = insertAt R D v :=
  Space.hom_ext fun n E => by
    rw [insertAt_of, insertAt_of, insertCls_relabel_ambient]

omit [DecidableEq W] in
/-- A transposition of two slots of a vertex other than `v` changes the sign of the insertion at
`v`. -/
theorem insertAt_conj_swap_slots_of_ne (D : Diagram V L) {v w : V} (hw : w ≠ v) {i j : Fin 3}
    (hij : i ≠ j) :
    insertAt R (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v = - insertAt R D v :=
  Space.hom_ext fun n E => by
    rw [LinearMap.neg_apply, insertAt_of, insertAt_of, insertCls_conj_swap_slots_of_ne D hw E hij]

omit [DecidableEq W] in
/-- A transposition of two slots of `v` amounts to the transposition of two legs of the inserted
element. -/
theorem insertAt_conj_swap_slots_self (D : Diagram V L) (v : V) (i j : Fin 3) :
    insertAt R (D.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) v =
      insertAt R D v ∘ₗ Space.relabelLegs R (swap i j) :=
  Space.hom_ext fun n E => by
    rw [LinearMap.comp_apply, Space.relabelLegs_of, insertAt_of, insertAt_of,
      insertCls_conj_swap_slots_self]

omit [DecidableEq W] in
/-- The Kirchhoff law at the inserted element. -/
theorem insertAt_kirchhoff [Invertible (2 : R)] (D : Diagram V L) {v n : V} (hvn : v ≠ n)
    (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) :
    ∑ l : Fin 3, insertAt R (D.conj (swap (Sum.inl (v, l)) (Sum.inl (n, 2)))) v = 0 :=
  Space.hom_ext fun m E => by
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    simp only [insertAt_of]
    exact insertCls_kirchhoff D hvn hloop E

omit [DecidableEq W] in
/-- The space of diagrams has no `2`-torsion when `2` is invertible. -/
theorem Space.eq_zero_of_add_self [Invertible (2 : R)] (x : Space R L) (h : x + x = 0) :
    x = 0 := by
  have h2 : (2 : R) • x = 0 := by rw [two_smul]; exact h
  have := congrArg (fun y => (⅟2 : R) • y) h2
  simpa [smul_smul] using this

omit [DecidableEq W] in
/-- AS in the ambient diagram for the insertion of an antisymmetric element, at any vertex. -/
theorem insertAt_conj_swap_slots (u : Space R (Fin 3))
    (hu : ∀ i j : Fin 3, i ≠ j → Space.relabelLegs R (swap i j) u = - u)
    (D : Diagram V L) (v w : V) {i j : Fin 3} (hij : i ≠ j) :
    insertAt R (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v u = - insertAt R D v u := by
  by_cases hw : w = v
  · subst hw
    rw [insertAt_conj_swap_slots_self, LinearMap.comp_apply, hu i j hij, map_neg]
  · rw [insertAt_conj_swap_slots_of_ne D hw hij, LinearMap.neg_apply]

omit [DecidableEq W] in
/-- The Kirchhoff law at an inserted element. -/
theorem insertAt_kirchhoff_apply [Invertible (2 : R)] (u : Space R (Fin 3)) (D : Diagram V L)
    {v n : V} (hvn : v ≠ n) (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) :
    ∑ l : Fin 3, insertAt R (D.conj (swap (Sum.inl (v, l)) (Sum.inl (n, 2)))) v u = 0 := by
  have := congrArg (fun g => g u) (insertAt_kirchhoff (R := R) D hvn hloop)
  simpa using this

omit [DecidableEq W] in
/-- The insertion of an antisymmetric element does not depend on the vertex inside a connected
component of the ambient diagram. -/
theorem insertAt_eq_of_linked [Invertible (2 : R)] (u : Space R (Fin 3))
    (hu : ∀ i j : Fin 3, i ≠ j → Space.relabelLegs R (swap i j) u = - u)
    (D : Diagram V L) {v w : V} (h : D.Linked (Sum.inl v) (Sum.inl w)) :
    insertAt R D v u = insertAt R D w u :=
  marked_eq_of_linked Space.eq_zero_of_add_self (fun D v => insertAt R D v u)
    (fun D f v => congrArg (fun g => g u) (insertAt_relabel D f v))
    (fun D v w _ _ hij => insertAt_conj_swap_slots u hu D v w hij)
    (fun D _ _ hvn hloop => insertAt_kirchhoff_apply u D hvn hloop) D h

omit [DecidableEq W] in
/-- The insertion of an antisymmetric element is the same at the two ends of an edge. -/
theorem insertAt_eq_of_pair [Invertible (2 : R)] (u : Space R (Fin 3))
    (hu : ∀ i j : Fin 3, i ≠ j → Space.relabelLegs R (swap i j) u = - u)
    (D : Diagram V L) {v w : V} {i j : Fin 3} (h : D.pair (Sum.inl (v, i)) = Sum.inl (w, j)) :
    insertAt R D v u = insertAt R D w u := by
  refine insertAt_eq_of_linked u hu D ?_
  have := D.linked_pair (Sum.inl (v, i))
  rwa [h] at this

omit [DecidableEq W] in
/-- IHX in the ambient diagram, away from the vertex of insertion. -/
theorem insertAt_ihx_of_ne (D : Diagram V L) {v w x : V} (hvw : v ≠ w) (hv : v ≠ x)
    (hw : w ≠ x) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    insertAt R D x =
      insertAt R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) x +
        insertAt R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) x :=
  Space.hom_ext fun n E => by
    rw [LinearMap.add_apply, insertAt_of, insertAt_of, insertAt_of,
      insertCls_ihx_ambient D hvw hv hw h E]

omit [DecidableEq W] in
/-- IHX in the ambient diagram for the insertion of an antisymmetric element, at any vertex. -/
theorem insertAt_ihx [Invertible (2 : R)] (u : Space R (Fin 3))
    (hu : ∀ i j : Fin 3, i ≠ j → Space.relabelLegs R (swap i j) u = - u)
    (D : Diagram V L) {v w : V} (hvw : v ≠ w) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (x : V) :
    insertAt R D x u =
      insertAt R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) x u +
        insertAt R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) x u := by
  have hw : insertAt R D w u =
      insertAt R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w u +
        insertAt R (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) w u :=
    marked_ihx (fun D v => insertAt R D v u)
      (fun D v w _ _ hij => insertAt_conj_swap_slots u hu D v w hij)
      (fun D _ _ hvn hloop => insertAt_kirchhoff_apply u D hvn hloop) D hvw h
  by_cases hxw : w = x
  · subst hxw
    exact hw
  by_cases hxv : v = x
  · subst hxv
    rw [insertAt_eq_of_pair u hu D h,
      insertAt_eq_of_pair u hu _ (conj_swap_pair_zero h (by decide) (by decide)),
      insertAt_eq_of_pair u hu _ (conj_swap_pair_zero h (by decide) (by decide))]
    exact hw
  · exact congrArg (fun g => g u) (insertAt_ihx_of_ne D hvw hxv hxw h)

end insertAt

end Diagram

end Jacobi

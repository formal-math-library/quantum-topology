import Canon.Lemmas.Jacobi.InsertAtConnected

/-!
# Associativity and units of the insertion at a vertex

Inserting `U` at a vertex of `E` and the result at a vertex of `D` is the same as inserting `E`
in `D` and then `U` at the corresponding vertex. Inserting the tripod changes nothing, and
inserting a diagram at the vertex of the tripod gives that diagram back.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V W Z L : Type*}

/-- The vertices of an iterated insertion, listed in two ways. -/
def insertAssocEquiv (x : V) (y : W) (Z : Type*) :
    Z ⊕ {a : W ⊕ {u : V // u ≠ x} // a ≠ Sum.inl y} ≃
      (Z ⊕ {w : W // w ≠ y}) ⊕ {u : V // u ≠ x} where
  toFun
    | Sum.inl z => Sum.inl (Sum.inl z)
    | Sum.inr ⟨Sum.inl w, h⟩ => Sum.inl (Sum.inr ⟨w, fun hw => h (by rw [hw])⟩)
    | Sum.inr ⟨Sum.inr u, _⟩ => Sum.inr u
  invFun
    | Sum.inl (Sum.inl z) => Sum.inl z
    | Sum.inl (Sum.inr w) => Sum.inr ⟨Sum.inl w.1, fun h => w.2 (Sum.inl_injective h)⟩
    | Sum.inr u => Sum.inr ⟨Sum.inr u, by simp⟩
  left_inv := by rintro (z | ⟨w | u, h⟩) <;> rfl
  right_inv := by rintro ((z | w) | u) <;> rfl

variable [DecidableEq V] [DecidableEq W]

/-- Inserting at a vertex of a diagram whose legs are on vertices gives such a diagram. -/
theorem LegsOnVertices.replaceVertex {M : Type*} {E : Diagram W M} (hE : E.LegsOnVertices) (y : W)
    {U : Diagram Z (Fin 3)} (hU : U.LegsOnVertices) : (E.replaceVertex y U hU).LegsOnVertices := by
  intro l
  obtain ⟨⟨w, i⟩, hl⟩ := hE l
  have := replaceVertex_pair_replaceVertexEnd E y hU (Sum.inr l) (Sum.inr l) (Sum.inr l)
  rw [replaceVertexEnd_inr, hl] at this
  rw [this]
  by_cases hw : w = y
  · subst hw
    obtain ⟨⟨z, j⟩, hz⟩ := hU i
    exact ⟨_, replaceVertexEnd_self _ _ _ hz⟩
  · exact ⟨_, replaceVertexEnd_of_ne _ _ _ hw i⟩

/-- The end in the iterated insertion of a half-edge at a vertex of `E`, computed in two
ways. -/
theorem insertAssoc_end (x : V) (y : W) {U : Diagram Z (Fin 3)} (hU : U.LegsOnVertices)
    (x2 : HalfEdge (Z ⊕ {a : W ⊕ {u : V // u ≠ x} // a ≠ Sum.inl y}) L)
    (x3 : HalfEdge (Z ⊕ {w : W // w ≠ y}) (Fin 3)) (w : W) (j : Fin 3)
    {a : Z ⊕ {w : W // w ≠ y}} {i : Fin 3}
    (h : replaceVertexEnd y U x3 (Sum.inl (w, j)) = Sum.inl (a, i)) :
    vertexEquiv L (insertAssocEquiv x y Z)
      (replaceVertexEnd (Sum.inl y) U x2 (Sum.inl (Sum.inl w, j))) = Sum.inl (Sum.inl a, i) := by
  by_cases hw : w = y
  · subst hw
    obtain ⟨⟨z, j'⟩, hz⟩ := hU j
    rw [replaceVertexEnd_self _ _ _ hz] at h ⊢
    have h' : (Sum.inl z, j') = (a, i) := by simpa using h
    rw [Prod.mk.injEq] at h'
    rw [← h'.1, ← h'.2]
    rfl
  · rw [replaceVertexEnd_of_ne _ _ _ hw] at h
    rw [replaceVertexEnd_of_ne _ _ _ (fun h' => hw (Sum.inl_injective h'))]
    have h' : (Sum.inr ⟨w, hw⟩, j) = (a, i) := by simpa using h
    rw [Prod.mk.injEq] at h'
    rw [← h'.1, ← h'.2]
    rfl

/-- Associativity of the insertion: inserting `U` at the vertex `y` of `E` inside `D` is
inserting `E` with `U` inserted at `y`. -/
theorem replaceVertex_replaceVertex (D : Diagram V L) (x : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (y : W) {U : Diagram Z (Fin 3)} (hU : U.LegsOnVertices) :
    ((D.replaceVertex x E hE).replaceVertex (Sum.inl y) U hU).relabel (insertAssocEquiv x y Z) =
      D.replaceVertex x (E.replaceVertex y U hU) (hE.replaceVertex y hU) := by
  obtain ⟨⟨z0, j0⟩, -⟩ := hU 0
  set x2 : HalfEdge (Z ⊕ {a : W ⊕ {u : V // u ≠ x} // a ≠ Sum.inl y}) L :=
    Sum.inl (Sum.inl z0, j0) with hx2
  set x3 : HalfEdge (Z ⊕ {w : W // w ≠ y}) (Fin 3) := Sum.inl (Sum.inl z0, j0) with hx3
  set x1 : HalfEdge (W ⊕ {u : V // u ≠ x}) L := Sum.inl (Sum.inl y, 0) with hx1
  set B1 := D.replaceVertex x E hE with hB1
  set E' := E.replaceVertex y U hU with hE'
  -- the end of a half-edge of `D`, computed in two ways
  have hend : ∀ (x4 : HalfEdge ((Z ⊕ {w : W // w ≠ y}) ⊕ {u : V // u ≠ x}) L)
      (t : HalfEdge V L), replaceVertexEnd x E' x4 t =
        vertexEquiv L (insertAssocEquiv x y Z)
          (replaceVertexEnd (Sum.inl y) U x2 (replaceVertexEnd x E x1 t)) := by
    intro x4 t
    rcases t with ⟨u, k⟩ | m
    · by_cases hu : u = x
      · subst hu
        obtain ⟨⟨w, i⟩, hk⟩ := hE k
        have hk' : E'.pair (Sum.inr k) = replaceVertexEnd y U x3 (Sum.inl (w, i)) := by
          have := replaceVertex_pair_replaceVertexEnd E y hU x3 x3 (Sum.inr k)
          rwa [replaceVertexEnd_inr, hk] at this
        obtain ⟨⟨a, i'⟩, ha⟩ := (hE.replaceVertex y hU) k
        rw [replaceVertexEnd_self _ _ _ ha, replaceVertexEnd_self _ _ _ hk]
        rw [ha] at hk'
        exact (insertAssoc_end u y hU x2 x3 w i hk'.symm).symm
      · rw [replaceVertexEnd_of_ne _ _ _ hu, replaceVertexEnd_of_ne _ _ _ hu,
          replaceVertexEnd_of_ne _ _ _ (by simp)]
        rfl
    · rfl
  refine eq_replaceVertex _ x (hE.replaceVertex y hU) _ (fun x4 t => ?_) (fun a i a' i' h => ?_)
  · rw [hend, hend, relabel, map_pair_apply, replaceVertex_pair_replaceVertexEnd B1 (Sum.inl y) hU x2 x2,
      hB1, replaceVertex_pair_replaceVertexEnd D x hE x1 x1]
  · rcases exists_replaceVertexEnd_or y U (Sum.inl (a, i) : HalfEdge (Z ⊕ {w : W // w ≠ y}) (Fin 3))
      with ⟨s, hs⟩ | ⟨z, j, z', j', hzj, hz⟩
    · -- an inner edge of `E`
      have hs3 : replaceVertexEnd y U x3 s = Sum.inl (a, i) := by
        rw [replaceVertexEnd_congr y hU x3 (Sum.inl (a, i)), hs]
      have hpair : replaceVertexEnd y U x3 (E.pair s) = Sum.inl (a', i') := by
        rw [← h, ← hs3, replaceVertex_pair_replaceVertexEnd E y hU x3 x3]
      rcases s with ⟨w, j⟩ | l
      swap
      · simp at hs3
      rcases hp : E.pair (Sum.inl (w, j)) with ⟨w', j'⟩ | l
      swap
      · rw [hp] at hpair; simp at hpair
      rw [hp] at hpair
      have e1 := insertAssoc_end (L := L) x y hU x2 x3 w j hs3
      have e2 := insertAssoc_end (L := L) x y hU x2 x3 w' j' hpair
      rw [← e1, ← e2, relabel, map_pair_apply,
        replaceVertex_pair_replaceVertexEnd B1 (Sum.inl y) hU x2 x2, hB1,
        replaceVertex_pair_of_vertex D x hE hp]
    · -- an inner edge of `U`
      have hzj' : (a, i) = (Sum.inl z, j) := by simpa using hzj
      rw [Prod.mk.injEq] at hzj'
      obtain ⟨rfl, rfl⟩ := hzj'
      have h2 : E'.pair (Sum.inl (Sum.inl z, i)) = Sum.inl (Sum.inl z', j') :=
        replaceVertex_pair_of_vertex E y hU hz
      rw [h2] at h
      have h3 : (Sum.inl z', j') = (a', i') := by simpa using h
      rw [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      have := map_pair_apply (vertexEquiv L (insertAssocEquiv x y Z))
        (B1.replaceVertex (Sum.inl y) U hU) (Sum.inl (Sum.inl z, i))
      rw [replaceVertex_pair_of_vertex B1 (Sum.inl y) hU hz] at this
      exact this

section tripod

omit [DecidableEq W] in
/-- Every leg of the tripod is on its vertex. -/
theorem tripod_legsOnVertices : tripod.LegsOnVertices := fun l => ⟨(0, l), rfl⟩

/-- The vertices after inserting the tripod at `x`: the vertex of the tripod stands for `x`. -/
def tripodInsertEquiv (x : V) : Fin 1 ⊕ {u : V // u ≠ x} ≃ V where
  toFun
    | Sum.inl _ => x
    | Sum.inr u => u.1
  invFun u := if h : u = x then Sum.inl 0 else Sum.inr ⟨u, h⟩
  left_inv := by
    rintro (i | u)
    · simp [Subsingleton.elim i 0]
    · simp [u.2]
  right_inv u := by
    by_cases h : u = x
    · simp [h]
    · simp [h]

omit [DecidableEq W] in
/-- Inserting the tripod at a vertex gives the diagram back. -/
theorem replaceVertex_tripod (D : Diagram V L) (x : V) :
    (D.replaceVertex x tripod tripod_legsOnVertices).relabel (tripodInsertEquiv x) = D := by
  set x0 : HalfEdge (Fin 1 ⊕ {u : V // u ≠ x}) L := Sum.inl (Sum.inl 0, 0) with hx0
  have hend : ∀ t : HalfEdge V L,
      vertexEquiv L (tripodInsertEquiv x) (replaceVertexEnd x tripod x0 t) = t := by
    rintro (⟨u, k⟩ | m)
    · by_cases hu : u = x
      · subst hu
        rw [replaceVertexEnd_self u tripod x0 (k := k) (w := 0) (i := k) rfl]
        rfl
      · rw [replaceVertexEnd_of_ne _ _ _ hu]
        rfl
    · rfl
  ext t
  have := map_pair_apply (vertexEquiv L (tripodInsertEquiv x))
    (D.replaceVertex x tripod tripod_legsOnVertices) (replaceVertexEnd x tripod x0 t)
  rw [replaceVertex_pair_replaceVertexEnd D x tripod_legsOnVertices x0 x0, hend, hend] at this
  exact this

/-- The vertices after inserting a diagram at the vertex of the tripod are those of the
diagram. -/
def tripodVertexEquiv (Z : Type*) : Z ⊕ {u : Fin 1 // u ≠ 0} ≃ Z where
  toFun
    | Sum.inl z => z
    | Sum.inr u => absurd (Subsingleton.elim _ _) u.2
  invFun := Sum.inl
  left_inv := by
    rintro (z | u)
    · rfl
    · exact absurd (Subsingleton.elim _ _) u.2
  right_inv _ := rfl

omit [DecidableEq V] [DecidableEq W] in
/-- Inserting a diagram at the vertex of the tripod gives that diagram back. -/
theorem tripod_replaceVertex {U : Diagram Z (Fin 3)} (hU : U.LegsOnVertices) :
    (tripod.replaceVertex 0 U hU).relabel (tripodVertexEquiv Z) = U := by
  obtain ⟨⟨z0, j0⟩, -⟩ := hU 0
  set x0 : HalfEdge (Z ⊕ {u : Fin 1 // u ≠ 0}) (Fin 3) := Sum.inl (Sum.inl z0, j0) with hx0
  ext t
  obtain ⟨s, rfl⟩ := (vertexEquiv (Fin 3) (tripodVertexEquiv Z)).surjective t
  rw [relabel, map_pair_apply]
  rcases s with ⟨z | u, j⟩ | k
  · rcases hp : U.pair (Sum.inl (z, j)) with ⟨z', j'⟩ | k
    · rw [replaceVertex_pair_of_vertex tripod 0 hU hp]
      change Sum.inl (z', j') = U.pair (Sum.inl (z, j))
      rw [hp]
    · have h1 : replaceVertexEnd (L := Fin 3) (0 : Fin 1) U x0 (Sum.inl (0, k)) =
          Sum.inl (Sum.inl z, j) :=
        replaceVertexEnd_self _ _ _ ((U.pair_eq_iff).mp hp).symm
      have h2 := replaceVertex_pair_replaceVertexEnd tripod 0 hU x0 x0 (Sum.inl (0, k))
      rw [h1] at h2
      rw [h2]
      change Sum.inr k = U.pair (Sum.inl (z, j))
      rw [hp]
  · exact absurd (Subsingleton.elim _ _) u.2
  · obtain ⟨⟨z, j⟩, hp⟩ := hU k
    have h1 := replaceVertex_pair_replaceVertexEnd tripod 0 hU x0 x0 (Sum.inr k)
    rw [replaceVertexEnd_inr] at h1
    rw [h1]
    change vertexEquiv (Fin 3) (tripodVertexEquiv Z) (replaceVertexEnd 0 U x0 (Sum.inl (0, k))) =
      U.pair (Sum.inr k)
    rw [replaceVertexEnd_self _ _ _ hp, hp]
    rfl

end tripod

section cls

variable {R : Type*} [CommRing R] [DecidableEq L] [Fintype V] [Fintype W]

/-- Associativity of the insertion: inserting at a vertex of an inserted diagram is inserting the
result of the inner insertion. -/
theorem insertAt_replaceVertex (D : Diagram V L) (x : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (y : W) :
    insertAt R (D.replaceVertex x E hE) (Sum.inl y) = insertAt R D x ∘ₗ insertAt R E y :=
  Space.hom_ext fun n U => by
    rw [LinearMap.comp_apply, insertAt_of, insertAt_of]
    by_cases hU : U.LegsOnVertices
    · rw [insertCls_of_legsOnVertices _ _ hU, insertCls_of_legsOnVertices _ _ hU, insertAt_cls,
        insertCls_of_legsOnVertices _ _ (hE.replaceVertex y hU), ← replaceVertex_replaceVertex, cls_relabel]
    · rw [insertCls_of_not_legsOnVertices _ _ hU, insertCls_of_not_legsOnVertices _ _ hU,
        map_zero]

omit [DecidableEq W] [Fintype W] in
/-- Inserting the tripod at a vertex does not change the class of a diagram. -/
theorem insertAt_tripod (D : Diagram V L) (x : V) :
    insertAt R D x (tripod.cls R) = D.cls R := by
  rw [insertAt_cls, insertCls_of_legsOnVertices _ _ tripod_legsOnVertices]
  conv_rhs => rw [← replaceVertex_tripod D x]
  rw [cls_relabel]

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] in
/-- Inserting an element of the connected part at the vertex of the tripod gives it back. -/
theorem tripod_insertAt {u : Space R (Fin 3)} (hu : u ∈ connSubmodule R (Fin 3)) :
    insertAt R tripod 0 u = u := by
  refine Submodule.span_induction (p := fun x _ => insertAt R tripod 0 x = x) ?_ ?_ ?_ ?_ hu
  · rintro x ⟨n, E, hE, rfl⟩
    rw [insertAt_of, insertCls_of_legsOnVertices _ _ hE.legsOnVertices]
    conv_rhs => rw [← tripod_replaceVertex hE.legsOnVertices, ← cls_fin, cls_relabel]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro r x _ hx
    rw [map_smul, hx]

end cls

end Diagram

end Jacobi

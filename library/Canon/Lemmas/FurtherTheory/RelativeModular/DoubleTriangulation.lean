/-
The state sum of an H-triangulation by two tetrahedra glued along their boundaries.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.DoubleTetrahedron
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedStateSum

/-!
# The state sum of the double of a tetrahedron

An H-triangulation by two tetrahedra that are glued by the identity along all faces, with the cycle
of edges `0 1 2 3` as link, has as state sum of modified 6j-symbols the sum of `b V ^ 2` over the
representatives `V` of one degree, in every relative spherical category.

## Main definitions

* `FurtherTheory.DoubledTetrahedron`: an H-triangulation of this kind.

## Main results

* `FurtherTheory.DoubledTetrahedron.stateSum_eq`: its state sum.
-/

open CategoryTheory MonoidalCategory TuraevViro SpineCalculus
open scoped Manifold

universe w₁ w v u

namespace FurtherTheory

/-- An H-triangulation by two tetrahedra glued by the identity along all faces, the edges of the
link being the cycle `0 1 2 3`. -/
structure DoubledTetrahedron {M : Type} [TopologicalSpace M] {L : Set M}
    (H : HTriangulation M L) where
  /-- The two tetrahedra. -/
  tet : Bool ≃ H.tri.Tet
  /-- The faces, by their opposite vertices. -/
  face : Fin 4 ≃ H.tri.Face
  /-- The sides of a face are those of the two tetrahedra. -/
  side_eq : ∀ i s, H.tri.side (face i, s) = (tet s, i)
  /-- They are glued by the identity. -/
  perm_eq : ∀ i, H.tri.perm (face i) = 1
  /-- The edges of the link join vertices of different parity. -/
  link_iff : ∀ a b, a < b → (edgeOf H.tri (tet false) a b ∈ H.linkEdges ↔
    (a, b) ≠ ((0 : Fin 4), (2 : Fin 4)) ∧ (a, b) ≠ ((1 : Fin 4), (3 : Fin 4)))

namespace DoubledTetrahedron

variable {M : Type} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  (D : DoubledTetrahedron H)

include D

/-- The edges of the second tetrahedron are those of the first. -/
theorem edgeOf_tet (s : Bool) {a b : Fin 4} (h : a ≠ b) :
    edgeOf H.tri (D.tet s) a b = edgeOf H.tri (D.tet false) a b := by
  cases s
  · rfl
  · obtain ⟨i, hia, hib⟩ : ∃ i : Fin 4, a ≠ i ∧ b ≠ i := by revert a b; decide
    have key := edgeOf_perm (T := H.tri) (D.face i) h (by rwa [D.side_eq]) (by rwa [D.side_eq])
    rwa [D.perm_eq, D.side_eq, D.side_eq] at key

/-- The corners of the second tetrahedron are those of the first. -/
theorem cornerVertex_tet (s : Bool) (a : Fin 4) :
    cornerVertex H (D.tet s) a = cornerVertex H (D.tet false) a := by
  cases s
  · rfl
  · obtain ⟨i, hia⟩ : ∃ i : Fin 4, a ≠ i := ⟨a + 1, by revert a; decide⟩
    have key := cornerPoint_perm H.quasiRegular (D.face i) (b := a) (by rwa [D.side_eq])
    rw [D.perm_eq, D.side_eq, D.side_eq] at key
    exact Subtype.ext key

omit D in
/-- The vertices of an edge in the order of `TetComplex.doubleEdge`. -/
def edgeVertices : (Fin 3 ⊕ Fin 2) ⊕ Unit → Fin 4 × Fin 4 :=
  Sum.elim (Sum.elim ![(0, 1), (1, 2), (0, 2)] ![(2, 3), (0, 3)]) fun _ => (1, 3)

omit D in
theorem edgeVertices_lt (x : (Fin 3 ⊕ Fin 2) ⊕ Unit) : (edgeVertices x).1 < (edgeVertices x).2 := by
  revert x
  decide

/-- The edge with given vertices. -/
theorem bijective_edgeOf : Function.Bijective fun x : (Fin 3 ⊕ Fin 2) ⊕ Unit =>
    edgeOf H.tri (D.tet false) (edgeVertices x).1 (edgeVertices x).2 := by
  constructor
  · intro x y h
    have h' := congrArg (vertexEnds H) h
    dsimp only at h'
    rw [vertexEnds_edgeOf H (edgeVertices_lt x).ne, vertexEnds_edgeOf H (edgeVertices_lt y).ne,
      Sym2.eq_iff] at h'
    have hinj : ∀ {a b : Fin 4}, cornerVertex H (D.tet false) a = cornerVertex H (D.tet false) b →
        a = b := fun h => cornerPoint_injective H.quasiRegular _ (congrArg Subtype.val h)
    have hd : ∀ x y : (Fin 3 ⊕ Fin 2) ⊕ Unit,
        ((edgeVertices x).1 = (edgeVertices y).1 ∧ (edgeVertices x).2 = (edgeVertices y).2 ∨
          (edgeVertices x).1 = (edgeVertices y).2 ∧ (edgeVertices x).2 = (edgeVertices y).1) →
        x = y := by decide
    exact hd x y (h'.imp (fun h => ⟨hinj h.1, hinj h.2⟩) fun h => ⟨hinj h.1, hinj h.2⟩)
  · intro e
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    obtain ⟨s, rfl⟩ := D.tet.surjective t
    rw [D.edgeOf_tet s hab]
    obtain ⟨x, hx | hx⟩ : ∃ x, edgeVertices x = (a, b) ∨ edgeVertices x = (b, a) := by
      revert a b
      decide
    · exact ⟨x, by simp only [hx]⟩
    · exact ⟨x, by simp only [hx, edgeOf_swap]⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π)

include hπ in
/-- The numberings of the two tetrahedra have opposite signs. -/
theorem sign_tet : Equiv.Perm.sign (π (D.tet true)) = -Equiv.Perm.sign (π (D.tet false)) := by
  have h := (toTetComplex H hπ).sign_perm (D.face 0)
  simp only [D.side_eq, D.perm_eq, mul_one, map_mul, Equiv.Perm.sign_symm] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (π (D.tet true))) with h' | h' <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π (D.tet false))) with h'' | h'' <;>
      simp_all

omit D in
/-- The faces in the order of `TetComplex.doubleFace`. -/
def faceOrder : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![1, 3] ![0, 2]
  invFun := TetComplex.doubleFace
  left_inv := by decide
  right_inv := by decide

/-- The tetrahedra, the positively numbered one first. -/
noncomputable def tetOrder (π : H.tri.Tet → Equiv.Perm (Fin 4)) : Fin 0 ⊕ Fin 2 ≃ H.tri.Tet :=
  (Equiv.emptySum (Fin 0) (Fin 2)).trans (finTwoEquiv.trans ((if
    Equiv.Perm.sign (π (D.tet false)) = 1 then Equiv.refl Bool else Equiv.boolNot).trans D.tet))

/-- The complex of the triangulation is a double. -/
noncomputable def toDouble : (toTetComplex H hπ).Double where
  edge := Equiv.ofBijective _ D.bijective_edgeOf
  face := faceOrder.trans D.face
  tet := D.tetOrder π
  order j := (π (D.tetOrder π (.inr j))).symm
  sign_order j := by
    have h := D.sign_tet hπ
    rw [Equiv.Perm.sign_symm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π (D.tet false))) with h' | h' <;>
      fin_cases j <;> simp [tetOrder, finTwoEquiv, h, h']
  point := cornerVertex H (D.tet false)
  vertex_eq j a := by
    obtain ⟨s, hs⟩ := D.tet.surjective (D.tetOrder π (.inr j))
    simp only [← hs, Equiv.apply_symm_apply]
    exact D.cornerVertex_tet s a
  edge_eq j a b hab := by
    obtain ⟨s, hs⟩ := D.tet.surjective (D.tetOrder π (.inr j))
    simp only [← hs, Equiv.apply_symm_apply]
    rw [D.edgeOf_tet s hab.ne]
    have he : ∀ a b : Fin 4, a < b → edgeVertices (TetComplex.doubleEdge a b) = (a, b) := by decide
    simp only [Equiv.ofBijective_apply, he a b hab]
  face_eq j a := by
    obtain ⟨s, hs⟩ := D.tet.surjective (D.tetOrder π (.inr j))
    change (H.tri.side.symm (D.tetOrder π (.inr j), π _ ((π _).symm a))).1 = _
    rw [Equiv.apply_symm_apply, ← hs, ← D.side_eq, Equiv.symm_apply_apply]
    exact congrArg D.face (faceOrder.apply_symm_apply a).symm
  link_iff i := by
    have hi : ∀ i : (Fin 3 ⊕ Fin 2) ⊕ Unit, ((edgeVertices i).1, (edgeVertices i).2) ≠ (0, 2) ∧
        ((edgeVertices i).1, (edgeVertices i).2) ≠ (1, 3) ↔
          i ≠ .inl (.inl 2) ∧ i ≠ .inr () := by decide
    exact (D.link_iff _ _ (edgeVertices_lt i)).trans (hi i)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

/-- **The state sum of the double of a tetrahedron** in a relative spherical category is the sum of
`b V ^ 2` over the representatives `V` of the degree of an edge of the link. -/
theorem stateSum_eq (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
    (hb : RelativeModular.IsStateSumWeight k 𝒞 X b) (Φ : H.Colouring G) (hΦ : Φ.IsAdmissible X)
    (ε : H.EdgeDirection) (A : RelativeModular.RepresentativeSystem k 𝒞 X)
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π) :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 hb =
      ∑ V ∈ (A.finite (Φ.value (D.tet false) 1 0) (hΦ _ 1 0 (by decide))).toFinset, b V ^ 2 := by
  classical
  let rk : (toTetComplex H hπ).Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  rw [stateSum_eq_rankedSum hC hb H Φ hΦ ε hπ A A B rk,
    (D.toDouble hπ).rankedSum_eq (isRankFree_symbolSystem hC hb A)
      (toColouring_isAdmissible H Φ hπ hΦ) rk]
  have hdeg : (D.toDouble hπ).degree (toColouring H Φ hπ) 0 1 = Φ.value (D.tet false) 1 0 := by
    have h := toColouring_value H Φ hπ (D.tet false) (a := 1) (b := 0) (by decide)
    rw [edgeOf_swap] at h
    exact h
  rw [hdeg]
  change ∑ V ∈ degreeLabels A _, b V ^ 2 = _
  rw [degreeLabels, dif_pos (hΦ (D.tet false) 1 0 (by decide))]

end DoubledTetrahedron

end FurtherTheory

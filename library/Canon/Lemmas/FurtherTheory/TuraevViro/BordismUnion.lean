import Canon.Bordism.Monoidal
import Canon.Lemmas.FurtherTheory.TuraevViro.Gluing
import Canon.Lemmas.FurtherTheory.TuraevViro.SumColourings
import Canon.Lemmas.FurtherTheory.TuraevViro.UnionSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# The state sum of a triangulated disjoint union of bordisms

The state sum of a triangulated disjoint union of two bordisms is the product of those of the two.

* `FurtherTheory.sign_sum_left`, `FurtherTheory.sign_sum_right`: the signs of the disjoint union.
* `FurtherTheory.matrix_sum`, `FurtherTheory.stateSum_sum`: its state sum.
-/

open CategoryTheory MonoidalCategory DefectTQFT PreAbstractSimplicialComplex
open FurtherTheory.StateSumBases
open scoped Manifold

universe u v u₁

noncomputable section

namespace FurtherTheory

variable {X Y X' Y' : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {W' : BordismB X' Y'}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₁' : OrderedTriangulation X'}
  {τ₂' : OrderedTriangulation Y'} {σ₁ : OrderedTriangulation (X ⊗ X')}
  {σ₂ : OrderedTriangulation (Y ⊗ Y')} {t : BordismTriangulation W τ₁ τ₂}
  {t' : BordismTriangulation W' τ₁' τ₂'}
  {s : BordismTriangulation (X := X ⊗ X') (Y := Y ⊗ Y') (W.sum W') σ₁ σ₂}
  {f : Fin t.toTriangulation.numVertices → Fin s.toTriangulation.numVertices}
  {f' : Fin t'.toTriangulation.numVertices → Fin s.toTriangulation.numVertices}
  (h : IsSubtriangulation t.toTriangulation s.toTriangulation
    (ContinuousMap.sumInl : C(W.carrier, W.carrier ⊕ W'.carrier)) f)
  (h' : IsSubtriangulation t'.toTriangulation s.toTriangulation
    (ContinuousMap.sumInr : C(W'.carrier, W.carrier ⊕ W'.carrier)) f')

include h in
/-- The signs of the first part of a disjoint union are its own. -/
theorem sign_sum_left (r : t.toTriangulation.Simplex 3) : s.sign (h.simplex r) = t.sign r :=
  t.isOfClass.sign_eq_of_injective s.isOfClass t.isFundamentalCycle s.isFundamentalCycle
    ContMDiff.inl Sum.inl_injective
    (fun x _ => Manifold.Orientation.preserves_inl W.orientation W'.orientation x)
    (h.toSingular_simplex r)

include h' in
/-- The signs of the second part of a disjoint union are its own. -/
theorem sign_sum_right (r : t'.toTriangulation.Simplex 3) : s.sign (h'.simplex r) = t'.sign r :=
  t'.isOfClass.sign_eq_of_injective s.isOfClass t'.isFundamentalCycle s.isFundamentalCycle
    ContMDiff.inr Sum.inr_injective
    (fun x _ => Manifold.Orientation.preserves_inr W.orientation W'.orientation x)
    (h'.toSingular_simplex r)

variable {g₁ : Fin τ₁.toTriangulation.numVertices → Fin σ₁.toTriangulation.numVertices}
  {g₁' : Fin τ₁'.toTriangulation.numVertices → Fin σ₁.toTriangulation.numVertices}
  {g₂ : Fin τ₂.toTriangulation.numVertices → Fin σ₂.toTriangulation.numVertices}
  {g₂' : Fin τ₂'.toTriangulation.numVertices → Fin σ₂.toTriangulation.numVertices}
  (h₁ : σ₁.IsSum τ₁ τ₁' g₁ g₁') (h₂ : σ₂.IsSum τ₂ τ₂' g₂ g₂')
  {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y})

include h h' h₁ h₂

/-- The state sum of a disjoint union in given bases of the state spaces of the triangles. -/
theorem matrix_sum (b : TriangleBases k C) (d : σ₂.Colouring k S) (c : σ₁.Colouring k S) :
    (basisCoordinates S b).matrix s d c =
      (basisCoordinates S b).matrix t (restrictEnd (isSubtriangulation_inl h₂).isEnd d)
          (restrictEnd (isSubtriangulation_inl h₁).isEnd c) *
        (basisCoordinates S b).matrix t' (restrictEnd (isSubtriangulation_inr h₂).isEnd d)
          (restrictEnd (isSubtriangulation_inr h₁).isEnd c) := by
  have hcov : ∀ z : W.carrier ⊕ W'.carrier, (∃ a, Sum.inl a = z) ∨ ∃ b, Sum.inr b = z := fun
    | .inl x => Or.inl ⟨x, rfl⟩
    | .inr y => Or.inr ⟨y, rfl⟩
  have key : ∀ {v w}, s.toTriangulation.toHomeomorph (s.toTriangulation.complex.vertex v) =
      s.toTriangulation.toHomeomorph (s.toTriangulation.complex.vertex w) → v = w := fun e =>
    s.toTriangulation.complex.vertex_injective (s.toTriangulation.toHomeomorph.injective e)
  have card : ∀ {m m' p : ℕ} {i : Fin m → Fin p} {j : Fin m' → Fin p},
      Function.Bijective (Sum.elim i j) →
      Fintype.card (Fin p) = Fintype.card (Fin m) + Fintype.card (Fin m') := fun hij =>
    (Fintype.card_of_bijective hij).symm.trans Fintype.card_sum
  refine stateSumIn_eq_mul_of_disjoint (h.isGluing_bot h' hcov fun _ _ => Sum.inl_ne_inr)
    (isGluing_sum h₁) (isGluing_sum h₂) (isSubtriangulation_in s).isEnd
    (isSubtriangulation_in t).isEnd (isSubtriangulation_in t').isEnd
    (isSubtriangulation_out s).isEnd (isSubtriangulation_out t).isEnd
    (isSubtriangulation_out t').isEnd (fun v => key ?_) (fun v => key ?_) (fun v => key ?_)
    (fun v => key ?_) (card (h.bijective_vertex h' hcov fun _ _ => Sum.inl_ne_inr))
    (card ((isSubtriangulation_inl h₂).bijective_vertex (isSubtriangulation_inr h₂) (fun
      | .inl x => Or.inl ⟨x, rfl⟩
      | .inr y => Or.inr ⟨y, rfl⟩) fun _ _ => Sum.inl_ne_inr)) b Finset.univ
    (comp_toFun_mem_signedOrderings h (sign_sum_left h))
    (comp_toFun_mem_signedOrderings h' (sign_sum_right h')) d c
  · rw [(isSubtriangulation_in s).vertex_eq, (isSubtriangulation_inl h₁).vertex_eq, h.vertex_eq,
      (isSubtriangulation_in t).vertex_eq]
    rfl
  · rw [(isSubtriangulation_in s).vertex_eq, (isSubtriangulation_inr h₁).vertex_eq, h'.vertex_eq,
      (isSubtriangulation_in t').vertex_eq]
    rfl
  · rw [(isSubtriangulation_out s).vertex_eq, (isSubtriangulation_inl h₂).vertex_eq, h.vertex_eq,
      (isSubtriangulation_out t).vertex_eq]
    rfl
  · rw [(isSubtriangulation_out s).vertex_eq, (isSubtriangulation_inr h₂).vertex_eq, h'.vertex_eq,
      (isSubtriangulation_out t').vertex_eq]
    rfl

/-- **The state sum of a disjoint union** of two triangulated bordisms is the product of those of
the two. -/
theorem stateSum_sum (hC : IsFiniteSemisimpleSpherical k C)
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    {c : σ₁.Colouring k S} {a : τ₁.Colouring k S} {a' : τ₁'.Colouring k S} {d : σ₂.Colouring k S}
    {b : τ₂.Colouring k S} {b' : τ₂'.Colouring k S} (ha : Restricts g₁ c a)
    (ha' : Restricts g₁' c a') (hb : Restricts g₂ d b) (hb' : Restricts g₂' d b') :
    s.stateSum S d c = t.stateSum S b a * t'.stateSum S b' a' := by
  rw [restricts_iff_restrictEnd_eq (isSubtriangulation_inl h₁).isEnd] at ha
  rw [restricts_iff_restrictEnd_eq (isSubtriangulation_inr h₁).isEnd] at ha'
  rw [restricts_iff_restrictEnd_eq (isSubtriangulation_inl h₂).isEnd] at hb
  rw [restricts_iff_restrictEnd_eq (isSubtriangulation_inr h₂).isEnd] at hb'
  subst ha ha' hb hb'
  simp only [stateSum_eq_matrix hC hdim hS]
  exact matrix_sum h h' h₁ h₂ S _ d c

end FurtherTheory

end

import Canon.Lemmas.FurtherTheorems.GraphHQFT.SimpleSum
import Canon.Lemmas.StateSum.Bridge
import Canon.FurtherTheorems.GraphHQFT.NeutralDimension

/-!
# The dimension of the neutral component of a spherical category

* `FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace`: it is the sum of the squares of the
  dimensions of representatives of the simple objects of degree `1`.
-/

namespace FurtherTheorems.GraphHQFT

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

/-- The dimension of the neutral component of a spherical category is the sum of the squares of the
dimensions of representatives of its simple objects. -/
theorem neutralDim_eq_sum_sphericalTrace {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    {γ : Grading G C} {n : ℕ} {I : Fin n → C} (hI : γ.IsRepresentativeSimples k 1 I) :
    neutralDim k γ = ∑ i, StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 := by
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  have hd : ∀ Y : C, endScalar k (PivotalCategoryB.leftTrace (𝟙 Y)) *
      endScalar k (PivotalCategoryB.rightTrace (𝟙 Y)) = PivotalCategoryB.scalarDim k Y ^ 2 :=
    fun Y => by
      rw [← IsSpherical.leftTrace_eq_rightTrace, sq]
      rfl
  simp only [neutralDim, hd, StateSum.sphericalTrace_id]
  exact finsum_simple_eq_sum hI (fun Y => PivotalCategoryB.scalarDim k Y ^ 2) fun Y Z ⟨e⟩ => by
    rw [PivotalCategoryB.scalarDim_eq_of_iso k e]

end FurtherTheorems.GraphHQFT

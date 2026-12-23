/-
A multifusion category whose centre has a simple unit object is indecomposable.
-/
import Canon.Lemmas.DefectTQFT.Walls.IndecomposableCriterion
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentreProduct
import Canon.Lemmas.FurtherNotions.TwoSimples.Indecomposable

/-!
# Indecomposable multifusion categories from their centres

* `FurtherTheorems.CentreMonoidality.exists_eq_smul_of_isCentralUnitEnd`: when the centre is a fusion
  category, the central endomorphisms of the unit object are the scalars.
* `FurtherTheorems.CentreMonoidality.isIndecomposableMultifusion_of_isFusion_center`: such a
  multifusion category is indecomposable.
* `FurtherTheorems.CentreMonoidality.isIndecomposableMultifusion_of_isDeligneProduct`: the Deligne
  product of two indecomposable multifusion categories is indecomposable.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

universe w v u u₁ u₂

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]

/-- When the centre is a fusion category, an endomorphism of the unit object that acts in the same
way from both sides is a scalar. -/
theorem exists_eq_smul_of_isCentralUnitEnd [IsFusion k (DrinfeldCenter E)] {r : 𝟙_ E ⟶ 𝟙_ E}
    (hr : IsCentralUnitEnd r) : ∃ c : k, r = c • 𝟙 _ := by
  obtain ⟨s, rfl⟩ := FurtherNotions.exists_forget_map_eq hr
  obtain ⟨c, rfl⟩ := (IsFusion.unit_end (k := k) (C := DrinfeldCenter E)).2 s
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact DrinfeldCenter.forget_map_smul k c (𝟙 (𝟙_ (DrinfeldCenter E)))

/-- An indecomposable multifusion category is indecomposable as a monoidal category. -/
theorem isIndecomposable (h : IsIndecomposableMultifusion k E) :
    MonoidalCategory.IsIndecomposable E :=
  ⟨h.2.1, fun C₁ C₂ _ _ _ _ ⟨e⟩ => h.2.2 C₁ C₂ e.toEquivalence.functor inferInstance⟩

variable (k E) in
/-- The unit object is not zero when the centre is a fusion category. -/
theorem id_unit_ne_zero [IsFusion k (DrinfeldCenter E)] : 𝟙 (𝟙_ E) ≠ 0 := fun h =>
  one_ne_zero (α := k) ((IsFusion.unit_end (k := k) (C := DrinfeldCenter E)).1 (by
    rw [map_one, map_zero]
    exact DrinfeldCenter.hom_ext h))

/-- A multifusion category whose centre is a fusion category is indecomposable. -/
theorem isIndecomposableMultifusion_of_isFusion_center [IsMultifusion k E]
    [IsFusion k (DrinfeldCenter E)] : IsIndecomposableMultifusion k E := by
  have h0 := id_unit_ne_zero k E
  refine DefectTQFT.Walls.isIndecomposableMultifusion_of_central k inferInstance h0
    fun t htt ht => ?_
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_isCentralUnitEnd (k := k) ht
  have hcc : c * c = c := smul_left_injective k h0 (by simpa [smul_smul] using htt)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (one_smul _ _)

/-- The Deligne product of two indecomposable multifusion categories is an indecomposable
multifusion category. -/
theorem isIndecomposableMultifusion_of_isDeligneProduct [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultifusion k C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsMultifusion k D]
    {T : C × D ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T)
    (hC : MonoidalCategory.IsIndecomposable C) (hD : MonoidalCategory.IsIndecomposable D) :
    IsIndecomposableMultifusion k E := by
  have := hT.isMultifusion
  have := isFusion_center hT hC hD
  exact isIndecomposableMultifusion_of_isFusion_center

end FurtherTheorems.CentreMonoidality

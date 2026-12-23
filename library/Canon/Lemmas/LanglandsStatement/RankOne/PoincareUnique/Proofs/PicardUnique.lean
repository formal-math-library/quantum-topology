import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ChartUnique

/-!
# The Poincaré bundle of the Picard stack is unique

A line bundle on `B × Pic`, for a derived stack `B` of the Picard stack of a curve, is trivial if it
is trivial on the map of the diagonal and multiplicative for tensor products.  The Picard stack is
covered by the parts of fixed degree, which are products of a scheme and `pt/𝔾ₘ`.

## Main results

* `LanglandsSpectral.RankOne.IsPoincareQuotient.eq_one_picard`: quotients on `Pic × Pic`.
* `LanglandsSpectral.RankOne.sheafClass_eq_of_laws`: **the Poincaré bundle is unique**.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SSet Simplicial
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack ClassicalLanglands
open SatakeTheory.MainEquivalence (prodSecondMap)

noncomputable section

namespace LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

section Swap

variable {k : Type u} [Field k] [CharZero k] {T T' Z D J : ClassicalPrestack k}

/-- The exchange of the factors of a product. -/
def swapFactors (T Z : ClassicalPrestack k) :
    (T.prod Z).toBasedCategory ⥤ᵇ (Z.prod T).toBasedCategory :=
  prodLift (fiberProductSnd T.toFinal Z.toFinal) (fiberProductFst T.toFinal Z.toFinal)

/-- Pullback of classes along the exchange of factors is injective. -/
theorem injective_pullbackClass_swapFactors :
    Function.Injective (pullbackClass (toPrestackMap (swapFactors T Z))) := by
  refine Function.LeftInverse.injective (g := pullbackClass (toPrestackMap (swapFactors Z T)))
    fun c => ?_
  have h : Nonempty ((swapFactors Z T).comp (swapFactors T Z) ⟶ 𝟙 (Z.prod T).toBasedCategory) :=
    nonempty_hom_prod ⟨𝟙 _⟩ ⟨𝟙 _⟩
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_pullbackClass, ← toPrestackMap_comp, pullbackClass_toPrestackMap_congr h,
    toPrestackMap_id, pullbackClass_sheafClass, underlyingPullback_id]
  rfl

/-- Classes are determined on parts of the first factor if they are on parts of the second. -/
theorem eq_one_of_swapped {ι : Type*} {W : ι → ClassicalPrestack k}
    {e : ∀ i, (W i).toBasedCategory ⥤ᵇ T.toBasedCategory}
    (he : ∀ {c : SheafClasses (Z.prod T).toPrestack},
      (∀ i, pullbackClass (toPrestackMap (prodSecondMap Z (e i))) c = 1) → c = 1)
    {c : SheafClasses (T.prod Z).toPrestack}
    (h : ∀ i, pairValue c ((fiberProductSnd Z.toFinal (W i).toFinal).comp (e i))
      (fiberProductFst Z.toFinal (W i).toFinal) = 1) : c = 1 := by
  refine injective_pullbackClass_swapFactors (T := Z) (Z := T) ?_
  rw [map_one]
  refine he fun i => ?_
  rw [pullbackClass_pullbackClass, ← toPrestackMap_comp]
  exact h i

/-- Restriction along the first factor commutes with maps of the second. -/
theorem pullbackClass_prodSecondMap_pairValue {W : ClassicalPrestack k}
    (c : SheafClasses (T.prod Z).toPrestack) (F : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (a : W.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    pullbackClass (toPrestackMap (prodSecondMap T' a)) (pairValue c
      ((fiberProductFst T'.toFinal Z.toFinal).comp F) (fiberProductSnd T'.toFinal Z.toFinal)) =
    pairValue (pullbackClass (toPrestackMap (prodSecondMap T a)) c)
      ((fiberProductFst T'.toFinal W.toFinal).comp F) (fiberProductSnd T'.toFinal W.toFinal) := by
  rw [pullbackClass_pairValue, ← pairValue_comp]
  rfl

/-- A value at a map that factors through a map with trivial values. -/
theorem pairValue_eq_one_of_factor {c : SheafClasses (T.prod Z).toPrestack}
    {q : J.toBasedCategory ⥤ᵇ T.toBasedCategory} (h : pairValue c
      ((fiberProductFst J.toFinal Z.toFinal).comp q) (fiberProductSnd J.toFinal Z.toFinal) = 1)
    {e : D.toBasedCategory ⥤ᵇ T.toBasedCategory} {g : D.toBasedCategory ⥤ᵇ J.toBasedCategory}
    (hg : Nonempty (g.comp q ⟶ e)) : pairValue c ((fiberProductSnd Z.toFinal D.toFinal).comp e)
      (fiberProductFst Z.toFinal D.toFinal) = 1 := by
  have h' := congrArg (pullbackClass (toPrestackMap (prodLift
    ((fiberProductSnd Z.toFinal D.toFinal).comp g) (fiberProductFst Z.toFinal D.toFinal)))) h
  rw [map_one, pullbackClass_pairValue] at h'
  rw [← h']
  exact (pairValue_congr c (hg.map fun t => BasedCategory.whiskerLeft
    (fiberProductSnd Z.toFinal D.toFinal) t) ⟨𝟙 _⟩).symm

end Swap

/-- The laws of a quotient. -/
private theorem laws_of_quotient {M A B : Type*} [CommMonoid M] [CommMonoid A] [CommMonoid B]
    {α : M →* A} {μ μ₁ μ₂ : M →* B} {c x y : M} (hy : IsUnit y) (e : c * y = x) (h : α x = α y)
    (h₁ : μ x = μ₁ x * μ₂ x) (h₂ : μ y = μ₁ y * μ₂ y) : α c = 1 ∧ μ c = μ₁ c * μ₂ c := by
  subst e
  refine ⟨(hy.map α).mul_right_cancel ?_, (hy.map μ).mul_right_cancel ?_⟩
  · rw [← map_mul, h, one_mul]
  · rw [← map_mul, h₁, h₂, map_mul, map_mul, mul_mul_mul_comm]

section Restriction

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T T' : ClassicalPrestack k} {c : SheafClasses (T.prod (picardPrestack X)).toPrestack}

/-- The laws restrict along maps to the first factor. -/
theorem IsPoincareQuotient.restrict (hc : IsPoincareQuotient c)
    (F : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    IsPoincareQuotient (pairValue c ((fiberProductFst T'.toFinal (picardPrestack X).toFinal).comp F)
      (fiberProductSnd T'.toFinal (picardPrestack X).toFinal)) where
  exists_isLineBundle := by
    obtain ⟨M, hM, rfl⟩ := hc.exists_isLineBundle
    exact ⟨_, hM.pullback _, (pullbackClass_sheafClass _ _).symm⟩
  diagonal := by
    obtain ⟨a, ha, h⟩ := hc.diagonal
    refine ⟨a, ha, ?_⟩
    rw [pullbackClass_prodSecondMap_pairValue, h]
    exact map_one _
  tensor := by
    obtain ⟨m, hm, h⟩ := hc.tensor
    refine ⟨m, hm, ?_⟩
    rw [pullbackClass_prodSecondMap_pairValue, h, pullbackClass_prodSecondMap_pairValue,
      pullbackClass_prodSecondMap_pairValue]
    exact map_mul _ _ _

section Laws

variable {B : Prestack k}
  {M N : (QCoh (Prestack.prod B (picardPrestack X).toPrestack) : SSet.{u + 1}) _⦋0⦌}
  (hM : IsLineBundle _ M) (hN : IsLineBundle _ N)
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (ha : IsDiagonalMap a)
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory} (hm : IsTensorMap m)
include ha hm

include hM in
/-- A line bundle on `B × Pic` that is trivial on the map of the diagonal and multiplicative obeys
the laws of a quotient of Poincaré bundles over each prestack in groupoids over `B`. -/
theorem isPoincareQuotient_pairs
    (h₁ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap a)) (sheafClass M) = 1)
    (h₂ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap m)) (sheafClass M) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareFst X))) (sheafClass M) *
        pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareSnd X))) (sheafClass M))
    (β : T.toPrestack ⟶ B) :
    IsPoincareQuotient (pullbackClass (toPrestackPairs β (picardPrestack X)) (sheafClass M)) := by
  refine ⟨⟨_, hM.pullback _, (pullbackClass_sheafClass _ _).symm⟩, ⟨a, ha, ?_⟩, m, hm, ?_⟩
  · rw [pullbackClass_pullbackClass, toPrestackMap_prodSecondMap_comp,
      ← pullbackClass_pullbackClass, h₁, map_one]
  · rw [pullbackClass_pullbackClass, toPrestackMap_prodSecondMap_comp,
      ← pullbackClass_pullbackClass, h₂, map_mul, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, ← toPrestackMap_prodSecondMap_comp,
      ← toPrestackMap_prodSecondMap_comp, ← pullbackClass_pullbackClass,
      ← pullbackClass_pullbackClass]

include hM hN in
/-- The laws of two line bundles on `B × Pic` that agree on the map of the diagonal and are
multiplicative give those of a quotient. -/
theorem exists_isPoincareQuotient
    (h : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap a)) (sheafClass M) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap a)) (sheafClass N))
    (h₁ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap m)) (sheafClass M) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareFst X))) (sheafClass M) *
        pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareSnd X))) (sheafClass M))
    (h₂ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap m)) (sheafClass N) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareFst X))) (sheafClass N) *
        pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareSnd X)))
          (sheafClass N)) :
    ∃ L, IsLineBundle (Prestack.prod B (picardPrestack X).toPrestack) L ∧
      sheafClass L * sheafClass N = sheafClass M ∧
      ∀ (T : ClassicalPrestack k) (β : T.toPrestack ⟶ B),
        IsPoincareQuotient
          (pullbackClass (toPrestackPairs β (picardPrestack X)) (sheafClass L)) := by
  obtain ⟨hNc, N', hNc', e⟩ := isLineBundle_iff_sheafClass.1 hN
  obtain ⟨L, hL⟩ := exists_sheafClass_eq (sheafClass M * sheafClass N')
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 hL
  have hL' : IsLineBundle _ L := hM.of_iso_tensor _
    (isLineBundle_iff_sheafClass.2 ⟨hNc', N, hNc, (mul_comm _ _).trans e⟩) i
  have hc : sheafClass L * sheafClass N = sheafClass M := by
    rw [hL, mul_assoc, mul_comm (sheafClass N'), e, _root_.mul_one]
  obtain ⟨hα, hμ⟩ := laws_of_quotient (.of_mul_eq_one _ e) hc h h₁ h₂
  exact ⟨L, hL', hc, fun T β => isPoincareQuotient_pairs hL' ha hm hα hμ β⟩

end Laws

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **Quotients of Poincaré bundles on `Pic × Pic` are trivial.** -/
theorem IsPoincareQuotient.eq_one_picard
    {c : SheafClasses ((picardPrestack X).prod (picardPrestack X)).toPrestack}
    (hc : IsPoincareQuotient c) : c = 1 := by
  refine eq_one_of_swapped (eq_one_of_degreePieces_prod (picardPrestack X)) fun d => ?_
  obtain ⟨x⟩ := nonempty_curvePoint X
  obtain ⟨J, ⟨r⟩, hJ, hJs⟩ := exists_smooth_representableBy x d
  obtain ⟨L, hL⟩ := RK1.exists_isUniversal r
  obtain ⟨q, ⟨g, hg⟩, -⟩ := exists_degreeChart r hL
  have : IsReduced J.left := isReduced_of_smooth J.hom
  exact pairValue_eq_one_of_factor
    ((hc.restrict q).eq_one_scheme_timesGm ⟨inferInstance, inferInstance⟩) hg

variable {B : Prestack k}
  {M N : (QCoh (Prestack.prod B (picardPrestack X).toPrestack) : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **The Poincaré bundle is unique**: on the product of the derived stack of the Picard stack with
the Picard stack there is one line bundle that is multiplicative for tensor products and has a given
inverse image along the map of the diagonal. -/
theorem sheafClass_eq_of_laws {β : (picardPrestack X).toPrestack ⟶ B}
    (hβ : IsUniversalMapTo IsDerivedStack β.hom) (hM : IsLineBundle _ M) (hN : IsLineBundle _ N)
    (ha : IsDiagonalMap a) (hm : IsTensorMap m)
    (h : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap a)) (sheafClass M) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap a)) (sheafClass N))
    (h₁ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap m)) (sheafClass M) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareFst X))) (sheafClass M) *
        pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareSnd X))) (sheafClass M))
    (h₂ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap m)) (sheafClass N) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareFst X))) (sheafClass N) *
        pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareSnd X)))
          (sheafClass N)) :
    sheafClass M = sheafClass N := by
  obtain ⟨L, -, hL, hq⟩ := exists_isPoincareQuotient hM hN ha hm h h₁ h₂
  have e : sheafClass L = 1 := (LanglandsStatement.StackLine.bijective_pullbackClass_pairs hβ _).1
    ((hq _ β).eq_one_picard.trans (map_one _).symm)
  rw [← hL, e, _root_.one_mul]

end Restriction

end LanglandsSpectral.RankOne

end

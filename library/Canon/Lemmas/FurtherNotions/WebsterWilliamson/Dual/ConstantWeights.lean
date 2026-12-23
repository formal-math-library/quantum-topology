import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartSums
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothDual
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothZeros

/-!
# The weights of constant sheaves on smooth closed substacks

On every chart, a constant sheaf on a smooth closed substack is the constant sheaf on a smooth
closed subscheme of a smooth affine scheme. There its dual is known by purity.

## Main results

* `FurtherNotions.WebsterWilliamson.hasChartWeights_constant`
* `FurtherNotions.WebsterWilliamson.hasChartWeights_sum`: sums of shifts of such sheaves.
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

/-- The direct image of the complex of a constant sheaf. -/
def constantComplexImageIso [Algebra.IsAlgebraic k F] {B : Type} [CommRing B] [Algebra k B]
    {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x) {Z : Set (SemiInvariant S)}
    {Z' : Set (SemiInvariant (affineStack k B))} {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) (h : HaveSameZeros x Z Z') :
    (toSystem (affineStack k B) F R).mapDerivedPlus.obj
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ Z')) ≅
      (Weil.chartImage F hx R).mapDerivedPlus.obj ((toSystem S F R).mapDerivedPlus.obj
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ Z))) :=
  (singlePlusIso (toSystem (affineStack k B) F R)).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso (constantImageIso hx θ h) ≪≫
      ((singlePlusIso (Weil.chartImage F hx R)).app _).symm ≪≫
        (Weil.chartImage F hx R).mapDerivedPlus.mapIso ((singlePlusIso (toSystem S F R)).app _).symm

/-- A constant sheaf on a smooth closed substack has weights at least `v`, if the stalks of its dual
on the smooth closed subschemes of smooth affine schemes have the right weight. -/
theorem hasChartWeights_of_functionsIn [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] {ℓ : ℕ} {v : ℤ} {M : ℕᵒᵖ ⥤ ModuleCat.{0} O} {θ : Aut M}
    {Z : Set (SemiInvariant S)} (hZ : HasSmoothZeros Z)
    (h : ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (J : Ideal B)
      [Algebra.FormallySmooth k (B ⧸ J)] (j : ℤ), HasStalkWeights ((Weil.dualHomology
        (affineStack k B) F O ℓ j).obj (op ((toSystem _ F O).mapDerivedPlus.obj
          ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ (functionsIn J)))))) {j - v}) :
    Weil.HasChartWeights ℓ v ((toSystem S F O).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ Z))) := fun B _ _ _ _ x hx j ↦
  have := hZ.formallySmooth hx
  ((h B _ j).hasPointwiseWeights (by simp [neg_add_eq_sub])).of_iso
    ((Weil.dualHomology (affineStack k B) F O ℓ j).mapIso
      (constantComplexImageIso hx θ (haveSameZeros_functionsIn x Z)).op)

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A constant sheaf of rank one on a smooth closed substack has weights at least `v`, if the
Frobenius automorphism has the weight `v`. -/
theorem hasChartWeights_constant {Z : Set (SemiInvariant S)} (hZ : HasSmoothZeros Z)
    {u : (IntegerRing E)ˣ} {v : ℤ} (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    Weil.HasChartWeights ℓ v ((toSystem S F (IntegerRing E)).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) Z))) :=
  hasChartWeights_of_functionsIn hZ fun _ _ _ _ J _ ↦ hasStalkWeights_dualHomology_functionsIn J hu

/-- A sum of shifted constant sheaves of rank one on smooth closed substacks has weights at least
`v`, if the summands have the weight `v`. -/
theorem hasChartWeights_sum {ι : Type} [Fintype ι] {Z : ι → Set (SemiInvariant S)}
    (hZ : ∀ i, HasSmoothZeros (Z i)) {u : ι → (IntegerRing E)ˣ} {d : ι → ℤ} {v : ℤ}
    {K : Plus (Charts.WeilSheaf S F (IntegerRing E))}
    (hu : ∀ i, IsWeilNumber (Nat.card k) (v - d i)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i)))
    (e : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ _) (scalarAut _ (u i)) (Z i)))⟦d i⟧)) :
    Weil.HasChartWeights ℓ v ((toSystem S F (IntegerRing E)).mapDerivedPlus.obj K) := by
  obtain ⟨e⟩ := e
  let T := (toSystem S F (IntegerRing E)).mapDerivedPlus
  let X (i : ι) := ((Plus.singleFunctor (Charts.WeilSheaf S F (IntegerRing E)) 0).obj
    (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ (u i)) (Z i)))⟦d i⟧
  refine .of_total (fun i ↦ T.map (e.hom ≫ biproduct.π X i))
    (fun i ↦ T.map (biproduct.ι X i ≫ e.inv)) ?_ fun i ↦ ?_
  · have h : ∑ i, e.hom ≫ (biproduct.π X i ≫ biproduct.ι X i) ≫ e.inv = 𝟙 K := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
        e.hom_inv_id]
    simp only [← T.map_comp, ← T.map_sum, Category.assoc] at h ⊢
    rw [h, T.map_id]
  · have h := (hasChartWeights_constant (F := F) (hZ i) (hu i)).shift (d i)
    rw [sub_add_cancel] at h
    exact (Weil.HasChartWeights ℓ v).prop_of_iso ((T.commShiftIso (d i)).symm.app _) h

end FurtherNotions.WebsterWilliamson

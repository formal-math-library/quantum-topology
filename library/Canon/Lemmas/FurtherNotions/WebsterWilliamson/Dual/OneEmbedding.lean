import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartDuals
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CoordinateCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothLifts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TwoEmbeddings

/-!
# One embedding decides on the weights of the dual

Let an affine scheme be a closed subscheme of a smooth affine scheme. A complex on the affine scheme
has weights at least `v`, if the dual of its direct image to the smooth scheme has weights at most
`-v`. Then the duals on all other charts have the same bound.

## Main results

* `RefinedNotions.hasChartWeights_iff_identityPoint`: one embedding decides.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack LisseEtale DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson Limits

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] {ℓ : ℕ} {v : ℤ}

/-- The images on charts from the empty scheme are zero. -/
theorem isZero_chartImage {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} (hI : I = ⊤)
    {x : S.Points (B ⧸ I)} (hx : IsSmooth x) (V : WeilSystem S F O) :
    IsZero ((chartImage F hx O).obj V) := by
  have h (p : LisseEtale (affineStack k B) F) : p.ideal I = ⊤ := hI ▸ Ideal.map_top p.ofAffine
  exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (NatTrans.ext (funext fun n ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      ModuleCat.hom_ext (LinearMap.ext fun a ↦ (subsingleton_sections hx (h p.unop)).elim _ _)))))))

/-- The direct images of complexes from the empty scheme are zero. -/
theorem isZero_chartImage_mapDerivedPlus {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
    (hI : I = ⊤) {x : S.Points (B ⧸ I)} (hx : IsSmooth x) (K : Plus (WeilSystem S F O)) :
    IsZero ((chartImage F hx O).mapDerivedPlus.obj K) :=
  (WebsterWilliamson.isZero_iff_homology _).2 fun j ↦ (isZero_chartImage hI hx _).of_iso
    (((chartImage F hx O).mapDerivedPlusHomologyIso j).app K)

variable [IsDomain O] [CharZero O] [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {B₀ : Type}
  [CommRing B₀] [Algebra k B₀] [Algebra.Smooth k B₀] {I₀ : Ideal B₀}
  {K : Plus (WeilSystem (affineStack k (B₀ ⧸ I₀)) F O)}

/-- **One embedding decides**: a complex on a closed subscheme of a smooth affine scheme has weights
at least `v`, if and only if the dual of its direct image to that scheme has weights at most
`-v`. -/
theorem hasChartWeights_iff_identityPoint (hK : cohomologyProperty (cartesianSystem _ F O) K) :
    HasChartWeights ℓ v K ↔ ∀ j, HasPointwiseWeights ((dualHomology (affineStack k B₀) F O ℓ j).obj
      (op ((chartImage F isSmooth_identityPoint O).mapDerivedPlus.obj K))) (Set.Iic (-v + j)) := by
  refine ⟨fun h j ↦ h B₀ I₀ _ isSmooth_identityPoint j, fun h B _ _ _ I x hx j ↦ ?_⟩
  let : Algebra (B₀ ⧸ I₀) (B ⧸ I) := (AlgHom.toRingHom x).toAlgebra
  have : IsScalarTower k (B₀ ⧸ I₀) (B ⧸ I) := .of_algebraMap_eq fun c ↦ (AlgHom.commutes x c).symm
  have hx' : (AlgHom.toRingHom x).FormallySmooth :=
    formallySmooth_of_isSmooth (S := affineStack k (B₀ ⧸ I₀)) (y := AlgHom.id k (B₀ ⧸ I₀))
      (fun A _ _ ↦ bijective_mapPoint_id A) hx
  obtain ⟨s, hs, h'⟩ := exists_smooth_lift (I₀ := I₀) (I := I) hx'
  refine hasPointwiseWeights_of_localizations ⟨_, Set.mem_Iic.2 le_rfl⟩ hs fun b hb ↦ ?_
  obtain ⟨i⟩ := nonempty_dualHomology_chartImage_iso (ℓ := ℓ) hK (formallySmooth_algHom (k := k) b)
    (I := I) rfl hx j
  refine .of_iso ?_ i
  obtain hb | ⟨D, _, _, u, e, hu, he⟩ := h' b hb
  · have hI : I.map (Algebra.algHom k B (Localization.Away b)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hb)
        (IsLocalization.Away.algebraMap_isUnit b)
    exact hasPointwiseWeights_of_isZero (Functor.map_isZero _
      (isZero_chartImage_mapDerivedPlus hI _ K).op) _
  · have hu' : u.toRingHom.FormallySmooth := hu.formallySmooth
    let : Algebra B₀ D := u.toRingHom.toAlgebra
    have : IsScalarTower k B₀ D := .of_algebraMap_eq fun c ↦ (u.commutes c).symm
    have : Algebra.Smooth B₀ D := hu
    have : Algebra.Smooth k D := .comp k B₀ D
    have : Algebra.Smooth B (Localization.Away b) := .of_isLocalization_Away b
    have : Algebra.Smooth k (Localization.Away b) := .comp k B _
    refine hasPointwiseWeights_dualHomology_of_algEquiv
      (isSmooth_mapPoint_quotientMap hu' rfl isSmooth_identityPoint) _ he hK (fun j ↦ ?_) j
    obtain ⟨i'⟩ := nonempty_dualHomology_chartImage_iso (ℓ := ℓ) hK hu' rfl isSmooth_identityPoint j
    exact (hasPointwiseWeights_inverseImage (isSmooth_affineMap hu') (h j)).of_iso i'.symm

end RefinedNotions

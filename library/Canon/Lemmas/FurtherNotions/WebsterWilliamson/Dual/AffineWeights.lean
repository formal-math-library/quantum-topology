import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Retractions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SchemeCharts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothStacks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmoothSpace

/-!
# Weights and duality on smooth affine schemes

## Main results

* `WebsterWilliamson.hasSmoothSpace_affineStack`
* `WebsterWilliamson.Weil.hasChartWeights_iff_dualHomology`: a complex on a smooth affine scheme has
  weights at least `v` exactly if its dual has weights at most `-v`.
-/

open CategoryTheory DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack AlgebraicGeometry

/-- A smooth affine scheme is a stack with a smooth space. -/
theorem hasSmoothSpace_affineStack (k B : Type) [Field k] [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] : (affineStack k B).HasSmoothSpace :=
  ⟨_, smooth_algSpec (.of k B), ⟨isoAlgSpec (corepresentableByOfExistsUnique (identityPoint k B)
    fun _ y ↦ ⟨CommAlgCat.ofHom y, AlgHom.ext fun _ ↦ rfl, fun g hg ↦ CommAlgCat.hom_ext
      ((AlgHom.comp_id g.hom).symm.trans hg)⟩)⟩⟩

namespace Weil

variable {k : Type} [Field k] [Fintype k] {B : Type} [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {v : ℤ}
  {K : Plus (WeilSystem (affineStack k B) F O)}

/-- **Weights and duality**: a complex on a smooth affine scheme has weights at least `v` exactly if
its dual has weights at most `-v`. -/
theorem hasChartWeights_iff_dualHomology (hK : cohomologyProperty (cartesianSystem _ F O) K) :
    HasChartWeights ℓ v K ↔ ∀ j, HasPointwiseWeights
      ((dualHomology (affineStack k B) F O ℓ j).obj (op K)) (Set.Iic (-v + j)) := by
  refine ⟨fun h j ↦ ?_, hasChartWeights_of_dualHomology (hasSmoothSpace_affineStack k B) hK⟩
  let a := (AlgEquiv.quotientBot k B).symm
  obtain ⟨e⟩ := nonempty_chartImage_dualHomology_iso (ℓ := ℓ)
    (RefinedNotions.isSmooth_embeddedPoint (a := a)) hK j
  exact RefinedNotions.hasPointwiseWeights_of_chartImage (a := a) (r := .id k B) (fun _ ↦ rfl)
    (RingHom.FormallySmooth.of_bijective Function.bijective_id) ((h B ⊥ _ _ j).of_iso e)

end Weil

end WebsterWilliamson

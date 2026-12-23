import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothInverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Weights

/-!
# The weights of duals and smooth inverse images

## Main results

* `WebsterWilliamson.cohomologyProperty_cartesianSystem_inverseImage`
* `WebsterWilliamson.hasPointwiseWeights_dualHomology_inverseImage`: the dual of a smooth inverse
  image has the weights of the dual.
-/

open CategoryTheory DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {φ : Map S T} (hφ : φ.IsSmooth)

/-- The cohomology sheaves of a smooth inverse image are compatible with inverse images, if those of
the complex are. -/
theorem cohomologyProperty_cartesianSystem_inverseImage {R : Type} [CommRing R]
    {K : Plus (WeilSystem T F R)} (hK : cohomologyProperty (cartesianSystem T F R) K) :
    cohomologyProperty (cartesianSystem S F R)
      ((Weil.inverseImage F hφ R).mapDerivedPlus.obj K) := fun j m ↦
  (IsCartesian S F R).prop_of_iso ((member m).mapIso
    (((Weil.inverseImage F hφ R).mapDerivedPlusHomologyIso j).app K).symm)
      fun _ _ _ ↦ isInverseImage_inverseImage hφ (hK j m _)

/-- The dual of a smooth inverse image has the weights of the dual. -/
theorem hasPointwiseWeights_dualHomology_inverseImage {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] {ℓ : ℕ} {K : Plus (WeilSystem T F O)}
    (hK : cohomologyProperty (cartesianSystem T F O) K) {j : ℤ} {A : Set ℤ}
    (h : HasPointwiseWeights ((Weil.dualHomology T F O ℓ j).obj (op K)) A) :
    HasPointwiseWeights ((Weil.dualHomology S F O ℓ j).obj
      (op ((Weil.inverseImage F hφ O).mapDerivedPlus.obj K))) A := by
  obtain ⟨e⟩ := nonempty_dualHomology_inverseImage_iso hφ ((Functor.const (Discrete Unit)).obj K)
    (fun _ ↦ hK) ℓ j
  exact (hasPointwiseWeights_inverseImage hφ h).of_iso (e.symm.app (op ⟨⟨⟩⟩))

end WebsterWilliamson

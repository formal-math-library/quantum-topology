import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPartsArtin
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations

/-!
# Connected deformations of connections with poles over a chart from degree two on

Bundles on two charts have connected deformations in positive degrees and connections with poles
from degree two on, so the base change of the connections with poles to the affine of a bundle over
a smooth algebra has connected deformations from degree two on.  Degree one is the only one left.

## Main results

* `LanglandsSpectral.PoleChart.injectiveOnShift_chartBaseChange_poleBundleHom_of_two_le`
* `LanglandsSpectral.PoleChart.injectiveOnShift_chartBaseChange_of_degree_one`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet (leftFibrations)

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) {Z : DerivedGeometry.Prestack k} (hZ : IsPostnikovLocal Z.obj)
  (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n) (x : DiscretePoint (P.bundleStack Z).proj)
  [Algebra.Smooth k x.R]

include hZ hi

/-- **Deformations of connections with poles over a bundle are connected from degree two on.** -/
theorem injectiveOnShift_chartBaseChange_poleBundleHom_of_two_le (n : ℕ) :
    InjectiveOnShift (chartBaseChange x (P.poleBundleHom (Z := Z))) (n + 2 : ℕ) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (P.bundleStack Z).points :=
    quasicategory_of_leftFibrations (P.bundleStack Z).property
  have e : ((n + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by omega
  refine injectiveOnShift_chartBaseChange x _ ?_
  rw [e]
  refine InjectiveOnShift.pathFibreProduct (pointSliceMap x) (P.poleBundleHom (Z := Z)).hom
    (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) (P.bundleStack Z).property)
    (P.poleStack Z).property (P.bundleStack Z).property (n + 1)
    (injectiveOnShift_pointSlice x (n + 1)) ?_ (P.injectiveOnShift_bundleStack hZ hi (n + 1)) ?_
    (isPostnikovLocal_diagramStack _ hZ)
  · rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega]
    exact P.injectiveOnShift_poleStack_of_two_le hZ hi n
  · rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    exact P.injectiveOnShift_bundleStack hZ hi n

/-- **All positive degrees from the first.** -/
theorem injectiveOnShift_chartBaseChange_of_degree_one
    (h₁ : InjectiveOnShift (chartBaseChange x (P.poleBundleHom (Z := Z))) 1) (n : ℕ) :
    InjectiveOnShift (chartBaseChange x (P.poleBundleHom (Z := Z))) (n + 1 : ℕ) := by
  cases n with
  | zero => exact h₁
  | succ n => exact P.injectiveOnShift_chartBaseChange_poleBundleHom_of_two_le hZ hi x n

end LanglandsSpectral.PoleChart

end

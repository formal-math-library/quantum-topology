/-
The augmentation of the first steps of a transform and twists.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.ExternalSingleTwist
import Canon.Lemmas.FloerLinks.Homology.AugmentationThreeSteps

/-!
# The augmentation of the first steps of a transform keeps twists

The twist of the external product with a sheaf in degree zero is that of the external product with
the sheaf, term by term, and the augmentations of the two bar complexes respect twists.  So the
augmentation of the three steps before the pushforward of a transform carries their twist to that
of the pullback tensored with the sheaf.

## Main results

* `FloerLinks.pullTensorAugmentation_twist`
-/

open CategoryTheory Category Limits ComplexShape HomologicalComplex₂
open CategoryTheory.Linear CategoryTheory.Linear.RightModule
open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FloerLinks

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'} (φ : Map Z X) (P : Z.Modules) (m : ℤ)

/-- The diagonal comparison at a module, typed by the pullback. -/
def flipDiag (N : X.Modules) :
    (tensorWith (Map.diagonal Z).bimodule).obj
        (((externalProduct Z Z).obj (pullModule φ N)).obj P) ⟶
      (φ.pullTensor P).obj N := by
  let h := flipApp (F₁ := tensorWith φ.bimodule) (E := externalProduct Z Z)
    (F₂ := tensorWith (Map.diagonal Z).bimodule) (G := φ.pullTensor P) (φ.diagonalPullTensorIso P) N
  with_reducible exact h

/-- The two ways of typing the diagonal comparison agree. -/
theorem flipDiag_eq (N : X.Modules) : flipDiag φ P N = diagonalPullTensorAt φ P N := by
  delta flipDiag flipApp diagonalPullTensorAt
  with_reducible_and_instances rfl

/-- The diagonal comparison carries the twists of the steps, in the form of three steps. -/
theorem flipSquare_diagonal (N : X.Modules) :
    FlipSquare (R := X.twist m) (H := Z.twist m) (H₂ := (Z.prod Z).twist m)
      (F₁ := tensorWith φ.bimodule) (E := externalProduct Z Z) (P := P)
      (F₂ := tensorWith (Map.diagonal Z).bimodule) (G := φ.pullTensor P)
      (pullTwist φ m) (externalTwistAt P m) (pullTwist (Map.diagonal Z) m)
      (φ.diagonalPullTensorIso P) (pullTensorTwistIso φ P m) N := by
  delta FlipSquare
  have h := diagonalPullTensorAt_twist φ m P N
  rw [← flipDiag_eq, ← flipDiag_eq] at h
  delta flipDiag externalPullTwist at h
  delta flipTwist pullTwist
  delta GradedRingDiagram.twist
  delta pullTwist at h
  delta GradedRingDiagram.twist at h
  dsimp only at h
  with_reducible_and_instances exact h

/-- The augmentation of the bar complex of a map carries twists in degree zero. -/
theorem keepsInDegreeZero_barToTensor :
    KeepsInDegreeZero (barToTensor φ.bimodule) (twistBarIso φ m) (pullTwist φ m) :=
  fun N => barReindex_comp_barToTensor _ _ _ N

/-- With a sheaf in degree zero the twist of the external product is the one term by term. -/
theorem middleSquare_externalTotalModuleIso :
    MiddleSquare (a := (HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)
      (externalTotalTwistLeftIso Z Z m).hom (externalTotalModuleIso P)
      (termwiseMap (externalTwistAt P m)) :=
  fun K => externalTotalModuleIso_twist P m K

/-- **The augmentation of the first three steps carries their twist to that of the pullback tensored
with `P`.** -/
theorem pullTensorAugmentation_twist
    (M : CochainComplex X.Modules ℤ) :
    ThreeStepsSquare (twistTotalisationBarIso φ m).hom (externalTotalTwistLeftIso Z Z m).hom
      (twistTotalisationBarIso (Map.diagonal Z) m).hom
      (a := (HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)
      (φ.pullTensorAugmentation P) (squareMap (pullTensorTwistIso φ P m)) M :=
  threeStepsSquare_augment (A := X.Modules) (B := Z.Modules) (C := (Z.prod Z).Modules)
    (barToTensor φ.bimodule) (barToTensor (Map.diagonal Z).bimodule)
    (φ.diagonalPullTensorIso P) (externalTotalModuleIso P)
    (twistBarIso φ m) (pullTwist φ m) (keepsInDegreeZero_barToTensor φ m)
    (twistBarIso (Map.diagonal Z) m) (pullTwist (Map.diagonal Z) m)
    (keepsInDegreeZero_barToTensor (Map.diagonal Z) m)
    (externalTotalTwistLeftIso Z Z m).hom (externalTwistAt P m)
    (middleSquare_externalTotalModuleIso P m)
    (pullTensorTwistIso φ P m) (flipSquare_diagonal φ P m) M

end FloerLinks

end

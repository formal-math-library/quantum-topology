/-
The circle pseudomonoid of the oriented bordism bicategory along its identity homomorphism.
-/
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.BordismCells

/-!
# The circle pseudomonoid along the identity homomorphism

* `FurtherNotions.isCirclePseudomonoid_iff`: the circle pseudomonoids of the oriented bordism bicategory
  are the circles along its identity homomorphism.
* `BordismB.BordismBicat.isCirclePseudomonoid_iff_isCircleCells`: these through reflections.
-/

open CategoryTheory Bicategory BordismB

variable {P : BalancedPseudomonoid (BordismBicat 1)}

/-- The circles along the identity homomorphism, through the reflections of the surfaces. -/
theorem BordismB.BordismBicat.isCirclePseudomonoid_iff_isCircleCells :
    (monoidalCells 1).IsCirclePseudomonoid P ↔ P.carrier = circle ∧
      ∃ (ι : P.mul.carrier → ℂ) (κ : P.one.carrier → ℂ),
        (monoidalCells 1).IsCircleCells P.mul ι κ P.assoc.hom P.leftUnit.hom P.rightUnit.hom
          P.braid.hom P.twist.hom :=
  (monoidalCells 1).isCirclePseudomonoid_iff_isCircleCells

/-- **The circle pseudomonoids of the oriented bordism bicategory are the circles along its identity
homomorphism.** -/
theorem FurtherNotions.isCirclePseudomonoid_iff :
    IsCirclePseudomonoid P ↔ (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P :=
  isCirclePseudomonoid_iff_isCircleCells.trans
    BordismBicat.isCirclePseudomonoid_iff_isCircleCells.symm

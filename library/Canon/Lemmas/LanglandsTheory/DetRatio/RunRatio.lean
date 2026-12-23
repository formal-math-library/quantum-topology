import Canon.Lemmas.LanglandsTheory.DetRatio.RunReading
import Canon.Lemmas.LanglandsStatement.RankedRunDet

/-!
# The ratio of a run

A map of the values of a line at the bundles over the algebra of the discs just before and just
after a run has as ratio the element of the relative determinant of the run whose values at the
stages of large exponents are its square ratios, on the disc square of the run with the node before
the run as reference.

## Main definitions

* `LanglandsTheory.beforeSide`, `LanglandsTheory.afterSide`: the sides of the nodes at the two ends.
* `LanglandsTheory.IsRunRatio`: the condition.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} {L : StackLine (bunStack X (hopfGroup k H))}
  {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
  (f : CrossChain A B) (D : RootSet B.chain.operation)

/-- The side of the node just before the run, which is the node of reference. -/
abbrev beforeSide : (runDiscSquare f D.labels D.before).Side :=
  runSide f D.labels_nonempty (agreesOff_refl D.before D.labels)

/-- The side of the node just after the run. -/
abbrev afterSide : (runDiscSquare f D.labels D.before).Side :=
  runSide f D.labels_nonempty (agreesOff_symm D.agreesOff_before_after)

/-- **The ratio of a run**: at the stages of all large exponents the values of the element are the
square ratios of the map of the values of the line. -/
def IsRunRatio
    (a : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
      L.module (sideObj (afterSide f D)))
    (ω : B.chain.RunDet D) : Prop :=
  ∃ e₀, ∀ e, e₀ ≤ e → ∀ (r e' : ℕ)
    (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e) r)
    (hl : (beforeSide f D).IsLattice (afterSide f D) (adjointComodule k H) e e'),
    IsSquareRatio hcov ev (isLattice_self (beforeSide f D) (adjointComodule k H) e) hl
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e)
      r a (ChainPoint.RunDet.family ω ⟨(_, r), hs⟩)

end LanglandsTheory

end

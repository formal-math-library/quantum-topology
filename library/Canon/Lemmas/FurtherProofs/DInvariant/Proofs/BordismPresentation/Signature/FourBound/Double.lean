import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.FourBound.Filling

/-!
# The double of two fillings

A closed oriented 4-manifold covered by two fillings of `Y`, the second reversed, which meet in
their ends alone, `t` to `-t`, has the class of their double.  The difference of two fillings
changes sign when they are exchanged, is kept when both ends are renamed by one diffeomorphism
of `Y`, and does not change when a filling is replaced by one isomorphic to it, where the
isomorphism need only agree with a translation of the end far out.
-/

open scoped Manifold ContDiff Topology

open Set Function Filter

noncomputable section

namespace FurtherProofs.DInvariant.BordismPresentation.Signature

open BordismB

namespace Filling

variable {Y Y' : ClosedOrientedManifold 3} [Nonempty Y.carrier]

omit [Nonempty Y.carrier] in
/-- The flip is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flip :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (flip : ℝ × Y.carrier → ℝ × Y.carrier) :=
  (Diffeomorph.mk (Function.Involutive.toPerm flip fun p => by simp [flip]) contMDiff_flip
    contMDiff_flip).isLocalDiffeomorph

end Filling

end FurtherProofs.DInvariant.BordismPresentation.Signature

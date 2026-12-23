/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.BaseChart
import Canon.Lemmas.FurtherProofs.PushForward.FixedPart
import Canon.Lemmas.FurtherProofs.PushForward.StablePush
import Canon.Lemmas.FurtherProofs.PushForward.TorusDirections

/-!
# The unit class of circles at an element of the torus

The unit class of `k` circles is the push-forward of a Thom class from the trivial connections.  At
an element of the maximal torus where it is not zero only representations whose character vanishes
there kill it.

## Main definitions

* `FurtherProofs.PushForward.IsDetected`: this property.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieStrata Topology
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

variable {ι L : Type} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L} {K P : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

/-- **The unit class of `k` circles is not zero at `t`**: the classes of representations of the
torus that kill it there vanish at `t`. -/
def IsDetected (hF : IsCompactFrame (matrixSubmonoid G) φ b θ) (T : PowerSystem τ d) {k : ℕ} {ε : ℝ}
    (hε : IsOpenEmbedding (circlesTube G d ε k).1)
    (S : SpinorModule (Fin k → G) (Fin k → ThomSpace G d) powerForm) (t : hF.torusGroup) : Prop :=
  ∀ E : T.CirclesK k, (T.twisting k).IsStablePush hε S.thomClass E.val → ∀ f,
    (T.twisting k).IsZeroAlong ((diagonalHom G k).comp hF.torusInclusion) t f E.val →
      equivariantK0.character t f = 0

end FurtherProofs.PushForward

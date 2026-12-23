/-
A cylinder over a sphere glued to a ball, as polarised manifolds.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.HandleCalculus.StandardBalls
import Canon.Lemmas.StatementNotions.SeamAgreement.BordismGluing

/-!
# A cylinder glued to a ball

The outgoing end of the cylinder over a sphere is glued to a ball.  What is left of the boundary of
the two pieces is then the incoming end of the cylinder, which is in the `A`-representation.

## Main results

* `FurtherProofs.exists_boundaryGluing_cylinder`: the cylinder over a sphere is glued to a ball,
  and the boundary of the result is in the `A`-representation.
-/

open Set Function AlgebraicTopology Manifold BVBFV
open scoped Manifold ContDiff unitInterval
open BordismB (ClosedOrientedManifold)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ} [NeZero n]

/-- **A cylinder over a sphere glued to a ball**: the boundary of the result is in the
`A`-representation. -/
theorem exists_boundaryGluing_cylinder :
    ∃ (W : BordismB (ClosedOrientedManifold.sphere n) (ClosedOrientedManifold.empty n))
      (P : PolarisedManifold n)
      (_ : BoundaryGluing (ofBordism (BordismB.cylinder (.sphere n))) (ofBordism W) P),
      P.aPart = univ := by
  obtain ⟨W, -⟩ := HandleCalculus.exists_standardBall (NeZero.one_le (n := n))
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing (BordismB.cylinder (.sphere n)) W.reverse
  refine ⟨W.reverse, _, ofIsGluing h, eq_univ_of_forall ?_⟩
  rintro (x | x)
  exacts [⟨x, rfl⟩, isEmptyElim x]

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

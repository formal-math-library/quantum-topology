import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.MeridianSwap
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Thinner tubes

Pushed radially into a thin ball with one profile on the two sides, the tubes of an exchange are
exchanged by the same map.  So an exchange only sees the germs of its tubes along the cores.

## Main definitions

* `FurtherProofs.DInvariant.HandleCalculus.Wall.squash`: the radial map onto a ball.
-/

open Set Function Filter Topology Metric Manifold

open FurtherProofs.DInvariant.Manifold.CircleSurgery (circleVector norm_circleVector)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus.Wall

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map of space onto the ball of radius `r`, with derivative `r` at the origin. -/
def squash (r : ℝ) (x : E) : E :=
  (r / √(1 + ‖x‖ ^ 2)) • x

/-- The radial map fixes the origin. -/
theorem squash_zero (r : ℝ) : squash r (0 : E) = 0 := smul_zero _

omit [NormedSpace ℝ E] in
/-- The factor of the radial map is positive. -/
theorem squashFactor_pos {r : ℝ} (hr : 0 < r) (x : E) : 0 < r / √(1 + ‖x‖ ^ 2) :=
  div_pos hr (Real.sqrt_pos.2 (by positivity))

/-- The norm of an image. -/
theorem norm_squash {r : ℝ} (hr : 0 < r) (x : E) :
    ‖squash r x‖ = r / √(1 + ‖x‖ ^ 2) * ‖x‖ := by
  rw [squash, norm_smul, Real.norm_of_nonneg (squashFactor_pos hr x).le]

/-- The images are in the ball. -/
theorem norm_squash_lt {r : ℝ} (hr : 0 < r) (x : E) : ‖squash r x‖ < r := by
  rw [norm_squash hr, div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
  gcongr
  exact Real.lt_sqrt_of_sq_lt (by linarith)

end Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map is the chart of the ball of Mathlib. -/
theorem univBall_eq_squash {r : ℝ} (hr : 0 < r) (x : E) :
    OpenPartialHomeomorph.univBall (0 : E) r x = squash r x := by
  simp [OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall,
    OpenPartialHomeomorph.unitBallBall, squash, smul_smul, div_eq_mul_inv]

/-- The radial map is injective. -/
theorem injective_squash {r : ℝ} (hr : 0 < r) : Injective (squash r : E → E) := fun x y h =>
  (OpenPartialHomeomorph.univBall (0 : E) r).injOn (by simp) (by simp)
    (by rw [univBall_eq_squash hr, univBall_eq_squash hr, h])

/-- The radial map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squash {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (squash r : E → E) := fun x =>
  ⟨{ toPartialEquiv := (OpenPartialHomeomorph.univBall (0 : E) r).toPartialEquiv
     open_source := (OpenPartialHomeomorph.univBall (0 : E) r).open_source
     open_target := (OpenPartialHomeomorph.univBall (0 : E) r).open_target
     contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
     contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 (by
       rw [OpenPartialHomeomorph.univBall_target _ hr]
       exact OpenPartialHomeomorph.contDiffOn_univBall_symm) },
    by simp, fun y _ => (univBall_eq_squash hr y).symm⟩

/-- The derivative of the radial map at the origin. -/
theorem hasFDerivAt_squash_zero (r : ℝ) :
    HasFDerivAt (squash r : E → E) (r • ContinuousLinearMap.id ℝ E) 0 := by
  have hc : ContDiff ℝ 1 fun x : E => r / √(1 + ‖x‖ ^ 2) :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity)
      fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  have h := (hc.differentiable (by simp) 0).hasFDerivAt.smul (hasFDerivAt_id (0 : E))
  convert h using 1
  · rfl
  · ext v
    simp

/-- The radial map of Euclidean space preserves the orientation. -/
theorem preserves_squash {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (Manifold.Orientation.euclidean n).Preserves (Manifold.Orientation.euclidean n)
      (squash r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine Manifold.Orientation.preserves_of_connected (isLocalDiffeomorph_squash hr)
    (x₀ := 0) (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_)
  have he : (fun j => fderiv ℝ (squash r) (0 : EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single j (1 : ℝ))) =
      fun j => r • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j := funext fun j => by
    simp [(hasFDerivAt_squash_zero (E := EuclideanSpace ℝ (Fin n)) r).fderiv]
  rw [he, AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
  exact Finset.prod_pos fun _ _ => hr

end FurtherProofs.DInvariant.HandleCalculus.Wall

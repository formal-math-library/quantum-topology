/-
Two motions of a path at one time.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionDifference
import Canon.Lemmas.FurtherProofs.LevelVacua.Connection.Regular

/-!
# Two motions at one time

Two motions of a path at one time differ by a motion of the constant path.  So their operators
agree on the vacua, and covariant constancy along a path may be read with any one motion at each
time.

## Main results

* `LevelVacua.apply_connectionOperator_eq`: any two motions act alike on vacua.
* `LevelVacua.hasDerivAt_of_isMotion`: covariant constancy from one motion.
-/

noncomputable section

open BordismB CFT Filter FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology

namespace LevelVacua

variable {S : MarkedSurface} {m : ℕ} {D : LevelData} {l : S.points → D.Label}

/-- The operator of a motion is additive in its series. -/
theorem motionOperator_sub (a b : PointIndex S m → LaurentSeries ℂ) :
    motionOperator D l (a - b) = motionOperator D l a - motionOperator D l b := by
  classical
  simp only [motionOperator_eq_neg_tupleOperator, ← map_neg, ← map_sub]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.neg_apply, Pi.sub_apply, mul_sub, map_sub]
  abel

/-- The operator of the connection is additive in the series of the motion. -/
theorem connectionOperator_sub (a b σ : PointIndex S m → LaurentSeries ℂ) :
    connectionOperator D l (a - b) σ = connectionOperator D l a σ - connectionOperator D l b σ := by
  simp only [connectionOperator, motionOperator_sub, Pi.sub_apply, mul_sub, HahnSeries.coeff_sub,
    Finset.sum_sub_distrib]
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, sub_smul,
    LinearMap.id_coe, id_eq]
  abel

/-- **Any two motions act alike on the vacua.** -/
theorem apply_connectionOperator_eq {c : ℝ → PointedCurve S m} {t : ℝ}
    {V W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ k σ : PointIndex S m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ) (hW : PointedCurve.IsMotion c t W k)
    (hσ : IsNormalisedConnectionAt (c t) σ) {Φ : Module.Dual ℂ (StateSpace D l m)}
    (hΦ : Φ ∈ vacua D (c t) l) (u : StateSpace D l m) :
    Φ (connectionOperator D l ℓ σ u) = Φ (connectionOperator D l k σ u) := by
  have h := connectionOperator_eq_zero_of_isMotion_const (hV.sub hW) hσ hΦ u
  rwa [connectionOperator_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h

/-- **Covariant constancy of vacua from one motion at the time**, and the normalised series. -/
theorem hasDerivAt_of_isMotion {c : ℝ → PointedCurve S m} {t : ℝ}
    {Φ : ℝ → Module.Dual ℂ (StateSpace D l m)} (hΦ : Φ t ∈ vacua D (c t) l)
    {W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {k σ₀ : PointIndex S m → LaurentSeries ℂ}
    (hW : PointedCurve.IsMotion c t W k) (hσ₀ : IsNormalisedConnectionAt (c t) σ₀)
    (hd : ∀ u, HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator D l k σ₀ u)) t)
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ σ : PointIndex S m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ) (hσ : IsNormalisedConnectionAt (c t) σ)
    (u : StateSpace D l m) :
    HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator D l ℓ σ u)) t := by
  rw [hσ.unique hσ₀, apply_connectionOperator_eq hV hW hσ₀ hΦ]
  exact hd u

end LevelVacua

end

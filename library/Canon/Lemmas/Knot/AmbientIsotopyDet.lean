/-
The differentials of an isotopy from the identity have positive determinant.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isotopies from the identity preserve orientation

A smooth family of diffeomorphisms of a real normed vector space that starts at the identity
consists of maps whose differentials have positive determinant: the determinant depends
continuously on the parameter of the family, never vanishes, and is `1` at the start.

## Main results

* `Knot.det_fderiv_pos_of_isotopy`: the determinant of the differential of each member of the
  family, at each point, is positive.
-/

open scoped ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a member of a jointly differentiable family of maps is the partial
differential of the family. -/
theorem fderiv_slice {Φ : ℝ → E → E} (hΦ : ContDiff ℝ ∞ fun p : ℝ × E => Φ p.1 p.2) (u : ℝ)
    (x : E) : fderiv ℝ (Φ u) x =
      (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  ((hΦ.differentiable (by simp) (u, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right u x)).fderiv

/-- Each member of a jointly smooth family of maps is smooth. -/
theorem contDiff_slice {Φ : ℝ → E → E} (hΦ : ContDiff ℝ ∞ fun p : ℝ × E => Φ p.1 p.2) (u : ℝ) :
    ContDiff ℝ ∞ (Φ u) :=
  hΦ.comp (contDiff_const.prodMk contDiff_id)

/-- The differentials of a smooth family `Φ u` of diffeomorphisms of a real normed vector space,
with inverses `Ψ u` and with `Φ 0` the identity, have positive determinant (in infinite
dimension the determinant is `1` by Mathlib's convention). -/
theorem det_fderiv_pos_of_isotopy {Φ Ψ : ℝ → E → E}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × E => Φ p.1 p.2)
    (hΨ : ContDiff ℝ ∞ fun p : ℝ × E => Ψ p.1 p.2) (hΨΦ : ∀ u x, Ψ u (Φ u x) = x)
    (h0 : ∀ x, Φ 0 x = x) (u : ℝ) (x : E) : 0 < (fderiv ℝ (Φ u) x).det := by
  have hcont : Continuous fun v : ℝ => (fderiv ℝ (Φ v) x).det := by
    have h1 : Continuous fun v : ℝ => fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (v, x) :=
      (hΦ.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun v : ℝ => fderiv ℝ (Φ v) x := by
      simp only [fderiv_slice hΦ]
      exact h1.clm_comp continuous_const
    exact ContinuousLinearMap.continuous_det.comp h2
  have hne : ∀ v : ℝ, (fderiv ℝ (Φ v) x).det ≠ 0 := by
    intro v hv
    have hcomp : (fun y => Ψ v (Φ v y)) = id := funext (hΨΦ v)
    have h1 : fderiv ℝ (fun y => Ψ v (Φ v y)) x =
        (fderiv ℝ (Ψ v) (Φ v x)).comp (fderiv ℝ (Φ v) x) :=
      fderiv_comp x ((contDiff_slice hΨ v).differentiable (by simp) _)
        ((contDiff_slice hΦ v).differentiable (by simp) _)
    rw [hcomp, fderiv_id] at h1
    have h2 := congrArg ContinuousLinearMap.det h1
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
    rw [ContinuousLinearMap.det] at hv
    rw [hv, mul_zero] at h2
    exact one_ne_zero h2
  have h1 : (fderiv ℝ (Φ 0) x).det = 1 := by
    have hid : Φ 0 = id := funext h0
    rw [hid, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  by_contra hneg
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨u, not_lt.1 hneg⟩
    ⟨0, by rw [h1]; exact zero_le_one⟩
  exact hne c hc

end Knot

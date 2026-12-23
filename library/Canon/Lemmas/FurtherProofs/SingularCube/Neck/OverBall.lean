/-
The odd neck over the ball at the end of the tongue.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Surface

/-!
# The neck over the ball

Over the ball the odd neck consists of two sheets, an early and a late one.

## Main results

* `FurtherProofs.SingularCube.IsNeckMap.sq_eq`: the times of the two sheets.
* `FurtherProofs.SingularCube.IsNeckMap.isCompact`: the inside of the neck is compact.
-/

open Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace IsNeckMap

variable {K ε : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)} {f : ℝ × (Circle × ℂ) → ℝ}
  (hj : IsNeckMap K ε j f)
include hj

/-- **The times of the two sheets** of the neck over the ball. -/
theorem sq_eq (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hK : 0 < K) (hK' : K ≤ 1) {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 3) (h : f (t, tonguePoint ε p) = 0) :
    t ^ 2 = 9 - K * p 1 - p 0 ^ 2 - p 2 ^ 2 := by
  have hn (p : EuclideanSpace ℝ (Fin 3)) : ‖(tonguePoint ε p).2‖ = Real.exp (1 / 2 + ε * p 1) := by
    rw [← tonguePoint_smul, norm_tonguePoint]
    rfl
  have hi {p p' : EuclideanSpace ℝ (Fin 3)} (h : tonguePoint ε p = tonguePoint ε p') :
      p 1 = p' 1 := by
    have h1 := Real.exp_injective ((hn p).symm.trans ((congrArg (fun x => ‖x.2‖) h).trans (hn p')))
    exact mul_left_cancel₀ hε.ne' (add_left_cancel h1)
  have hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 9 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg p) hp 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    linarith
  have hp1 : |p 1| ≤ 3 := (PiLp.norm_apply_le p 1).trans hp
  -- the time is bounded
  have ht : t ^ 2 ≤ 12 := by
    obtain ⟨-, h1 | ⟨x, y, h1, -, h2⟩⟩ := hj.of_nonpos _ h.le
    · rw [hn, Real.exp_le_one_iff] at h1
      nlinarith [(abs_le.1 hp1).1]
    · obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 h1
      have h4 : p 1 = y := hi h3
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← h4] at h2
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), (abs_le.1 hp1).1]
  obtain ⟨u, hu⟩ : (t, tonguePoint ε p) ∈ range j := hj.preimage_zero.subset h
  obtain ⟨h1, h2, c, hc, h3, -⟩ := hj.apply u
  rw [hu] at h1 h2 h3
  have hx : IsNeckPoint ε !₂[t, p 0, p 2] u := by
    refine ⟨h2.symm, ?_, Real.exp (1 / 2 + ε * p 1) / c, by positivity, ?_⟩
    · rw [eq_div_iff hε.ne'] at h1
      exact h1.symm.trans (mul_comm _ _)
    · have h4 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
      refine mul_left_cancel₀ h4 (h3.symm.trans ?_)
      have h5 : (1 / 2 + ε * (p 1 + p 2 * Complex.I) : ℂ) =
          (1 / 2 + ε * p 1 : ℝ) + ε * p 2 * Complex.I := by
        push_cast
        ring
      simp only [tonguePoint, h5, Complex.exp_add, Matrix.cons_val]
      push_cast
      field_simp
  have h4 := hj.apply_of_isNeckPoint u _ hx ?_
  · have h5 := hi (Prod.ext_iff.1 (hu.symm.trans h4)).2
    simp only [Matrix.cons_val, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h5
    rw [eq_div_iff hK.ne'] at h5
    linarith
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    linarith [sq_nonneg (p 1)]

/-- **The inside of the neck** is compact. -/
theorem isCompact (hK : 0 < K) (hε : 0 < ε) : IsCompact {x | f x ≤ 0} := by
  refine ((isCompact_Icc (a := -(1 / ε)) (b := 1 / ε)).prod (isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) (Real.exp (1 / 2 + ε * (9 / K)))))).of_isClosed_subset
      (isClosed_le hj.contMDiff_equation.continuous continuous_const) fun x hx => ?_
  obtain ⟨h1, h2⟩ := hj.of_nonpos x hx
  refine ⟨abs_le.1 h1, trivial, mem_closedBall_zero_iff.2 ?_⟩
  obtain h2 | ⟨x, y, rfl, -, h2⟩ := h2
  · exact h2.trans (Real.one_le_exp (by positivity))
  · rw [← tonguePoint_smul, norm_tonguePoint]
    have h3 : y ≤ 9 / K := (le_div_iff₀' hK).2 (h2.trans (sub_le_self _ (sq_nonneg _)))
    exact Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left h3 hε.le) _)

end IsNeckMap

end FurtherProofs.SingularCube

/-
Angles on the universal cover of a solid torus and flows across their levels.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Angles of the solid torus

A submersion of the open solid torus to the circle which is the projection outside a smaller solid
torus lifts to a function on `ℝ × ℂ`.  Some flow, which commutes with the turns, raises this
function at unit speed.

## Main results

* `FurtherProofs.ContactClass.IsCoverAngle`: such functions.
* `FurtherProofs.ContactClass.IsCoverAngle.exists_flow`: the flow.
-/

open Set Function Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- One turn of the cover. -/
def coverTurn : ℝ × ℂ := (2 * Real.pi, 0)

/-- A smooth function without critical points on the universal cover of the solid torus, which
grows by `2π` with each turn and is the parameter of the circle outside the radius `R`. -/
structure IsCoverAngle (Q : ℝ × ℂ → ℝ) (R : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Q
  fderiv_ne_zero : ∀ p, fderiv ℝ Q p ≠ 0
  add_turn : ∀ p, Q (p + coverTurn) = Q p + 2 * Real.pi
  outside : ∀ p : ℝ × ℂ, R ≤ ‖p.2‖ → Q p = p.1

/-- A continuous map of the cover that does not change with a turn and is constant outside a
radius is bounded. -/
theorem exists_bound_of_coverTurn {G : Type*} [NormedAddCommGroup G] {F : ℝ × ℂ → G}
    (hF : Continuous F) (hp : ∀ p, F (p + coverTurn) = F p) {R : ℝ} {c : G}
    (ho : ∀ p : ℝ × ℂ, R < ‖p.2‖ → F p = c) : ∃ C : ℝ≥0, ∀ p, ‖F p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 R)).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) R) hF.continuousOn
  refine ⟨Real.toNNReal (max C ‖c‖), fun p => (Real.le_coe_toNNReal _).trans' ?_⟩
  rcases le_or_gt ‖p.2‖ R with h | h
  · have hper : Periodic (fun t => F (t, p.2)) (2 * Real.pi) := fun t => by
      have := hp (t, p.2)
      rwa [coverTurn, Prod.mk_add_mk, add_zero] at this
    obtain ⟨t, ht, hpt⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
    refine le_max_of_le_left ?_
    rw [show F p = F (t, p.2) from hpt]
    exact hC _ ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 h⟩
  · rw [ho p h]
    exact le_max_right _ _

namespace IsCoverAngle

variable {Q : ℝ × ℂ → ℝ} {R : ℝ}

/-- A smooth field along which the angle grows at unit speed, which is that of the parameter outside
and does not change with a turn: the gradient, scaled. -/
theorem exists_field (h : IsCoverAngle Q R) : ∃ V : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ V ∧
    (∀ p, fderiv ℝ Q p (V p) = 1) ∧ (∀ p, V (p + coverTurn) = V p) ∧
      ∀ p : ℝ × ℂ, R < ‖p.2‖ → V p = (1, 0) := by
  set a : ℝ × ℂ → ℝ := fun p => fderiv ℝ Q p (1, 0) with ha
  set b : ℝ × ℂ → ℝ := fun p => fderiv ℝ Q p (0, 1) with hb
  set c : ℝ × ℂ → ℝ := fun p => fderiv ℝ Q p (0, Complex.I) with hc
  have hd (v : ℝ × ℂ) : ContDiff ℝ ∞ fun p => fderiv ℝ Q p v :=
    (h.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hv (p v : ℝ × ℂ) : fderiv ℝ Q p v = v.1 * a p + v.2.re * b p + v.2.im * c p := by
    have : v = v.1 • ((1 : ℝ), (0 : ℂ)) + v.2.re • ((0 : ℝ), (1 : ℂ)) +
        v.2.im • ((0 : ℝ), Complex.I) := by
      refine Prod.ext (by simp) ?_
      simp [Complex.re_add_im]
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul, ha, hb, hc]
  have hN (p) : a p ^ 2 + b p ^ 2 + c p ^ 2 ≠ 0 := fun h0 => h.fderiv_ne_zero p <|
    ContinuousLinearMap.ext fun v => by
      have h1 : a p = 0 := by nlinarith [sq_nonneg (a p), sq_nonneg (b p), sq_nonneg (c p)]
      have h2 : b p = 0 := by nlinarith [sq_nonneg (a p), sq_nonneg (b p), sq_nonneg (c p)]
      have h3 : c p = 0 := by nlinarith [sq_nonneg (a p), sq_nonneg (b p), sq_nonneg (c p)]
      simp [hv, h1, h2, h3]
  refine ⟨fun p => (a p ^ 2 + b p ^ 2 + c p ^ 2)⁻¹ • (a p, (b p : ℂ) + c p * Complex.I), ?_,
    fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · exact ((((hd _).pow 2).add ((hd _).pow 2)).add ((hd _).pow 2)).inv hN |>.smul
      ((hd _).prodMk ((Complex.ofRealCLM.contDiff.comp (hd _)).add
        ((Complex.ofRealCLM.contDiff.comp (hd _)).mul contDiff_const)))
  · rw [map_smul, hv]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, smul_eq_mul]
    rw [← pow_two, ← pow_two, ← pow_two, inv_mul_cancel₀ (hN p)]
  · have h1 : fderiv ℝ Q (p + coverTurn) = fderiv ℝ Q p := by
      rw [← fderiv_comp_add_right, funext h.add_turn, fderiv_add_const]
    simp only [ha, hb, hc, h1]
  · have h1 : fderiv ℝ Q p = ContinuousLinearMap.fst ℝ ℝ ℂ := by
      refine HasFDerivAt.fderiv (hasFDerivAt_fst.congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp] with q hq
      exact h.outside q (le_of_lt hq)
    simp [ha, hb, hc, h1]

/-- **The flow across the levels**: it raises the angle at unit speed, commutes with the turns and
is the translation of the parameter outside. -/
theorem exists_flow (h : IsCoverAngle Q R) : ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ,
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => Θ p.1 p.2) ∧ (∀ p, Θ 0 p = p) ∧
    (∀ s t p, Θ (s + t) p = Θ s (Θ t p)) ∧ (∀ t p, Q (Θ t p) = Q p + t) ∧
    (∀ t p, Θ t (p + coverTurn) = Θ t p + coverTurn) ∧
    ∀ t, ∀ p : ℝ × ℂ, R < ‖p.2‖ → Θ t p = (p.1 + t, p.2) := by
  obtain ⟨V, hV, hQV, hVt, hVo⟩ := h.exists_field
  have hVt' (p) : fderiv ℝ V (p + coverTurn) = fderiv ℝ V p := by
    rw [← fderiv_comp_add_right, funext hVt]
  obtain ⟨C, hC⟩ := exists_bound_of_coverTurn hV.continuous hVt hVo
  obtain ⟨K, hK⟩ := exists_bound_of_coverTurn (hV.continuous_fderiv (by simp)) hVt' (R := R)
    (c := 0) fun p hp => by
      refine HasFDerivAt.fderiv ((hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) p).congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp] with q hq
      exact hVo q hq
  have hL : LipschitzWith K V := lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable (by simp))
    fun p => by exact_mod_cast hK p
  obtain ⟨Θ, hΘ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hV hL hC
  have huniq {γ : ℝ → ℝ × ℂ} (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (t : ℝ) : γ t = Θ t (γ 0) :=
    congrFun (ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (t₀ := 0)
      (fun _ => hL.lipschitzOnWith) (fun s => ⟨hγ s, mem_univ _⟩) (fun s => ⟨hd s _, mem_univ _⟩)
      (h0 _).symm) t
  refine ⟨Θ, hΘ, h0, hadd, fun t p => ?_, fun t p => ?_, fun t p hp => ?_⟩
  · have hdQ (s : ℝ) : HasDerivAt (fun s => Q (Θ s p) - s) 0 s := by
      have h1 := ((h.contDiff.differentiable (by simp) (Θ s p)).hasFDerivAt.comp_hasDerivAt s
        (hd s p)).sub (hasDerivAt_id s)
      rwa [hQV, sub_self] at h1
    have h2 := is_const_of_deriv_eq_zero (fun s => (hdQ s).differentiableAt)
      (fun s => (hdQ s).deriv) t 0
    simp only [h0, sub_zero] at h2
    linarith
  · have := huniq (γ := fun t => Θ t p + coverTurn) (fun t => by
      rw [hVt]
      exact (hd t p).add_const _) t
    simp only [h0] at this
    exact this.symm
  · have := huniq (γ := fun t => (p.1 + t, p.2)) (fun t => by
      rw [hVo (p.1 + t, p.2) hp]
      exact ((hasDerivAt_id t).const_add p.1).prodMk (hasDerivAt_const t p.2)) t
    simp only [add_zero] at this
    exact this.symm

end IsCoverAngle

end FurtherProofs.ContactClass

end

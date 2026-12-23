/-
A Morse knot turned and sheared so that the minimum before its largest maximum has a free ray.
-/
import Canon.Knot.BridgeNumber
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.StandardCap.Ambient
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The normal position of a Morse knot

A Morse knot of `ℝ³` with `n` maxima of the height is isotopic to a knot whose first coordinate is
a Morse function with `n` maxima and values in `[-3/5, -3/10]`, and which has the following at the
last minimum `tq` before a parameter `tP` of the largest value: the ray from the point of `tq` in
the negative direction of the first axis meets the knot nowhere else.

## Main results

* `Knot.BridgePosition.exists_normal`: the statement above.
-/

open Set Filter NondegenerateCritical
open scoped ContDiff Manifold Topology

noncomputable section

namespace Knot

namespace BridgePosition

/-- Before a nondegenerate maximum a periodic function with nondegenerate critical points has a
last minimum, less than a period away. -/
theorem exists_last_min {x : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic x T) (hM : ∀ t, deriv x t = 0 → deriv (deriv x) t ≠ 0) {tP : ℝ}
    (h0 : deriv x tP = 0) (h1 : deriv (deriv x) tP < 0) :
    ∃ tq, tq < tP ∧ tP < tq + T ∧ deriv x tq = 0 ∧ 0 < deriv (deriv x) tq ∧
      ∀ t ∈ Ioo tq tP, 0 < deriv x t := by
  have hg : Differentiable ℝ (deriv x) :=
    ((contDiff_infty_iff_deriv.1 hx).2).differentiable (by simp)
  have hn : ∀ t, deriv (fun s => -deriv x s) t = -deriv (deriv x) t := fun t => deriv.fun_neg
  have hgp : Function.Periodic (fun s => -deriv x s) T := fun t => by
    simp only [periodic_deriv hp t]
  obtain ⟨c, hc⟩ := exists_isNextCrossing_left (g := fun s => -deriv x s) hg.neg
    (fun t ht => by
      rw [hn]
      exact neg_ne_zero.2 (hM t (neg_eq_zero.1 ht))) hgp hT (d := tP) (by simp [h0])
    (by rw [hn]; linarith)
  obtain ⟨hcd, hc0, -, hc1, -, hne⟩ := hc
  rw [hn] at hc1
  refine ⟨c, hcd, ?_, neg_eq_zero.1 hc0, by linarith, fun t ht => ?_⟩
  · have hprev : deriv x (tP - T) = 0 := by rw [(periodic_deriv hp).sub_eq, h0]
    rcases lt_trichotomy (tP - T) c with h | h | h
    · linarith
    · exfalso
      have h3 := (periodic_deriv (periodic_deriv hp)).sub_eq tP
      rw [h] at h3
      linarith
    · exact absurd (by simp [hprev]) (hne (tP - T) ⟨h, by linarith⟩)
  · obtain ⟨s₀, hs₀, hs₀I⟩ := ((eventually_neg_of_deriv_neg (hg.neg c) hc0
      ((hn c).trans_lt hc1)).and (Ioo_mem_nhdsGT hcd)).exists
    exact neg_lt_zero.1 (neg_of_forall_ne_zero hg.neg.continuous hne hs₀I hs₀ t ht)

/-- **The normal position of a Morse knot.** -/
theorem exists_normal (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) {n : ℕ} (hn : (heightMaxima K).encard = n) :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (tq tP : ℝ),
      K.IsotopicB L ∧ (∀ t, -(3 / 5) ≤ (L 0 t) 0 ∧ (L 0 t) 0 ≤ -(3 / 10)) ∧
      (∀ t, deriv (fun t => (L 0 t) 0) t = 0 → deriv (deriv fun t => (L 0 t) 0) t ≠ 0) ∧
      tq < tP ∧ tP < tq + 2 * Real.pi ∧ (∀ t, (L 0 t) 0 ≤ (L 0 tP) 0) ∧
      deriv (fun t => (L 0 t) 0) tP = 0 ∧ deriv (deriv fun t => (L 0 t) 0) tP < 0 ∧
      deriv (fun t => (L 0 t) 0) tq = 0 ∧ 0 < deriv (deriv fun t => (L 0 t) 0) tq ∧
      (∀ t ∈ Ioo tq tP, 0 < deriv (fun t => (L 0 t) 0) t) ∧
      (∀ t, (L 0 t) 1 = (L 0 tq) 1 → (L 0 t) 2 = (L 0 tq) 2 → (L 0 t) 0 ≤ (L 0 tq) 0 →
        ∃ k : ℤ, t - tq = k * (2 * Real.pi)) ∧
      {t | t ∈ Ico 0 (2 * Real.pi) ∧ IsLocalMax (fun t => (L 0 t) 0) t}.encard = n := by
  -- the height becomes the first coordinate
  obtain ⟨L₁, hL₁, hf₁⟩ := K.exists_isotopic_of_ambient
    (fun u v => !₂[Real.cos (u * (Real.pi / 2)) * v 0 + Real.sin (u * (Real.pi / 2)) * v 2, v 1,
      -Real.sin (u * (Real.pi / 2)) * v 0 + Real.cos (u * (Real.pi / 2)) * v 2])
    (fun u v => !₂[Real.cos (u * (Real.pi / 2)) * v 0 - Real.sin (u * (Real.pi / 2)) * v 2, v 1,
      Real.sin (u * (Real.pi / 2)) * v 0 + Real.cos (u * (Real.pi / 2)) * v 2])
    (Link.contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ => Link.differentiable_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ v => by
      ext i
      fin_cases i <;> simp
      · linear_combination v 0 * Real.sin_sq_add_cos_sq (u * (Real.pi / 2))
      · linear_combination v 2 * Real.sin_sq_add_cos_sq (u * (Real.pi / 2)))
    (fun v => by ext i; fin_cases i <;> simp)
  have hx₁ : ∀ t, (L₁ 0 t) 0 = K.height 0 t := fun t => by simp [hf₁, Link.height]
  -- the height is scaled into the window
  obtain ⟨sM, -, hsM⟩ := L₁.exists_forall_coord_le 0 0
  obtain ⟨sm, -, hsm⟩ := L₁.exists_forall_coord_ge 0 0
  set R : ℝ := |(L₁ 0 sM) 0| + |(L₁ 0 sm) 0| + 1 with hR
  have hRpos : 0 < R := by positivity
  set a : ℝ := 3 / 20 / R with ha
  have hapos : 0 < a := by positivity
  obtain ⟨L₂, hL₂, hf₂⟩ := L₁.exists_isotopic_smul hapos
  obtain ⟨L₃, hL₃, hf₃⟩ := L₂.exists_isotopic_translate !₂[9 / 20, 0, 0]
  have hx₃ : ∀ t, (L₃ 0 t) 0 = a * (L₁ 0 t) 0 - 9 / 20 := fun t => by simp [hf₃, hf₂]
  have hbound : ∀ t, -(3 / 5) ≤ (L₃ 0 t) 0 ∧ (L₃ 0 t) 0 ≤ -(3 / 10) := fun t => by
    have h1 : |(L₁ 0 t) 0| ≤ R := abs_le.2
      ⟨by linarith [hsm t, neg_abs_le ((L₁ 0 sm) 0), abs_nonneg ((L₁ 0 sM) 0)],
        by linarith [hsM t, le_abs_self ((L₁ 0 sM) 0), abs_nonneg ((L₁ 0 sm) 0)]⟩
    have h2 : |a * (L₁ 0 t) 0| ≤ 3 / 20 := by
      rw [abs_mul, abs_of_pos hapos]
      exact (mul_le_mul_of_nonneg_left h1 hapos.le).trans_eq (div_mul_cancel₀ _ hRpos.ne')
    rw [hx₃]
    constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
  set x : ℝ → ℝ := fun t => a * K.height 0 t - 9 / 20 with hx
  have hzs : ContDiff ℝ ∞ (K.height 0) := K.contDiff_coord 0 2
  have hxs : ContDiff ℝ ∞ x := (contDiff_const.mul hzs).sub contDiff_const
  have hxp : Function.Periodic x (2 * Real.pi) := fun t => by
    simp only [hx, Link.height, K.periodic 0 t]
  have hd₁ : deriv x = fun t => a * deriv (K.height 0) t := funext fun t =>
    (((hzs.differentiable (by simp) t).hasDerivAt.const_mul a).sub_const _).deriv
  have hd₂ : ∀ t, deriv (deriv x) t = a * deriv (deriv (K.height 0)) t := fun t => by
    rw [hd₁]
    exact ((((contDiff_infty_iff_deriv.1 hzs).2).differentiable (by simp) t).hasDerivAt.const_mul
      a).deriv
  have hM : ∀ t, deriv x t = 0 → deriv (deriv x) t ≠ 0 := fun t ht => by
    rw [hd₁] at ht
    rw [hd₂]
    exact mul_ne_zero hapos.ne' (hK 0 t ((mul_eq_zero.1 ht).resolve_left hapos.ne'))
  -- the largest maximum and the minimum before it
  have hx₃' : ∀ t, (L₃ 0 t) 0 = x t := fun t => by rw [hx₃, hx₁]
  obtain ⟨tP, -, hmax⟩ := L₃.exists_forall_coord_le 0 0
  simp only [hx₃'] at hmax
  have hlm : IsLocalMax x tP := Filter.Eventually.of_forall hmax
  obtain ⟨hP0, hP1⟩ := (NondegenerateCritical.isLocalMax_iff
    (hxs.of_le (WithTop.coe_le_coe.2 le_top)) hM tP).1 hlm
  obtain ⟨tq, hqP, hPq, hq0, hq1, hpos⟩ :=
    exists_last_min hxs Real.two_pi_pos hxp hM hP0 hP1
  -- the shear that frees the ray
  have hopen : IsOpen {t | x t < x tq} := isOpen_lt hxs.continuous continuous_const
  obtain ⟨v, hv⟩ := (Manifold.dense_compl_image_of_contMDiffOn
    (I := 𝓘(ℝ, ℝ)) (F := ℝ × ℝ)
    (f := fun t => (((L₃ 0 t) 1 - (L₃ 0 tq) 1) / (x tq - x t),
      ((L₃ 0 t) 2 - (L₃ 0 tq) 2) / (x tq - x t))) hopen
    (contMDiffOn_iff_contDiffOn.2 (((((L₃.contDiff_coord 0 1).sub contDiff_const).contDiffOn.div
      (contDiff_const.sub hxs).contDiffOn fun t ht => (sub_pos.2 ht).ne').prodMk
      (((L₃.contDiff_coord 0 2).sub contDiff_const).contDiffOn.div
      (contDiff_const.sub hxs).contDiffOn fun t ht => (sub_pos.2 ht).ne')).of_le (by simp)))
    (by simp)).nonempty
  obtain ⟨L, hL, hf⟩ := L₃.exists_isotopic_of_ambient
    (fun u p => !₂[p 0, p 1 + u * v.1 * (p 0 - x tq), p 2 + u * v.2 * (p 0 - x tq)])
    (fun u p => !₂[p 0, p 1 - u * v.1 * (p 0 - x tq), p 2 - u * v.2 * (p 0 - x tq)])
    (Link.contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ => Link.differentiable_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ p => by ext i; fin_cases i <;> simp)
    (fun p => by ext i; fin_cases i <;> simp)
  have hLx : (fun t => (L 0 t) 0) = x := funext fun t => by simp [hf, hx₃']
  have hLx' : ∀ t, (L 0 t) 0 = x t := congrFun hLx
  refine ⟨L, tq, tP, ((hL₁.trans hL₂).trans hL₃).trans hL, fun t => ?_, ?_, hqP, hPq,
    fun t => ?_, ?_, ?_, ?_, ?_, ?_, fun t h1 h2 h3 => ?_, ?_⟩
  · rw [hLx', ← hx₃']
    exact hbound t
  · rw [hLx]
    exact hM
  · rw [hLx', hLx']
    exact hmax t
  · rw [hLx]; exact hP0
  · rw [hLx]; exact hP1
  · rw [hLx]; exact hq0
  · rw [hLx]; exact hq1
  · rw [hLx]; exact hpos
  · rw [hLx', hLx'] at h3
    simp [hf, hx₃'] at h1 h2
    rcases lt_or_eq_of_le h3 with h | h
    · refine absurd ⟨t, h, ?_⟩ hv
      have h' : x tq - x t ≠ 0 := (sub_pos.2 h).ne'
      refine Prod.ext ?_ ?_
      · show _ / _ = v.1
        rw [div_eq_iff h']
        linear_combination h1
      · show _ / _ = v.2
        rw [div_eq_iff h']
        linear_combination h2
    · simp only [h, sub_self, mul_zero, add_zero] at h1 h2
      refine (L₃.injective (i := 0) (j := 0) ?_).2
      ext i
      fin_cases i
      · simp [hx₃', h]
      · exact h1
      · exact h2
  · rw [hLx, ← hn, heightMaxima]
    change _ = {p | ∃ t, K 0 t = p ∧ IsLocalMax (fun s => K 0 s 2) t}.encard
    rw [K.encard_setOf_isLocalMax_coord 0 2]
    congr 1
    ext t
    refine and_congr_right fun _ => Filter.eventually_congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [hx, Link.height, sub_le_sub_iff_right, mul_le_mul_iff_of_pos_left hapos]

end BridgePosition

end Knot

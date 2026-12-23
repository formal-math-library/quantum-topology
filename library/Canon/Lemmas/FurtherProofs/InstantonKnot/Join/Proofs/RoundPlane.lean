/-
The plane without a segment and the outside of the unit circle.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Fold
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ellipses and circles

The double covering of the plane carries the circles outside the unit circle to ellipses about the
slit.  Far out these ellipses are deformed to circles again.

## Main result

* `FurtherProofs.InstantonKnot.Join.exists_roundPlane`: the diffeomorphism.
-/

open scoped Manifold ContDiff
open Set Real
open Complex (normSq)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- The numbers `a n` and `b n` are the half axes of the image of the circle with the radius `√n`,
divided by `√n`. -/
private structure IsAxes (a b : ℝ → ℝ) : Prop where
  contDiffOn_left : ContDiffOn ℝ ∞ a (Ioi 0)
  contDiffOn_right : ContDiffOn ℝ ∞ b (Ioi 0)
  le_left : ∀ n > 1, (1 - n⁻¹) / 2 ≤ a n
  le_right : ∀ n > 1, (1 + n⁻¹) / 2 ≤ b n
  deriv_left : ∀ n > 1, 0 < a n + 2 * n * deriv a n
  deriv_right : ∀ n > 1, 0 < b n + 2 * n * deriv b n
  near : ∀ n ≤ exp (4 * π), a n = (1 - n⁻¹) / 2 ∧ b n = (1 + n⁻¹) / 2
  far : ∀ n ≥ exp (12 * π), a n = 1 ∧ b n = 1

private theorem exists_isAxes : ∃ a b : ℝ → ℝ, IsAxes a b := by
  have hπ : 0 < exp (12 * π) - exp (4 * π) := by
    rw [sub_pos, exp_lt_exp]
    linarith [pi_pos]
  let c (n : ℝ) : ℝ := smoothTransition ((n - exp (4 * π)) / (exp (12 * π) - exp (4 * π)))
  have hc : ContDiff ℝ ∞ c := smoothTransition.contDiff.comp (by fun_prop)
  have hc0 (n : ℝ) : 0 ≤ c n := smoothTransition.nonneg _
  have hc' (n : ℝ) : 0 ≤ deriv c n :=
    (smoothTransition.monotone.comp fun x y h => by gcongr : Monotone c).deriv_nonneg
  let a (n : ℝ) : ℝ := (1 - n⁻¹) / 2 + c n * ((1 + n⁻¹) / 2)
  let b (n : ℝ) : ℝ := (1 + n⁻¹) / 2 + c n * ((1 - n⁻¹) / 2)
  have hi {n : ℝ} (hn : n ∈ Ioi 0) : ContDiffAt ℝ ∞ (fun n : ℝ => n⁻¹) n :=
    contDiffAt_inv ℝ (ne_of_gt hn)
  have ha {n : ℝ} (hn : 1 < n) : (1 - n⁻¹) / 2 ≤ a n :=
    le_add_of_nonneg_right (mul_nonneg (hc0 n) (by positivity))
  have hb {n : ℝ} (hn : 1 < n) : (1 + n⁻¹) / 2 ≤ b n :=
    le_add_of_nonneg_right (mul_nonneg (hc0 n) (by linarith [inv_lt_one_of_one_lt₀ hn]))
  have hd {n : ℝ} (hn : 1 < n) : a n + 2 * n * deriv a n = b n + deriv c n * (n + 1) ∧
      b n + 2 * n * deriv b n = a n + deriv c n * (n - 1) := by
    have h1 : n ≠ 0 := by linarith
    have h2 : HasDerivAt (fun n : ℝ => n⁻¹) (-(n ^ 2)⁻¹) n := hasDerivAt_inv h1
    have h3 : HasDerivAt c (deriv c n) n := (hc.differentiable (by simp) n).hasDerivAt
    have h4 : deriv a n = _ := (((h2.const_sub 1).div_const 2).add
      (h3.mul ((h2.const_add 1).div_const 2))).deriv
    have h5 : deriv b n = _ := (((h2.const_add 1).div_const 2).add
      (h3.mul ((h2.const_sub 1).div_const 2))).deriv
    rw [h4, h5]
    simp only [a, b]
    constructor <;> field_simp <;> ring
  refine ⟨a, b, fun n hn => ?_, fun n hn => ?_, fun n => ha, fun n => hb, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · exact (((contDiffAt_const.sub (hi hn)).div_const _).add
      (hc.contDiffAt.mul ((contDiffAt_const.add (hi hn)).div_const _))).contDiffWithinAt
  · exact (((contDiffAt_const.add (hi hn)).div_const _).add
      (hc.contDiffAt.mul ((contDiffAt_const.sub (hi hn)).div_const _))).contDiffWithinAt
  · rw [(hd hn).1]
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) (hb hn))
      (mul_nonneg (hc' n) (by linarith))
  · rw [(hd hn).2]
    exact add_pos_of_pos_of_nonneg
      (lt_of_lt_of_le (by linarith [inv_lt_one_of_one_lt₀ hn]) (ha hn))
      (mul_nonneg (hc' n) (by linarith))
  · have h : c n = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hπ.le)
    simp [a, b, h]
  · have h : c n = 1 := smoothTransition.one_of_one_le ((one_le_div hπ).2 (by linarith))
    simp only [a, b, h]
    constructor <;> ring

/-- The map of the circles to the ellipses with the half axes `a` and `b`. -/
private def toEllipse (a b : ℝ → ℝ) (z : ℂ) : ℂ := ⟨z.re * a (normSq z), z.im * b (normSq z)⟩

private theorem one_lt_normSq_iff {z : ℂ} : 1 < normSq z ↔ 1 < ‖z‖ := by
  rw [Complex.normSq_eq_norm_sq, one_lt_sq_iff₀ (norm_nonneg _)]

/-- Larger circles have larger axes. -/
private theorem mul_sq_lt {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi 0)) (hk0 : ∀ n > 1, 0 < k n)
    (hk' : ∀ n > 1, 0 < k n + 2 * n * deriv k n) {n m : ℝ} (h : 1 < n) (h' : n < m) :
    n * k n ^ 2 < m * k m ^ 2 := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) (f := fun n => n * k n ^ 2)
    (continuousOn_id.mul ((hk.continuousOn.mono (Ioi_subset_Ioi zero_le_one)).pow 2))
    (fun l hl => ?_) h (h.trans h') h'
  rw [interior_Ioi] at hl
  have h1 : HasDerivAt k (deriv k l) l :=
    ((hk.contDiffAt (Ioi_mem_nhds (zero_lt_one.trans hl))).differentiableAt
      (by simp)).hasDerivAt
  have h2 : deriv (fun n => n * k n ^ 2) l = _ := ((hasDerivAt_id l).mul (h1.pow 2)).deriv
  rw [h2]
  refine (mul_pos (hk0 l hl) (hk' l hl)).trans_eq ?_
  simp
  ring

namespace IsAxes

variable {a b : ℝ → ℝ} (h : IsAxes a b)
include h

private theorem left_pos {n : ℝ} (hn : 1 < n) : 0 < a n :=
  lt_of_lt_of_le (by linarith [inv_lt_one_of_one_lt₀ hn]) (h.le_left n hn)

private theorem right_pos {n : ℝ} (hn : 1 < n) : 0 < b n :=
  lt_of_lt_of_le (by positivity) (h.le_right n hn)

private theorem contDiffAt {z : ℂ} (hz : 1 < normSq z) : ContDiffAt ℝ ∞ (toEllipse a b) z := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have h2 {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi 0)) :
      ContDiffAt ℝ ∞ (fun z => k (normSq z)) z :=
    (hk.contDiffAt (Ioi_mem_nhds (zero_lt_one.trans hz))).comp z h1.contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    ((Complex.reCLM.contDiff.contDiffAt.mul (h2 h.contDiffOn_left)).prodMk
      (Complex.imCLM.contDiff.contDiffAt.mul (h2 h.contDiffOn_right)))

private theorem det_pos {z : ℂ} (hz : 1 < normSq z) : 0 < (fderiv ℝ (toEllipse a b) z).det := by
  have h1 : HasFDerivAt (fun z : ℂ => normSq z)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    simp only [Complex.normSq_apply]
    refine ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)).congr_fderiv ?_
    ext v
    simp
    ring
  have h2 {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi 0)) :
      HasDerivAt k (deriv k (normSq z)) (normSq z) :=
    ((hk.contDiffAt (Ioi_mem_nhds (zero_lt_one.trans hz))).differentiableAt (by simp)).hasDerivAt
  have h3 : fderiv ℝ (toEllipse a b) z = _ := (Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((Complex.reCLM.hasFDerivAt.mul ((h2 h.contDiffOn_left).comp_hasFDerivAt z h1)).prodMk
      (Complex.imCLM.hasFDerivAt.mul
        ((h2 h.contDiffOn_right).comp_hasFDerivAt z h1)))).fderiv
  have h4 := mul_pos (h.right_pos hz) (h.deriv_left _ hz)
  have h5 := mul_pos (h.left_pos hz) (h.deriv_right _ hz)
  have h6 := Complex.normSq_apply z
  rw [h3, Manifold.det_eq_complexCross, Manifold.complexCross]
  simp
  generalize normSq z = n at *
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (zero_lt_one.trans hz)]
  refine lt_of_lt_of_eq (b := z.re * z.re * (b n * (a n + 2 * n * deriv a n)) +
    z.im * z.im * (a n * (b n + 2 * n * deriv b n))) ?_ ?_
  · rcases le_total (b n * (a n + 2 * n * deriv a n)) (a n * (b n + 2 * n * deriv b n)) with h | h
    · linarith [mul_le_mul_of_nonneg_left h (mul_self_nonneg z.im),
        mul_pos (show 0 < z.re * z.re + z.im * z.im by linarith) h4]
    · linarith [mul_le_mul_of_nonneg_left h (mul_self_nonneg z.re),
        mul_pos (show 0 < z.re * z.re + z.im * z.im by linarith) h5]
  · linear_combination (a n * b n) * (-h6)

private theorem injOn : InjOn (toEllipse a b) {z | 1 < normSq z} := by
  have h0 : ∀ z, 1 < normSq z → ∀ w, toEllipse a b z = toEllipse a b w →
      ¬ normSq z < normSq w := by
    intro z hz w hzw hlt
    have h1 := mul_sq_lt h.contDiffOn_left (fun _ => h.left_pos) h.deriv_left hz hlt
    have h2 := mul_sq_lt h.contDiffOn_right (fun _ => h.right_pos) h.deriv_right hz hlt
    have h3 : z.re * a (normSq z) = w.re * a (normSq w) := congrArg Complex.re hzw
    have h4 : z.im * b (normSq z) = w.im * b (normSq w) := congrArg Complex.im hzw
    have h5 := h.left_pos hz
    have h6 := h.right_pos hz
    have h7 := Complex.normSq_apply z
    have h8 := Complex.normSq_apply w
    generalize normSq z = n at *
    generalize normSq w = m at *
    have h9 : (z.re ^ 2 * m - w.re ^ 2 * n) * (n * a n ^ 2) =
        w.re ^ 2 * n * (m * a m ^ 2 - n * a n ^ 2) := by
      linear_combination (n * m * (z.re * a n + w.re * a m)) * h3
    have h10 : (z.im ^ 2 * m - w.im ^ 2 * n) * (n * b n ^ 2) =
        w.im ^ 2 * n * (m * b m ^ 2 - n * b n ^ 2) := by
      linear_combination (n * m * (z.im * b n + w.im * b m)) * h4
    have h11 : 0 ≤ z.re ^ 2 * m - w.re ^ 2 * n := nonneg_of_mul_nonneg_left
      (h9.symm ▸ mul_nonneg (by positivity) (by linarith)) (by positivity : 0 < n * a n ^ 2)
    have h12 : 0 ≤ z.im ^ 2 * m - w.im ^ 2 * n := nonneg_of_mul_nonneg_left
      (h10.symm ▸ mul_nonneg (by positivity) (by linarith)) (by positivity : 0 < n * b n ^ 2)
    have h13 : z.re ^ 2 * m - w.re ^ 2 * n + (z.im ^ 2 * m - w.im ^ 2 * n) = 0 := by
      linear_combination n * h8 - m * h7
    rw [show z.re ^ 2 * m - w.re ^ 2 * n = 0 by linarith, zero_mul, eq_comm, mul_eq_zero,
      or_iff_left (by linarith), mul_eq_zero, or_iff_left (by linarith)] at h9
    rw [show z.im ^ 2 * m - w.im ^ 2 * n = 0 by linarith, zero_mul, eq_comm, mul_eq_zero,
      or_iff_left (by linarith), mul_eq_zero, or_iff_left (by linarith)] at h10
    linarith
  intro z hz w hw hzw
  have h1 : normSq z = normSq w :=
    le_antisymm (not_lt.1 (h0 w hw z hzw.symm)) (not_lt.1 (h0 z hz w hzw))
  have h2 : z.re * a (normSq z) = w.re * a (normSq w) := congrArg Complex.re hzw
  have h3 : z.im * b (normSq z) = w.im * b (normSq w) := congrArg Complex.im hzw
  rw [← h1] at h2 h3
  exact Complex.ext (mul_right_cancel₀ (h.left_pos hz).ne' h2)
    (mul_right_cancel₀ (h.right_pos hz).ne' h3)

private theorem eq_fold {z : ℂ} (hz : normSq z ≤ exp (4 * π)) : toEllipse a b z = fold z := by
  obtain ⟨h1, h2⟩ := h.near _ hz
  refine Complex.ext ?_ ?_
  · rw [re_fold, mul_div_assoc, ← h1]
    rfl
  · rw [im_fold, mul_div_assoc, ← h2]
    rfl

private theorem notMem_slit {z : ℂ} (hz : 1 < normSq z) : toEllipse a b z ∉ slit := by
  rintro ⟨h1, h2⟩
  have h3 : z.re = 0 := (mul_eq_zero.1 h1).resolve_right (h.left_pos hz).ne'
  have h4 := h.le_right _ hz
  have h5 := Complex.normSq_apply z
  have h6 : (z.im * b (normSq z)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h2
  generalize normSq z = n at *
  have h7 : (n + 1) / 2 ≤ n * b n := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ n))
    field_simp
  have h8 : (n * b n) ^ 2 ≤ n := by
    rw [h3, mul_zero, zero_add] at h5
    calc (n * b n) ^ 2 = (z.im * b n) ^ 2 * n := by rw [h5]; ring
      _ ≤ 1 * n := by gcongr
      _ = n := one_mul n
  linarith [pow_le_pow_left₀ (by linarith) h7 2, mul_pos (sub_pos.2 hz) (sub_pos.2 hz)]

/-- Every point off the slit lies on one of the ellipses. -/
private theorem exists_eq {z : ℂ} (hz : z ∉ slit) : ∃ w, 1 < normSq w ∧ toEllipse a b w = z := by
  obtain ⟨u, hu, rfl⟩ := exists_fold_eq z
  have hu : 1 < normSq u := one_lt_normSq_iff.2 (lt_of_le_of_ne hu fun h =>
    hz ((fold_mem_slit_iff (norm_pos_iff.1 (h ▸ one_pos))).2 h.symm))
  rcases le_or_gt (normSq u) (exp (4 * π)) with h1 | h1
  · exact ⟨u, hu, h.eq_fold h1⟩
  have h2 : 1 < exp (4 * π) := one_lt_exp_iff.2 (by positivity)
  obtain ⟨h3, h4⟩ := h.near _ le_rfl
  have h5 := h.le_left _ hu
  have h6 := h.le_right _ hu
  have h7 := Complex.normSq_apply u
  have hre := re_fold u
  have him := im_fold u
  rw [mul_div_assoc] at hre him
  generalize normSq u = n at *
  generalize exp (4 * π) = m at *
  have hc {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi 0)) (hk0 : ∀ n > 1, 0 < k n) (x : ℝ) :
      ContinuousOn (fun n => (x / k n) ^ 2) (Icc m n) :=
    (continuousOn_const.div (hk.continuousOn.mono fun l hl =>
      (zero_lt_one.trans h2).trans_le hl.1) fun l hl => (hk0 l (h2.trans_le hl.1)).ne').pow 2
  have h8 : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
  have h9 : 0 < n⁻¹ := inv_pos.2 (by linarith)
  have h10 : n⁻¹ < m⁻¹ := inv_strictAnti₀ (by linarith) h1
  have h11 : m * m⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h12 : n * n⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h13 : m + m⁻¹ ≤ n + n⁻¹ := by
    have h14 : m⁻¹ - n⁻¹ = (n - m) * (m⁻¹ * n⁻¹) := by
      linear_combination n⁻¹ * h11 - m⁻¹ * h12
    linarith [mul_le_of_le_one_right (sub_nonneg.2 h1.le)
      (mul_le_one₀ h8.le h9.le (h10.trans h8).le)]
  have hle {x α β : ℝ} (h : α ≤ β) (h' : 0 < α) : (x * α / β) ^ 2 ≤ x ^ 2 := by
    rw [mul_div_assoc, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg x) (pow_le_one₀
      (div_nonneg h'.le (h'.le.trans h)) ((div_le_one (h'.trans_le h)).2 h))
  have hge {x α β : ℝ} (h : m * β ^ 2 ≤ n * α ^ 2) (h' : 0 < β) :
      x ^ 2 * m ≤ n * (x * α / β) ^ 2 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]
  let G (l : ℝ) : ℝ := ((fold u).re / a l) ^ 2 + ((fold u).im / b l) ^ 2 - l
  have hGn : G n ≤ 0 := by
    have h14 := hle (x := u.re) h5 (by linarith)
    have h15 := hle (x := u.im) h6 (by linarith)
    rw [← hre] at h14
    rw [← him] at h15
    simp only [G]
    linarith
  have hGm : 0 ≤ G m := by
    have h14 := hge (x := u.re) (α := (1 - n⁻¹) / 2) (β := (1 - m⁻¹) / 2) (by
      linear_combination h13 / 4 + (m⁻¹ / 4 - 1 / 2) * h11 - (n⁻¹ / 4 - 1 / 2) * h12) (by linarith)
    have h15 := hge (x := u.im) (α := (1 + n⁻¹) / 2) (β := (1 + m⁻¹) / 2) (by
      linear_combination h13 / 4 + (m⁻¹ / 4 + 1 / 2) * h11 - (n⁻¹ / 4 + 1 / 2) * h12) (by linarith)
    rw [← hre, ← h3] at h14
    rw [← him, ← h4] at h15
    refine nonneg_of_mul_nonneg_right (a := n) ?_ (by linarith)
    simp only [G]
    linear_combination h14 + h15 + m * h7
  obtain ⟨l, hl, hGl : G l = 0⟩ := intermediate_value_Icc' h1.le
    (((hc h.contDiffOn_left (fun _ => h.left_pos) (fold u).re).add
      (hc h.contDiffOn_right (fun _ => h.right_pos) (fold u).im)).sub continuousOn_id)
    (show (0 : ℝ) ∈ Icc (G n) (G m) from ⟨hGn, hGm⟩)
  have h14 : normSq ⟨(fold u).re / a l, (fold u).im / b l⟩ = l := by
    rw [Complex.normSq_apply]
    linear_combination hGl
  have h15 : 1 < l := h2.trans_le hl.1
  refine ⟨⟨(fold u).re / a l, (fold u).im / b l⟩, h14.symm ▸ h15, ?_⟩
  simp only [toEllipse, h14]
  exact Complex.ext (div_mul_cancel₀ _ (h.left_pos h15).ne')
    (div_mul_cancel₀ _ (h.right_pos h15).ne')

end IsAxes

/-- Ellipses about the slit are carried to the circles outside the unit circle. -/
theorem exists_roundPlane : ∃ g : OpenPartialHomeomorph ℂ ℂ, g.source = slitᶜ ∧
    g.target = {z | 1 < ‖z‖} ∧ ContDiffOn ℝ ∞ g g.source ∧ ContDiffOn ℝ ∞ g.symm g.target ∧
    (∀ w, 1 < ‖w‖ → ‖w‖ < Real.exp (2 * Real.pi) → g (fold w) = w) ∧ ∀ z, far ≤ ‖z‖ → g z = z := by
  obtain ⟨a, b, h⟩ := exists_isAxes
  have hU : {z : ℂ | 1 < normSq z} = {z | 1 < ‖z‖} := Set.ext fun z => one_lt_normSq_iff
  have hU' : IsOpen {z : ℂ | 1 < normSq z} := hU ▸ isOpen_lt continuous_const continuous_norm
  obtain ⟨e, he, hef, hes, -⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos hU'
    (fun z hz => (h.contDiffAt hz).contMDiffAt.contMDiffWithinAt) h.injOn
    (fun z hz => by rw [mfderiv_eq_fderiv]; exact h.det_pos hz)
  have hei {z : ℂ} (hz : 1 < ‖z‖) : e.symm (toEllipse a b z) = z := by
    rw [← hef]
    exact e.left_inv (he ▸ one_lt_normSq_iff.2 hz)
  refine ⟨e.symm, ?_, he.trans hU, contMDiffOn_iff_contDiffOn.1 hes, ?_, fun w hw hw' => ?_,
    fun z hz => ?_⟩
  · rw [e.symm_source, ← e.image_source_eq_target, he, hef]
    refine Subset.antisymm ?_ fun z hz => h.exists_eq hz
    rintro _ ⟨z, hz, rfl⟩
    exact h.notMem_slit hz
  · rw [e.symm_symm, hef]
    exact fun z hz => (h.contDiffAt (he ▸ hz : z ∈ {z | 1 < normSq z})).contDiffWithinAt
  · rw [← h.eq_fold, hei hw]
    rw [Complex.normSq_eq_norm_sq, show 4 * π = (2 : ℕ) * (2 * π) by push_cast; ring, exp_nat_mul]
    gcongr
  · obtain ⟨h1, h2⟩ := h.far (normSq z) (by
      rw [Complex.normSq_eq_norm_sq, show 12 * π = (2 : ℕ) * (6 * π) by push_cast; ring,
        exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hz 2)
    have h3 : toEllipse a b z = z := by simp [toEllipse, h1, h2]
    exact (congrArg e.symm h3).symm.trans (hei ((one_lt_exp_iff.2 (by positivity)).trans_le hz))

end FurtherProofs.InstantonKnot.Join

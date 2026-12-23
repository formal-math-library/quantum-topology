/-
A collapse of the unit circle onto itself that is constant away from `1`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A collapse of the circle

For `0 < δ ≤ 1` the map `GaugeAnalysis.collapse δ` of the unit circle to itself is `-1` where the real
part is at most `1 - δ`, takes the value `1` only at `1`, where its angular derivative is that of
the identity, commutes with conjugation and has degree one. It turns a circle-valued map with a
regular fibre over `1` into one that is constant outside a neighbourhood of that fibre.

## Main results

* `GaugeAnalysis.collapse_eq_one_iff`, `GaugeAnalysis.collapse_of_re_le`: its values.
* `GaugeAnalysis.contDiffAt_collapse`: it is smooth near the circle.
* `GaugeAnalysis.hasFDerivAt_im_collapse`: its derivative at `1`.
* `GaugeAnalysis.add_one_of_collapse_eq_exp`: its degree.
-/

open Set Filter
open scoped Real ContDiff ComplexConjugate

noncomputable section

namespace GaugeAnalysis

/-- The cut-off of the collapse: `0` up to `1 - δ` and `1` from `1` on. -/
def collapseCutoff (δ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (1 - δ)) / δ)

/-- The collapse before it is normalised to modulus one. -/
def collapseVec (δ : ℝ) (z : ℂ) : ℂ :=
  (2 * collapseCutoff δ z.re - 1 : ℝ) + (collapseCutoff δ z.re * z.im : ℝ) * Complex.I

/-- The collapse of the circle: `-1` where the real part is at most `1 - δ`. -/
def collapse (δ : ℝ) (z : ℂ) : ℂ :=
  ‖collapseVec δ z‖⁻¹ • collapseVec δ z

variable {δ : ℝ} {z : ℂ}

/-- The real part of the unnormalised collapse. -/
theorem collapseVec_re (δ : ℝ) (z : ℂ) :
    (collapseVec δ z).re = 2 * collapseCutoff δ z.re - 1 := by
  simp [collapseVec]

/-- The imaginary part of the unnormalised collapse. -/
theorem collapseVec_im (δ : ℝ) (z : ℂ) :
    (collapseVec δ z).im = collapseCutoff δ z.re * z.im := by
  simp [collapseVec]

/-- The cut-off vanishes up to `1 - δ`. -/
theorem collapseCutoff_of_le (hδ : 0 < δ) {x : ℝ} (hx : x ≤ 1 - δ) : collapseCutoff δ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

/-- The cut-off is `1` at `1`. -/
theorem collapseCutoff_one (hδ : 0 < δ) : collapseCutoff δ 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [sub_sub_cancel, div_self hδ.ne'])

/-- A point of the circle on the real axis is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_im_eq_zero (hz : ‖z‖ = 1) (h : z.im = 0) : z = 1 ∨ z = -1 := by
  have h1 : z.re * z.re = 1 := by
    have := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq, hz, h] at this
    linarith
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · exact Or.inl (Complex.ext (by simpa using h2) (by simpa using h))
  · exact Or.inr (Complex.ext (by simpa using h2) (by simpa using h))

/-- The unnormalised collapse fixes `1`. -/
theorem collapseVec_one (hδ : 0 < δ) : collapseVec δ 1 = 1 := by
  apply Complex.ext <;> simp [collapseVec_re, collapseVec_im, collapseCutoff_one hδ]
  norm_num

/-- The unnormalised collapse is `-1` where the real part is at most `1 - δ`. -/
theorem collapseVec_of_re_le (hδ : 0 < δ) (h : z.re ≤ 1 - δ) : collapseVec δ z = -1 := by
  apply Complex.ext <;> simp [collapseVec_re, collapseVec_im, collapseCutoff_of_le hδ h]

/-- The unnormalised collapse of a point of the circle is never zero. -/
theorem collapseVec_ne_zero (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : ‖z‖ = 1) : collapseVec δ z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [collapseVec_im, Complex.zero_im] at him
  rw [collapseVec_re, Complex.zero_re] at hre
  rcases mul_eq_zero.1 him with hB | hi
  · rw [hB] at hre
    norm_num at hre
  · rcases eq_one_or_eq_neg_one_of_im_eq_zero hz hi with rfl | rfl
    · rw [collapseVec_one hδ] at h
      exact one_ne_zero h
    · rw [collapseVec_of_re_le hδ (by simp; linarith)] at h
      exact neg_ne_zero.2 one_ne_zero h

/-- The collapse has modulus one on the circle. -/
theorem norm_collapse (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : ‖z‖ = 1) : ‖collapse δ z‖ = 1 := by
  have h : ‖collapseVec δ z‖ ≠ 0 := norm_ne_zero_iff.mpr (collapseVec_ne_zero hδ hδ1 hz)
  rw [collapse, Complex.real_smul, norm_mul, Complex.norm_real, norm_inv, norm_norm]
  exact inv_mul_cancel₀ h

/-- The collapse is `-1` where the real part is at most `1 - δ`. -/
theorem collapse_of_re_le (hδ : 0 < δ) (h : z.re ≤ 1 - δ) : collapse δ z = -1 := by
  simp [collapse, collapseVec_of_re_le hδ h]

/-- The collapse fixes `1`. -/
theorem collapse_one (hδ : 0 < δ) : collapse δ 1 = 1 := by
  simp [collapse, collapseVec_one hδ]

/-- On the circle the collapse takes the value `1` at `1` only. -/
theorem collapse_eq_one_iff (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : ‖z‖ = 1) :
    collapse δ z = 1 ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, collapse_one hδ]⟩
  have hne : ‖collapseVec δ z‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2
    (collapseVec_ne_zero hδ hδ1 hz))
  have him := congrArg Complex.im h
  rw [collapse, Complex.smul_im, smul_eq_mul, Complex.one_im, mul_eq_zero, or_iff_right hne,
    collapseVec_im] at him
  rcases mul_eq_zero.1 him with hB | hi
  · have hre := congrArg Complex.re h
    rw [collapse, Complex.smul_re, smul_eq_mul, collapseVec_re, hB, Complex.one_re] at hre
    have : (0 : ℝ) ≤ ‖collapseVec δ z‖⁻¹ := by positivity
    linarith
  · rcases eq_one_or_eq_neg_one_of_im_eq_zero hz hi with rfl | rfl
    · rfl
    · rw [collapse_of_re_le hδ (by simp; linarith)] at h
      norm_num at h

/-- The collapse commutes with conjugation. -/
theorem collapse_conj (δ : ℝ) (z : ℂ) : collapse δ (conj z) = conj (collapse δ z) := by
  have h : collapseVec δ (conj z) = conj (collapseVec δ z) := by
    apply Complex.ext <;> simp [collapseVec_re, collapseVec_im]
  apply Complex.ext <;> simp [collapse, h]

/-- The unnormalised collapse is smooth. -/
theorem contDiff_collapseVec (δ : ℝ) : ContDiff ℝ ∞ (collapseVec δ) := by
  have hB : ContDiff ℝ ∞ fun z : ℂ => collapseCutoff δ z.re :=
    Real.smoothTransition.contDiff.comp ((Complex.reCLM.contDiff.sub contDiff_const).div_const δ)
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hB).sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (hB.mul Complex.imCLM.contDiff)).mul contDiff_const)

/-- The collapse is smooth at the points of the circle. -/
theorem contDiffAt_collapse (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : ‖z‖ = 1) :
    ContDiffAt ℝ ∞ (collapse δ) z := by
  have hne := collapseVec_ne_zero hδ hδ1 hz
  exact (((contDiff_collapseVec δ).contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul
    (contDiff_collapseVec δ).contDiffAt

/-- At `1` the imaginary part of the collapse has the derivative of the imaginary part. -/
theorem hasFDerivAt_im_collapse (hδ : 0 < δ) :
    HasFDerivAt (fun z => (collapse δ z).im) Complex.imCLM 1 := by
  have hne : collapseVec δ 1 ≠ 0 := by simp [collapseVec_one hδ]
  have hB' : ContDiff ℝ 1 fun z : ℂ => collapseCutoff δ z.re :=
    Real.smoothTransition.contDiff.comp ((Complex.reCLM.contDiff.sub contDiff_const).div_const δ)
  have hB : DifferentiableAt ℝ (fun z : ℂ => collapseCutoff δ z.re) 1 :=
    (hB'.differentiable one_ne_zero).differentiableAt
  have ha : DifferentiableAt ℝ (fun z : ℂ => ‖collapseVec δ z‖⁻¹ * collapseCutoff δ z.re) 1 :=
    ((((contDiff_collapseVec δ).contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).differentiableAt
      (by simp)).mul hB
  have h := ha.hasFDerivAt.mul Complex.imCLM.hasFDerivAt
  have ha1 : ‖collapseVec δ 1‖⁻¹ * collapseCutoff δ (1 : ℂ).re = 1 := by
    simp [collapseVec_one hδ, collapseCutoff_one hδ]
  simp only [Complex.imCLM_apply, Complex.one_im, zero_smul, add_zero] at h
  rw [ha1, one_smul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [collapse, collapseVec_im, mul_assoc]

/-- On the circle the collapse is never opposite to the identity. -/
theorem collapse_mul_conj_mem_slitPlane (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : ‖z‖ = 1) :
    collapse δ z * conj z ∈ Complex.slitPlane := by
  have hv := collapseVec_ne_zero hδ hδ1 hz
  have hpos : 0 < ‖collapseVec δ z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : (collapse δ z * conj z).im = 0
  · left
    rcases eq_or_ne z.im 0 with h0 | h0
    · rcases eq_one_or_eq_neg_one_of_im_eq_zero hz h0 with rfl | rfl
      · simp [collapse_one hδ]
      · rw [collapse_of_re_le hδ (by simp; linarith)]
        simp
    · have hB : collapseCutoff δ z.re * (2 - z.re) = 1 := by
        have h1 : (collapse δ z * conj z).im =
            ‖collapseVec δ z‖⁻¹ * z.im * (1 - collapseCutoff δ z.re * (2 - z.re)) := by
          simp [collapse, collapseVec_re, collapseVec_im]
          ring
        rw [h1, mul_eq_zero, or_iff_right (mul_ne_zero hpos.ne' h0)] at hi
        linarith
      have hre : (collapse δ z * conj z).re = ‖collapseVec δ z‖⁻¹ * collapseCutoff δ z.re := by
        simp [collapse, collapseVec_re, collapseVec_im]
        linear_combination (collapseCutoff δ z.re * ‖collapseVec δ z‖⁻¹) * hsq +
          (z.re * ‖collapseVec δ z‖⁻¹) * hB
      rw [hre]
      have h2 : 0 < 2 - z.re := by nlinarith [mul_self_nonneg z.im]
      have : 0 < collapseCutoff δ z.re := by
        by_contra hle
        nlinarith [not_lt.1 hle]
      positivity
  · exact Or.inr hi

/-- **The collapse has degree one**: along the circle once round, every continuous argument of
its value grows by one turn. -/
theorem add_one_of_collapse_eq_exp (hδ : 0 < δ) (hδ1 : δ ≤ 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ s : ℝ, collapse δ (Complex.exp ((2 * π * s : ℝ) * Complex.I)) =
      Complex.exp ((2 * π * φ s : ℝ) * Complex.I)) (s : ℝ) : φ (s + 1) = φ s + 1 := by
  set e : ℝ → ℂ := fun s => Complex.exp ((2 * π * s : ℝ) * Complex.I) with he
  have hen : ∀ s, ‖e s‖ = 1 := fun s => Complex.norm_exp_ofReal_mul_I _
  have hec : Continuous e := by fun_prop
  set L : ℝ → ℝ := fun s => 2 * π * s + Complex.arg (collapse δ (e s) * conj (e s)) with hL
  have hLc : Continuous L := by
    refine (continuous_const.mul continuous_id).add (continuous_iff_continuousAt.2 fun s => ?_)
    exact (Complex.continuousAt_arg (collapse_mul_conj_mem_slitPlane hδ hδ1 (hen s))).comp
      (f := fun s => collapse δ (e s) * conj (e s))
      (((contDiffAt_collapse hδ hδ1 (hen s)).continuousAt.comp hec.continuousAt).mul
        (Complex.continuous_conj.comp hec).continuousAt)
  have hLe : ∀ s, Complex.exp ((L s : ℝ) * Complex.I) = collapse δ (e s) := by
    intro s
    have h1 : ‖collapse δ (e s) * conj (e s)‖ = 1 := by
      rw [norm_mul, norm_collapse hδ hδ1 (hen s), Complex.norm_conj, hen s, one_mul]
    have h2 := Complex.norm_mul_exp_arg_mul_I (collapse δ (e s) * conj (e s))
    rw [h1, Complex.ofReal_one, one_mul] at h2
    rw [hL]
    push_cast
    rw [add_mul, Complex.exp_add, h2, mul_left_comm,
      show Complex.exp (2 * (π : ℂ) * s * Complex.I) = e s by simp [he],
      Complex.mul_conj', hen s]
    simp
  have key : ∀ s, 2 * π * φ s = L s + (2 * π * φ 0 - L 0) := by
    have hc := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => 2 * π * φ s)
      (g₂ := fun s => L s + (2 * π * φ 0 - L 0)) (continuous_const.mul hφ)
      (hLc.add continuous_const) (funext fun s => ?_) 0 (by ring)
    · exact congrFun hc
    · apply Circle.ext
      show (Circle.exp (2 * π * φ s) : ℂ) = Circle.exp (L s + (2 * π * φ 0 - L 0))
      rw [Circle.exp_add, Circle.exp_sub, Circle.coe_mul, Circle.coe_div, Circle.coe_exp,
        Circle.coe_exp, Circle.coe_exp, Circle.coe_exp, hLe, hLe, ← h s, ← h 0,
        div_self (norm_ne_zero_iff.1 (by rw [norm_collapse hδ hδ1 (hen 0)]; exact one_ne_zero)),
        mul_one]
  have hper : e (s + 1) = e s := by
    simp only [he]
    rw [show ((2 * π * (s + 1) : ℝ) : ℂ) * Complex.I =
        (2 * π * s : ℝ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hL1 : L (s + 1) = L s + 2 * π := by
    simp only [hL, hper]
    ring
  have h1 := key (s + 1)
  rw [hL1] at h1
  have h2 := key s
  have := Real.pi_pos
  nlinarith

end GaugeAnalysis

end

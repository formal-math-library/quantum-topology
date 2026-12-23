/-
The middle disc of the neck of a handle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckBase

/-!
# The middle disc of a neck

The middle disc of the neck of a handle is a smooth disc in the handlebody with the handle,
transverse to its surface.

## Main definitions

* `neckDisc φ d`: the disc as the image of the unit disc.

## Main results

* `IsNeckChart.isNeatAt_neckDisc`: the disc is smooth and transverse to the surface.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open IsPresentedFraming (IsNeatAt)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h h' : M → ℝ} {φ : OpenPartialHomeomorph M VecThree} {s d : ℝ}

/-- The middle disc of the neck in the chart `φ` as the image of the unit disc; the sign `d` is the
sense of its boundary circle. -/
def neckDisc (φ : OpenPartialHomeomorph M VecThree) (d : ℝ) (z : ℂ) : M :=
  φ.symm !₂[d * z.im, -z.re, 0]

/-- The equation of the neck on the disc. -/
theorem neck_disc (hd : d = 1 ∨ d = -1) (z : ℂ) :
    neck !₂[d * z.im, -z.re, 0] = ‖z‖ ^ 2 - 1 := by
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [neck]
  linear_combination z.im ^ 2 * hd2

/-- The points of the disc are in the core of the neck. -/
theorem disc_subset_neckCore (hs : 0 < s) : {q | neck q ≤ 0 ∧ q 2 = 0} ⊆ neckCore s := by
  rintro q ⟨h1, h2⟩
  refine ⟨h1, (neg_nonpos.2 hs.le).trans (neckCut_pos h2).le, ?_⟩
  rw [h2, abs_zero]
  norm_num

/-- The points of the disc. -/
theorem range_disc (hd : d = 1 ∨ d = -1) :
    range (fun z : closedBall (0 : ℂ) 1 => (!₂[d * (z : ℂ).im, -(z : ℂ).re, 0] : VecThree)) =
      {q | neck q ≤ 0 ∧ q 2 = 0} := by
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine ⟨?_, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 z.2
    have h2 := norm_nonneg (z : ℂ)
    rw [neck_disc hd]
    nlinarith
  · rintro q ⟨h1, h2⟩
    have h3 : (!₂[d * (⟨-q 1, d * q 0⟩ : ℂ).im, -(⟨-q 1, d * q 0⟩ : ℂ).re, 0] : VecThree) = q := by
      ext i
      fin_cases i
      · simp [← mul_assoc, hd2]
      · simp
      · simp [h2]
    refine ⟨⟨⟨-q 1, d * q 0⟩, mem_closedBall_zero_iff.2 ?_⟩, h3⟩
    rw [← h3, neck_disc hd] at h1
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)

/-- A smooth curve in the wall of the neck, across the middle disc. -/
def wallCurve (q : VecThree) (t : ℝ) : VecThree :=
  !₂[√(1 + (Real.sin t / 2) ^ 2) * q 0, √(1 + (Real.sin t / 2) ^ 2) * q 1, Real.sin t / 2]

theorem contDiff_wallCurve (q : VecThree) : ContDiff ℝ ∞ (wallCurve q) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.sin t / 2 := Real.contDiff_sin.div_const 2
  have h2 : ContDiff ℝ ∞ fun t : ℝ => √(1 + (Real.sin t / 2) ^ 2) :=
    (contDiff_const.add (h1.pow 2)).sqrt fun t => by positivity
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact h2.mul contDiff_const
  · exact h2.mul contDiff_const
  · exact h1

theorem neck_wallCurve {q : VecThree} (hq : neck q = 0) (hq2 : q 2 = 0) (t : ℝ) :
    neck (wallCurve q t) = 0 ∧ wallCurve q t ∈ neckBox := by
  have h1 : √(1 + (Real.sin t / 2) ^ 2) ^ 2 = 1 + (Real.sin t / 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h2 : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    rw [neck, hq2] at hq
    linarith
  have h3 : neck (wallCurve q t) = 0 := by
    simp only [neck, wallCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * h1 + (1 + (Real.sin t / 2) ^ 2) * h2
  have h4 : |wallCurve q t 2| ≤ 1 / 2 := by
    have h5 : wallCurve q t 2 = Real.sin t / 2 := rfl
    rw [h5, abs_div, abs_two]
    have := Real.abs_sin_le_one t
    linarith
  refine ⟨h3, ?_, h4.trans (by norm_num)⟩
  have h5 : wallCurve q t 2 ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [neck] at h3
  linarith

/-- **The disc is smooth and transverse to the surface.** -/
theorem IsNeckChart.isNeatAt_neckDisc (hφ : IsNeckChart h h' φ) {q : VecThree} (hq : neck q ≤ 0)
    (hq2 : q 2 = 0) : IsNeatAt (𝓡 3) {p | 0 ≤ -1 * h' p} {p | -1 * h' p ≤ 0}
      (φ.symm '' {q | neck q ≤ 0 ∧ q 2 = 0}) (φ.symm q) := by
  have hqc : q ∈ neckCore 1 := disc_subset_neckCore one_pos ⟨hq, hq2⟩
  have hqb := neckCore_subset 1 hqc
  have hdb : {q : VecThree | neck q ≤ 0 ∧ q 2 = 0} ⊆ φ.target :=
    ((disc_subset_neckCore one_pos).trans (neckCore_subset 1)).trans hφ.subset_target
  have hside : ∀ q ∈ neckBox, (0 ≤ -1 * h' (φ.symm q) ↔ neck q ≤ 0) ∧
      (-1 * h' (φ.symm q) ≤ 0 ↔ 0 ≤ neck q) := fun q hq => by
    rw [neg_one_mul, Left.nonneg_neg_iff, Left.neg_nonpos_iff, ← sign_nonpos_iff, ← sign_nonneg_iff,
      hφ.sign_neck q hq, sign_nonpos_iff, sign_nonneg_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨fun p => φ p 2, contMDiffAt_height hφ hqb, fun h0 => ?_, ?_, fun hS => ?_⟩
  · have h1 := mfderiv_height hφ hqb (EuclideanSpace.single 2 1)
    rw [h0] at h1
    have h2 : (0 : ℝ) = (EuclideanSpace.single 2 1 : VecThree) 2 := h1
    simp at h2
  · filter_upwards [hφ.image_neckBox_mem_nhds (mem_image_of_mem φ.symm hqc)] with p hp hB
    obtain ⟨q', hq', rfl⟩ := hp
    rw [φ.right_inv (hφ.subset_target hq')]
    constructor
    · rintro ⟨q'', hq'', he⟩
      rw [← φ.symm.injOn (hdb hq'') (hφ.subset_target hq') he]
      exact hq''.2
    · exact fun h1 => ⟨q', ⟨((hside q' hq').1.1 hB), h1⟩, rfl⟩
  · have hq0 : neck q = 0 := le_antisymm hq ((hside q hqb).2.1 hS)
    have hw := neck_wallCurve hq0 hq2
    have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => φ.symm (wallCurve q t) := fun t =>
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
        (φ.open_target.mem_nhds (hφ.subset_target (hw t).2))).comp t
          (contDiff_wallCurve q).contMDiff.contMDiffAt
    refine ⟨_, hsm, fun t => ⟨(hside _ (hw t).2).1.2 (hw t).1.le, (hside _ (hw t).2).2.2
      (hw t).1.ge⟩, congrArg φ.symm ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [wallCurve, hq2]
    · have h1 : (fun p => φ p 2) ∘ (fun t => φ.symm (wallCurve q t)) = fun t => Real.sin t / 2 := by
        funext t
        rw [Function.comp_apply, φ.right_inv (hφ.subset_target (hw t).2)]
        rfl
      have h2 : HasDerivAt (fun t => Real.sin t / 2) (Real.cos 0 / 2) 0 :=
        (Real.hasDerivAt_sin 0).div_const 2
      rw [h1, h2.deriv, Real.cos_zero]
      norm_num

end FurtherProofs.KuperbergFramed

end

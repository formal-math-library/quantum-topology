/-
The half-plane as the positive definite symmetric matrices up to scale.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The half-plane and positive definite forms

A point of the upper half-plane gives a positive definite symmetric matrix of determinant one, on
which `SL(2, ℝ)` acts by `S ↦ a S aᵀ`.  Every positive combination of such matrices is a multiple
of one, which gives an average of points that commutes with the Moebius transformations.

## Main definitions

* `FurtherTheory.Faithful.formMatrix`: the matrix of a point.
* `FurtherTheory.Faithful.formPoint`: the point of a positive definite matrix.

## Main results

* `FurtherTheory.Faithful.formMatrix_moebius`: the action on matrices.
* `FurtherTheory.Faithful.exists_sum_formMatrix_eq`: positive combinations.
-/

open Complex Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The positive definite matrix of determinant one of a point of the half-plane. -/
def formMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![normSq z / z.im, z.re / z.im; z.re / z.im, 1 / z.im]

/-- The point of the half-plane of a positive definite symmetric matrix. -/
def formPoint (S : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((S 0 1 / S 1 1 : ℝ) : ℂ) + ((√(S 0 0 * S 1 1 - S 0 1 ^ 2) / S 1 1 : ℝ) : ℂ) * I

/-- The point of a multiple of the matrix of a point is that point. -/
theorem formPoint_smul_formMatrix {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    formPoint (c • formMatrix z) = z := by
  have hy : 0 < z.im := hz
  have hd : c * (normSq z / z.im) * (c * (1 / z.im)) - (c * (z.re / z.im)) ^ 2 = c ^ 2 := by
    rw [normSq_apply]
    field_simp
    ring
  refine Complex.ext ?_ ?_
  · simp only [formPoint, formMatrix, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, add_re,
      ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, add_zero]
    field_simp
  · simp only [formPoint, formMatrix, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hd,
      Real.sqrt_sq hc.le, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      zero_add, add_zero]
    field_simp

/-- The coordinates of the image under a Moebius transformation. -/
theorem moebius_re_im (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∃ N : ℝ, 0 < N ∧ N = (a.1 1 0 * z.re + a.1 1 1) ^ 2 + (a.1 1 0 * z.im) ^ 2 ∧
      (moebius a z).re = ((a.1 0 0 * z.re + a.1 0 1) * (a.1 1 0 * z.re + a.1 1 1) +
        a.1 0 0 * a.1 1 0 * z.im ^ 2) / N ∧
      (moebius a z).im = z.im / N ∧
      normSq (moebius a z) = ((a.1 0 0 * z.re + a.1 0 1) ^ 2 + (a.1 0 0 * z.im) ^ 2) / N := by
  have hdet : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 = 1 := by
    have := a.2
    rwa [Matrix.det_fin_two] at this
  have hN : ∀ p q : ℝ, normSq ((p : ℂ) * z + (q : ℂ)) = (p * z.re + q) ^ 2 + (p * z.im) ^ 2 := by
    intro p q
    rw [normSq_apply]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im, add_zero]
    ring
  refine ⟨normSq ((a.1 1 0 : ℂ) * z + (a.1 1 1 : ℂ)), normSq_pos.2 (denom_moebius_ne_zero a hz),
    hN _ _, ?_, ?_, ?_⟩
  · rw [moebius, div_re, ← add_div]
    congr 1
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im, add_zero]
    ring
  · rw [moebius, div_im, ← sub_div]
    congr 1
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im, add_zero]
    linear_combination z.im * hdet
  · rw [moebius, normSq_div, hN]

/-- The transformation of a matrix acts on the matrix of a point. -/
theorem formMatrix_moebius (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    formMatrix (moebius a z) = a.1 * formMatrix z * a.1.transpose := by
  have hy : 0 < z.im := hz
  obtain ⟨N, hN, hNe, hre, him, hsq⟩ := moebius_re_im a hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [formMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, hre, him, hsq, normSq_apply z] <;>
    field_simp <;> first | ring1 | (rw [hNe]; ring)

/-- A positive combination of the matrices of points is a positive multiple of the matrix of the
point that it represents. -/
theorem exists_sum_formMatrix_eq {κ : Type*} (s : Finset κ) (c : κ → ℝ) (z : κ → ℂ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, z i ∈ upperHalfPlaneSet) (hpos : 0 < ∑ i ∈ s, c i) :
    ∃ r : ℝ, 0 < r ∧ formPoint (∑ i ∈ s, c i • formMatrix (z i)) ∈ upperHalfPlaneSet ∧
      ∑ i ∈ s, c i • formMatrix (z i) =
        r • formMatrix (formPoint (∑ i ∈ s, c i • formMatrix (z i))) := by
  set S := ∑ i ∈ s, c i • formMatrix (z i) with hS
  have e : ∀ k l, S k l = ∑ i ∈ s, c i * formMatrix (z i) k l := fun k l => by
    rw [hS, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  have h10 : S 1 0 = S 0 1 := by rw [e, e]; rfl
  obtain ⟨j, hj, hcj⟩ : ∃ j ∈ s, 0 < c j := by
    by_contra hn
    push Not at hn
    exact hpos.not_ge (Finset.sum_nonpos hn)
  have h11 : 0 < S 1 1 := by
    rw [e]
    exact Finset.sum_pos' (fun i hi => mul_nonneg (hc i hi) (one_div_pos.2 (hz i hi)).le)
      ⟨j, hj, mul_pos hcj (one_div_pos.2 (hz j hj))⟩
  have hq : ∀ t : ℝ, 0 < S 0 0 - 2 * t * S 0 1 + t ^ 2 * S 1 1 := fun t => by
    have hterm : ∀ i ∈ s, c i * formMatrix (z i) 0 0 - 2 * t * (c i * formMatrix (z i) 0 1) +
        t ^ 2 * (c i * formMatrix (z i) 1 1) = c i * ((((z i).re - t) ^ 2 + (z i).im ^ 2) /
          (z i).im) := fun i hi => by
      have hy : 0 < (z i).im := hz i hi
      simp only [formMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, normSq_apply]
      field_simp
      ring
    have hp : ∀ i ∈ s, 0 < (((z i).re - t) ^ 2 + (z i).im ^ 2) / (z i).im := fun i hi => by
      have hy : 0 < (z i).im := hz i hi
      positivity
    rw [e, e, e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl hterm]
    exact Finset.sum_pos' (fun i hi => mul_nonneg (hc i hi) (hp i hi).le)
      ⟨j, hj, mul_pos hcj (hp j hj)⟩
  have hdet : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    have h := mul_pos (hq (S 0 1 / S 1 1)) h11
    have e' : (S 0 0 - 2 * (S 0 1 / S 1 1) * S 0 1 + (S 0 1 / S 1 1) ^ 2 * S 1 1) * S 1 1 =
        S 0 0 * S 1 1 - S 0 1 ^ 2 := by
      field_simp
      ring
    rwa [e'] at h
  set D := √(S 0 0 * S 1 1 - S 0 1 ^ 2) with hD
  have hD0 : 0 < D := Real.sqrt_pos.2 hdet
  have hD2 : D ^ 2 = S 0 0 * S 1 1 - S 0 1 ^ 2 := Real.sq_sqrt hdet.le
  have hre : (formPoint S).re = S 0 1 / S 1 1 := by simp [formPoint]
  have him : (formPoint S).im = D / S 1 1 := by simp [formPoint, hD]
  refine ⟨D, hD0, ?_, ?_⟩
  · change 0 < (formPoint S).im
    rw [him]
    exact div_pos hD0 h11
  · have h0 := h11.ne'
    have h1 := hD0.ne'
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp only [formMatrix, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, hre, him, normSq_apply, smul_eq_mul, h10] <;>
      field_simp
    linear_combination -hD2

section Smooth

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The matrix of a point depends smoothly on the point. -/
theorem contMDiffAt_formMatrix {m : N → ℂ} {q : N} (hm : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ m q)
    (hq : m q ∈ upperHalfPlaneSet) (k l : Fin 2) :
    ContMDiffAt J 𝓘(ℝ) ∞ (fun x => formMatrix (m x) k l) q := by
  have hy : (m q).im ≠ 0 := (show 0 < (m q).im from hq).ne'
  have hre : ContDiffAt ℝ ∞ re (m q) := reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ im (m q) := imCLM.contDiff.contDiffAt
  have h00 : ContDiffAt ℝ ∞ (fun z : ℂ => normSq z / z.im) (m q) := by
    simp only [normSq_apply]
    exact ((hre.mul hre).add (him.mul him)).div him hy
  fin_cases k <;> fin_cases l
  · exact h00.contMDiffAt.comp q hm
  · exact (hre.div him hy).contMDiffAt.comp q hm
  · exact (hre.div him hy).contMDiffAt.comp q hm
  · exact (contDiffAt_const.div him hy).contMDiffAt.comp q hm

/-- The point of a positive definite matrix depends smoothly on the matrix. -/
theorem contMDiffAt_formPoint {S : N → Matrix (Fin 2) (Fin 2) ℝ} {q : N}
    (hS : ∀ k l, ContMDiffAt J 𝓘(ℝ) ∞ (fun x => S x k l) q) {r : ℝ} (hr : 0 < r) {p : ℂ}
    (hp : p ∈ upperHalfPlaneSet) (h : S q = r • formMatrix p) :
    ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun x => formPoint (S x)) q := by
  have hy : 0 < p.im := hp
  have h11 : S q 1 1 ≠ 0 := by
    rw [h]
    exact (mul_pos hr (one_div_pos.2 hy)).ne'
  have hdet : S q 0 0 * S q 1 1 - S q 0 1 ^ 2 ≠ 0 := by
    have e : S q 0 0 * S q 1 1 - S q 0 1 ^ 2 = r ^ 2 := by
      rw [h]
      simp only [formMatrix, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        normSq_apply]
      field_simp
      ring
    rw [e]
    positivity
  let G : ℝ × ℝ × ℝ → ℂ := fun x =>
    ((x.2.1 / x.2.2 : ℝ) : ℂ) + ((√(x.1 * x.2.2 - x.2.1 ^ 2) / x.2.2 : ℝ) : ℂ) * I
  have hG : ContDiffAt ℝ ∞ G (S q 0 0, S q 0 1, S q 1 1) := by
    refine (ofRealCLM.contDiff.contDiffAt.comp _ ?_).add
      ((ofRealCLM.contDiff.contDiffAt.comp _ ?_).mul contDiffAt_const)
    · exact contDiffAt_snd.fst.div contDiffAt_snd.snd h11
    · exact (((contDiffAt_fst.mul contDiffAt_snd.snd).sub (contDiffAt_snd.fst.pow 2)).sqrt
        hdet).div contDiffAt_snd.snd h11
  exact hG.contMDiffAt.comp q ((hS 0 0).prodMk_space ((hS 0 1).prodMk_space (hS 1 1)))

end Smooth

end FurtherTheory.Faithful

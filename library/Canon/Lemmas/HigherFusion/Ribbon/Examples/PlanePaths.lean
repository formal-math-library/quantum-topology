import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlatPictures
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Paths of linear maps of the plane

A linear map of the plane is the sum of a conformal and an anticonformal one.  Shrinking the
second and turning back the first joins a map of positive determinant smoothly to the identity
through maps of positive determinant.  A map is small when the preimage of the closed square
lies in the open gap of the square.

## Main definitions and results

* `HigherFusion.complexMatrix`: multiplication by a complex number.
* `HigherFusion.IsSmall`: small maps.
* `HigherFusion.exists_planePath`: the paths.
* `HigherFusion.exists_forall_isSmall`: large multiples are small.
-/

open Set Filter Topology
open scoped Matrix ContDiff

noncomputable section

namespace HigherFusion

/-- The product of block matrices. -/
theorem blockMatrix_mul (L L' : Matrix (Fin 2) (Fin 2) ℝ) (c c' : ℝ) :
    blockMatrix L c * blockMatrix L' c' = blockMatrix (L * L') (c * c') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The block matrix of units is the unit. -/
theorem blockMatrix_one : blockMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMatrix]

/-- Block matrices depend continuously on their blocks. -/
@[fun_prop]
theorem continuous_blockMatrix {X : Type*} [TopologicalSpace X]
    {L : X → Matrix (Fin 2) (Fin 2) ℝ} {c : X → ℝ} (hL : Continuous L) (hc : Continuous c) :
    Continuous fun x => blockMatrix (L x) (c x) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blockMatrix] <;> fun_prop

/-- Multiplication by a complex number as a matrix. -/
def complexMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.re, -z.im; z.im, z.re]

/-- The matrices of complex numbers multiply as these. -/
theorem complexMatrix_mul (z w : ℂ) :
    complexMatrix z * complexMatrix w = complexMatrix (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The matrix of one is the unit. -/
theorem complexMatrix_one : complexMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMatrix]

/-- The determinant is the square of the modulus. -/
theorem det_complexMatrix (z : ℂ) : (complexMatrix z).det = Complex.normSq z := by
  simp [complexMatrix, Matrix.det_fin_two, Complex.normSq_apply]

/-- The matrix depends continuously on the number. -/
@[fun_prop]
theorem continuous_complexMatrix {X : Type*} [TopologicalSpace X] {z : X → ℂ}
    (hz : Continuous z) : Continuous fun x => complexMatrix (z x) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [complexMatrix] <;> fun_prop

/-- The conformal part of a map of the plane. -/
def conformalPart (L : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ⟨(L 0 0 + L 1 1) / 2, (L 1 0 - L 0 1) / 2⟩

/-- The anticonformal part of a map of the plane. -/
def anticonformalPart (L : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  L - complexMatrix (conformalPart L)

/-- Shrinking the anticonformal part raises the determinant. -/
theorem det_le_det_conformal_add (L : Matrix (Fin 2) (Fin 2) ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    L.det ≤ (complexMatrix (conformalPart L) + u • anticonformalPart L).det := by
  simp only [Matrix.det_fin_two, anticonformalPart, complexMatrix, conformalPart,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (add_nonneg zero_le_one hu.1))
    (add_nonneg (sq_nonneg (L 0 0 - L 1 1)) (sq_nonneg (L 0 1 + L 1 0)))]

/-- The conformal part of a map of positive determinant is not zero. -/
theorem conformalPart_ne_zero {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : 0 < L.det) :
    conformalPart L ≠ 0 := fun h => by
  have := det_le_det_conformal_add L (left_mem_Icc.2 zero_le_one)
  rw [zero_smul, add_zero, det_complexMatrix, h, map_zero] at this
  linarith

/-- A map of positive determinant is joined smoothly to the identity. -/
theorem exists_planePath {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : 0 < L.det) :
    ∃ P : ℝ → Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, ContDiff ℝ ∞ fun t => P t i j) ∧
      P 0 = L ∧ P 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < (P t).det := by
  set z := conformalPart L with hz
  have hz0 : z ≠ 0 := conformalPart_ne_zero hL
  refine ⟨fun t => complexMatrix (Complex.exp (-((t : ℂ) * Complex.log z))) *
    (complexMatrix z + (1 - t) • anticonformalPart L), fun i j => ?_, ?_, ?_, fun t ht => ?_⟩
  · have he : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.log z)) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp
    have hre : ContDiff ℝ ∞ fun t : ℝ => (Complex.exp (-((t : ℂ) * Complex.log z))).re :=
      Complex.reCLM.contDiff.comp he
    have him : ContDiff ℝ ∞ fun t : ℝ => (Complex.exp (-((t : ℂ) * Complex.log z))).im :=
      Complex.imCLM.contDiff.comp he
    have hlin : ∀ a b : ℝ, ContDiff ℝ ∞ fun t : ℝ => a + (1 - t) * b := fun a b =>
      contDiff_const.add ((contDiff_const.sub contDiff_id).mul contDiff_const)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, complexMatrix, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
    · exact (hre.mul (hlin _ _)).add (him.mul (hlin _ _)).neg
    · exact (hre.mul (hlin _ _)).add (him.mul (hlin _ _)).neg
    · exact (him.mul (hlin _ _)).add (hre.mul (hlin _ _))
    · exact (him.mul (hlin _ _)).add (hre.mul (hlin _ _))
  · simp [complexMatrix_one, anticonformalPart, hz]
  · simp [complexMatrix_mul, Complex.exp_neg, Complex.exp_log hz0, inv_mul_cancel₀ hz0,
      complexMatrix_one]
  · rw [Matrix.det_mul, det_complexMatrix]
    exact mul_pos (Complex.normSq_pos.2 (Complex.exp_ne_zero _))
      (hL.trans_le (det_le_det_conformal_add L ⟨by linarith [ht.2], by linarith [ht.1]⟩))

/-- The preimage of the closed square lies in the open gap. -/
def IsSmall (L : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x, (∀ i, |(L *ᵥ x) i| ≤ 1) → x ∈ squareGap

/-- A small map is injective. -/
theorem IsSmall.det_ne_zero {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : IsSmall L) : L.det ≠ 0 :=
  fun h => by
    obtain ⟨v, hv, hLv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have := hL ((v i)⁻¹ • v) (fun j => by rw [Matrix.mulVec_smul, hLv]; simp) i
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi] at this
    exact lt_irrefl _ this.2

/-- A multiple by a number at least one of a small map is small. -/
theorem IsSmall.smul {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : IsSmall L) {c : ℝ} (hc : 1 ≤ c) :
    IsSmall (c • L) := fun x hx => hL x fun i => by
  have h := hx i
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (zero_le_one.trans hc)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) hc).trans h

/-- The standard small maps: twice a diagonal sign. -/
theorem isSmall_diagonal {ε : ℝ} (hε : |ε| = 1) : IsSmall !![2, 0; 0, 2 * ε] := fun x hx => by
  have h0 := hx 0
  have h1 := hx 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, abs_mul, hε] at h0 h1
  intro i
  fin_cases i
  · exact abs_lt.1 (show |x 0| < 1 by linarith)
  · exact abs_lt.1 (show |x 1| < 1 by linarith)

/-- All large multiples along a path of invertible maps are small. -/
theorem exists_forall_isSmall {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ∀ i j, Continuous fun t => P t i j) (hd : ∀ t ∈ Icc (0 : ℝ) 1, (P t).det ≠ 0) :
    ∃ M : ℝ, ∀ c ≥ M, ∀ t ∈ Icc (0 : ℝ) 1, IsSmall (c • P t) := by
  have hc : Continuous fun p : ℝ × (Fin 2 → ℝ) => ‖P p.1 *ᵥ p.2‖ :=
    ((continuous_matrix hP).comp continuous_fst).matrix_mulVec continuous_snd |>.norm
  obtain ⟨m, hm, hmle⟩ := (isCompact_Icc.prod
      (isCompact_sphere (0 : Fin 2 → ℝ) 1)).exists_forall_le'
    hc.continuousOn (a := 0) fun p hp => norm_pos_iff.2 fun h => by
      refine hd p.1 hp.1 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨p.2, ?_, h⟩)
      intro h0
      simpa [h0] using hp.2
  refine ⟨2 / m, fun c hc t ht x hx i => ?_⟩
  have hcm : 2 ≤ c * m := (div_le_iff₀ hm).1 hc
  have hlt : ‖x‖ < 1 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 := hmle (t, ‖x‖⁻¹ • x) ⟨ht, by simp [norm_smul, hn.ne']⟩
    rw [Matrix.mulVec_smul, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ hn] at h1
    have h2 : ‖(c • P t) *ᵥ x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hx
    rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs] at h2
    have hc0 : 0 < c := by
      by_contra h
      nlinarith [not_lt.1 h]
    rw [abs_of_pos hc0] at h2
    nlinarith
  exact abs_lt.1 (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x i)).trans_lt hlt)

end HigherFusion

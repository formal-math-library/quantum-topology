/-
Intertwiners of pairs of matrices of order two and of representations in SU(2).
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Intertwiners in rank two

Two pairs of matrices of order two without trace whose squares and anticommutators agree have an
intertwiner: a matrix that is not zero and carries one pair into the other.  If two representations
in `SU(2)` have an intertwiner, they are conjugate.

## Main results

* `FurtherTheory.Faithful.Szego.exists_intertwiner`;
* `FurtherTheory.Faithful.Szego.exists_conj_of_intertwiner`.
-/

open Matrix
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {x y x' y' : Matrix (Fin 2) (Fin 2) ℂ} {v w : Fin 2 → ℂ}

/-- A vector that a matrix without trace does not carry to a multiple of itself. -/
theorem exists_cyclic (hx : x ≠ 0) (ht : x 1 1 = -x 0 0) :
    ∃ v : Fin 2 → ℂ, v 0 * (x *ᵥ v) 1 - v 1 * (x *ᵥ v) 0 ≠ 0 := by
  by_contra! h
  have h0 := h ![1, 0]
  have h1 := h ![0, 1]
  have h2 := h ![1, 1]
  simp [Matrix.mulVec, dotProduct] at h0 h1 h2
  refine hx ?_
  rw [h0, h1, ht] at h2
  have h3 : x 0 0 = 0 := by linear_combination -h2 / 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h3, ht]

/-- Two matrices that agree on two independent vectors are equal. -/
theorem eq_of_mulVec (hvw : v 0 * w 1 - v 1 * w 0 ≠ 0) (hv : x *ᵥ v = y *ᵥ v)
    (hw : x *ᵥ w = y *ᵥ w) : x = y := by
  ext i j
  have h1 := congrFun hv i
  have h2 := congrFun hw i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
  refine mul_left_cancel₀ hvw ?_
  fin_cases j
  · simp only [Fin.zero_eta]
    linear_combination w 1 * h1 - v 1 * h2
  · simp only [Fin.mk_one]
    linear_combination v 0 * h2 - w 0 * h1

/-- A matrix with given values at two independent vectors. -/
theorem exists_mulVec (hvw : v 0 * w 1 - v 1 * w 0 ≠ 0) (v' w' : Fin 2 → ℂ) :
    ∃ a : Matrix (Fin 2) (Fin 2) ℂ, a *ᵥ v = v' ∧ a *ᵥ w = w' := by
  refine ⟨Matrix.of fun i => ![(v' i * w 1 - w' i * v 1) / (v 0 * w 1 - v 1 * w 0),
    (w' i * v 0 - v' i * w 0) / (v 0 * w 1 - v 1 * w 0)], ?_, ?_⟩ <;>
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hvw]
    ring

/-- The square of a matrix without trace is a scalar. -/
theorem mul_self_eq (ht : x 1 1 = -x 0 0) :
    x * x = (x 0 0 * x 0 0 + x 0 1 * x 1 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ht] <;> ring

/-- The anticommutator of two matrices without trace is a scalar. -/
theorem mul_add_mul_eq (hx : x 1 1 = -x 0 0) (hy : y 1 1 = -y 0 0) :
    x * y + y * x = (2 * x 0 0 * y 0 0 + x 0 1 * y 1 0 + y 0 1 * x 1 0) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hx, hy] <;> ring

private theorem exists_intertwiner_of_ne (h0 : x ≠ 0) (hx : x 1 1 = -x 0 0) (hy : y 1 1 = -y 0 0)
    (hx' : x' 1 1 = -x' 0 0) (hy' : y' 1 1 = -y' 0 0) (hxx : x * x = x' * x')
    (hyy : y * y = y' * y')
    (hxy : x * y + y * x = x' * y' + y' * x') : ∃ a ≠ 0, a * x = x' * a ∧ a * y = y' * a := by
  obtain ⟨v, hv⟩ := exists_cyclic h0 hx
  set d := v 0 * (x *ᵥ v) 1 - v 1 * (x *ᵥ v) 0 with hd
  obtain ⟨s, t, hst⟩ : ∃ s t : ℂ, y *ᵥ v = s • v + t • x *ᵥ v := by
    refine ⟨((y *ᵥ v) 0 * (x *ᵥ v) 1 - (y *ᵥ v) 1 * (x *ᵥ v) 0) / d,
      (v 0 * (y *ᵥ v) 1 - v 1 * (y *ᵥ v) 0) / d, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine mul_left_cancel₀ hv ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> field_simp <;> rw [hd] <;> ring
  have hdet : (y - t • x - s • 1).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, fun h => hv ?_, ?_⟩
    · rw [hd, h]
      simp
    · rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hst, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      abel
  have hdet' : (y' - t • x' - s • 1).det = 0 := by
    rw [mul_self_eq hx, mul_self_eq hx'] at hxx
    rw [mul_self_eq hy, mul_self_eq hy'] at hyy
    rw [mul_add_mul_eq hx hy, mul_add_mul_eq hx' hy'] at hxy
    have e1 := congrFun (congrFun hxx 0) 0
    have e2 := congrFun (congrFun hyy 0) 0
    have e3 := congrFun (congrFun hxy 0) 0
    simp at e1 e2 e3
    rw [Matrix.det_fin_two] at hdet ⊢
    simp [hx, hy, hx', hy'] at hdet ⊢
    linear_combination hdet + e2 + t ^ 2 * e1 - t * e3
  obtain ⟨v', hv', hk⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet'
  have hst' : y' *ᵥ v' = s • v' + t • x' *ᵥ v' := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_sub, sub_eq_zero] at hk
    rw [hk, add_comm]
  obtain ⟨a, ha, ha'⟩ := exists_mulVec hv v' (x' *ᵥ v')
  have hax : a * x = x' * a := by
    refine eq_of_mulVec hv ?_ ?_
    · rw [← Matrix.mulVec_mulVec, ha', ← Matrix.mulVec_mulVec, ha]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha', Matrix.mulVec_mulVec v',
        Matrix.mulVec_mulVec v, ← hxx, mul_self_eq hx, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, ha]
  have hay : (a * y) *ᵥ v = (y' * a) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hst, ha, hst', Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ha, ha']
  refine ⟨a, fun h => hv' (by rw [← ha, h, Matrix.zero_mulVec]), hax, eq_of_mulVec hv hay ?_⟩
  have e1 : a * y * x = a * (x * y + y * x) - x' * (a * y) := by
    rw [mul_add, ← mul_assoc a x y, hax]
    noncomm_ring
  have e2 : y' * a * x = (x' * y' + y' * x') * a - x' * (y' * a) := by
    rw [mul_assoc y' a x, hax]
    noncomm_ring
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e1, e2, ← hxy, mul_add_mul_eq hx hy,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec v x', ← Matrix.mulVec_mulVec v x', hay]

/-- An intertwiner in the other direction gives one by taking cofactors. -/
private theorem exists_of_symm (hx : x 1 1 = -x 0 0) (hy : y 1 1 = -y 0 0) (hx' : x' 1 1 = -x' 0 0)
    (hy' : y' 1 1 = -y' 0 0) (h : ∃ a ≠ 0, a * x' = x * a ∧ a * y' = y * a) :
    ∃ a ≠ 0, a * x = x' * a ∧ a * y = y' * a := by
  have hadj : ∀ {z : Matrix (Fin 2) (Fin 2) ℂ}, z 1 1 = -z 0 0 → z.adjugate = -z := fun {z} hz => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hz]
  obtain ⟨b, hb, h1, h2⟩ := h
  refine ⟨b.adjugate, fun h0 => hb ?_, ?_, ?_⟩
  · have e := fun i j => congrFun (congrFun h0 i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp [Matrix.adjugate_fin_two] at e00 e01 e10 e11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
  · simpa [Matrix.adjugate_mul_distrib, hadj hx, hadj hx'] using (congrArg Matrix.adjugate h1).symm
  · simpa [Matrix.adjugate_mul_distrib, hadj hy, hadj hy'] using (congrArg Matrix.adjugate h2).symm

/-- **Two pairs of matrices without trace whose squares and anticommutators agree have an
intertwiner.** -/
theorem exists_intertwiner (hx : x 1 1 = -x 0 0) (hy : y 1 1 = -y 0 0) (hx' : x' 1 1 = -x' 0 0)
    (hy' : y' 1 1 = -y' 0 0) (hxx : x * x = x' * x') (hyy : y * y = y' * y')
    (hxy : x * y + y * x = x' * y' + y' * x') : ∃ a ≠ 0, a * x = x' * a ∧ a * y = y' * a := by
  by_cases h1 : x = 0
  swap
  · exact exists_intertwiner_of_ne h1 hx hy hx' hy' hxx hyy hxy
  by_cases h2 : y = 0
  swap
  · obtain ⟨a, ha, h3, h4⟩ := exists_intertwiner_of_ne h2 hy hx hy' hx' hyy hxx
      (by rw [add_comm, hxy, add_comm])
    exact ⟨a, ha, h4, h3⟩
  by_cases h3 : x' = 0
  swap
  · exact exists_of_symm hx hy hx' hy'
      (exists_intertwiner_of_ne h3 hx' hy' hx hy hxx.symm hyy.symm hxy.symm)
  by_cases h4 : y' = 0
  swap
  · obtain ⟨a, ha, h5, h6⟩ := exists_intertwiner_of_ne h4 hy' hx' hy hx hyy.symm hxx.symm
      (by rw [add_comm, ← hxy, add_comm])
    exact exists_of_symm hx hy hx' hy' ⟨a, ha, h6, h5⟩
  exact ⟨1, one_ne_zero, by simp [h1, h3], by simp [h2, h4]⟩

/-- A special unitary matrix is the adjoint of its cofactor matrix. -/
theorem star_adjugate (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) : star u.1.adjugate = u.1 := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.1 u.2
  have h : u.1.adjugate = star u.1 := by
    rw [← mul_one u.1.adjugate, ← Matrix.mem_unitaryGroup_iff.1 hu, ← mul_assoc,
      Matrix.adjugate_mul, hd, one_smul, one_mul]
  rw [h, star_star]

/-- **Two representations in `SU(2)` with an intertwiner are conjugate.** -/
theorem exists_conj_of_intertwiner {Γ : Type*} [Group Γ]
    {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : a ≠ 0)
    (h : ∀ γ, (ρ' γ).1 * a = a * (ρ γ).1) : ∃ u, ∀ γ, ρ' γ = u * ρ γ * u⁻¹ := by
  have hs : ∀ γ, (ρ' γ).1 * star a.adjugate = star a.adjugate * (ρ γ).1 := fun γ => by
    have := congrArg (fun x => star (Matrix.adjugate x)) (h γ)
    simpa only [Matrix.adjugate_mul_distrib, star_mul, star_adjugate] using this
  obtain ⟨c, hc, hcs, hci⟩ : ∃ c : Matrix (Fin 2) (Fin 2) ℂ, c ≠ 0 ∧ star c.adjugate = c ∧
      ∀ γ, (ρ' γ).1 * c = c * (ρ γ).1 := by
    by_cases h0 : a + star a.adjugate = 0
    · refine ⟨Complex.I • a, smul_ne_zero Complex.I_ne_zero ha, ?_, fun γ => ?_⟩
      · have := eq_neg_of_add_eq_zero_right h0
        have h2 := fun i j => congrFun (congrFun this i) j
        ext i j
        have h3 := h2 i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.adjugate_fin_two, Matrix.star_apply] at h3 ⊢ <;> simp [h3]
      · rw [mul_smul_comm, smul_mul_assoc, h γ]
    · refine ⟨a + star a.adjugate, h0, ?_, fun γ => ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.star_apply] <;> ring
      · rw [mul_add, add_mul, h γ, hs γ]
  have e11 : c 1 1 = conj (c 0 0) := by
    have := congrFun (congrFun hcs 1) 1
    simpa [Matrix.adjugate_fin_two, Matrix.star_apply] using this.symm
  have e10 : c 1 0 = -conj (c 0 1) := by
    have := congrFun (congrFun hcs 1) 0
    simpa [Matrix.adjugate_fin_two, Matrix.star_apply] using this.symm
  set r : ℝ := Complex.normSq (c 0 0) + Complex.normSq (c 0 1) with hr
  have hdet : c.det = r := by
    rw [Matrix.det_fin_two, e11, e10, hr, Complex.ofReal_add, ← Complex.mul_conj,
      ← Complex.mul_conj]
    ring
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      fun h0 => hc ?_
    have h1 := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).1
      h0.symm
    have h2 := Complex.normSq_eq_zero.1 h1.1
    have h3 := Complex.normSq_eq_zero.1 h1.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2, h3, e11, e10]
  have hsq : ((√r : ℝ) : ℂ)⁻¹ * (((√r : ℝ) : ℂ)⁻¹ * r) = 1 := by
    have h1 : ((√r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr0).ne'
    nth_rw 3 [← Real.mul_self_sqrt hr0.le]
    rw [Complex.ofReal_mul]
    field_simp
  have hstar : star c = c.adjugate := by rw [← hcs, star_star, hcs]
  have hu : ((√r : ℝ) : ℂ)⁻¹ • c ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_smul, hstar, smul_mul_smul_comm, Matrix.mul_adjugate, hdet, smul_smul, star_inv₀,
        Complex.star_def, Complex.conj_ofReal, mul_assoc, hsq, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hdet, sq, mul_assoc, hsq]
  refine ⟨⟨_, hu⟩, fun γ => eq_mul_inv_of_mul_eq (Subtype.ext ?_)⟩
  show (ρ' γ).1 * (((√r : ℝ) : ℂ)⁻¹ • c) = (((√r : ℝ) : ℂ)⁻¹ • c) * (ρ γ).1
  rw [mul_smul_comm, smul_mul_assoc, hci γ]

end FurtherTheory.Faithful.Szego

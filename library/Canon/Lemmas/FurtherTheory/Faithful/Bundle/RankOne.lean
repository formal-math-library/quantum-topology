/-
Lines in a Hermitian space given by idempotent matrices of rank one.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Idempotent matrices of rank one

An idempotent matrix of rank one is `v ⊗ h` for a unit vector `v` and a covector `h` with
`h v = 1`.  For a smooth family of such matrices `h dv` is the form of a connection in the lines
of the vectors `v`, whose curvature is a trace.

## Main definitions and results

* `FurtherTheory.Faithful.rangeProj`: the orthogonal projection to the range.
* `FurtherTheory.Faithful.eq_vecMulVec_of_mulVec_eq`: the covector of a unit vector in the range.
* `FurtherTheory.Faithful.fderiv_dotProduct_fderiv`: the exterior derivative of `h dv`.
* `FurtherTheory.Faithful.trace_vecMulVec_mul_commutator`: its expression as a trace.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {ι : Type*} [Fintype ι]

/-- The orthogonal projection to the range of a matrix of rank one. -/
def rangeProj (q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Matrix.trace (q * star q))⁻¹ • (q * star q)

theorem star_dotProduct_self (u : ι → ℂ) : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

theorem star_dotProduct_self_ne_zero {u : ι → ℂ} (hu : u ≠ 0) : star u ⬝ᵥ u ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  rw [star_dotProduct_self, Complex.ofReal_ne_zero]
  exact (Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
    have := norm_pos_iff.2 hi
    positivity⟩).ne'

/-- An idempotent matrix of rank one, with a unit vector in its range. -/
theorem exists_unit_vecMulVec {u w : ι → ℂ} (hw : w ⬝ᵥ u = 1) :
    ∃ v h : ι → ℂ, star v ⬝ᵥ v = 1 ∧ h ⬝ᵥ v = 1 ∧ vecMulVec u w = vecMulVec v h := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hw
  have hs := star_dotProduct_self_ne_zero hu
  have hs0 : (0 : ℝ) ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  set s : ℂ := ((√(∑ i, ‖u i‖ ^ 2) : ℝ) : ℂ) with hsdef
  have hss : s * s = star u ⬝ᵥ u := by
    rw [star_dotProduct_self, ← Complex.ofReal_mul, Real.mul_self_sqrt hs0]
  have hsn : s ≠ 0 := fun h => hs (by rw [← hss, h, zero_mul])
  have hsr : star s = s := Complex.conj_ofReal _
  refine ⟨s⁻¹ • u, s • w, ?_, ?_, ?_⟩
  · rw [star_smul, star_inv₀, hsr, smul_dotProduct, dotProduct_smul, ← hss, smul_eq_mul,
      smul_eq_mul]
    field_simp
  · rw [smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one,
      mul_inv_cancel₀ hsn]
  · rw [smul_vecMulVec, vecMulVec_smul, smul_smul, inv_mul_cancel₀ hsn, one_smul]

theorem trace_vecMulVec_mul_star_ne_zero {v h : ι → ℂ} (hv : star v ⬝ᵥ v = 1) (hh : h ⬝ᵥ v = 1) :
    Matrix.trace (vecMulVec v h * star (vecMulVec v h)) ≠ 0 := by
  rw [star_eq_conjTranspose, conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec,
    dotProduct_smul, dotProduct_comm v, hv, smul_eq_mul, mul_one, dotProduct_comm]
  refine star_dotProduct_self_ne_zero ?_
  rintro rfl
  simp at hh

theorem rangeProj_vecMulVec {v h : ι → ℂ} (hv : star v ⬝ᵥ v = 1) (hh : h ⬝ᵥ v = 1) :
    rangeProj (vecMulVec v h) = vecMulVec v (star v) := by
  have h0 := trace_vecMulVec_mul_star_ne_zero hv hh
  rw [rangeProj]
  rw [star_eq_conjTranspose, conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec,
    dotProduct_smul, dotProduct_comm v, hv, smul_eq_mul, mul_one] at h0 ⊢
  rw [vecMulVec_smul, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- An idempotent matrix of rank one through a unit vector in its range. -/
theorem eq_vecMulVec_of_mulVec_eq {v h x : ι → ℂ} (hv : star v ⬝ᵥ v = 1) (hh : h ⬝ᵥ v = 1)
    (hx : star x ⬝ᵥ x = 1) (hqx : rangeProj (vecMulVec v h) *ᵥ x = x) :
    vecMulVec x (star x ᵥ* vecMulVec v h) = vecMulVec v h ∧
      (star x ᵥ* vecMulVec v h) ⬝ᵥ x = 1 := by
  rw [rangeProj_vecMulVec hv hh, vecMulVec_mulVec, op_smul_eq_smul] at hqx
  generalize star v ⬝ᵥ x = a at hqx
  subst hqx
  rw [star_smul, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one] at hx
  rw [star_smul, vecMul_vecMulVec, smul_dotProduct, hv, smul_vecMulVec, vecMulVec_smul, smul_smul,
    smul_dotProduct, dotProduct_smul, hh, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    mul_comm a, hx, one_smul]
  exact ⟨rfl, rfl⟩

/-- The curvature of a line in terms of a vector and a covector. -/
theorem trace_vecMulVec_mul_commutator {v h v₁ v₂ h₁ h₂ : ι → ℂ} (hv : h ⬝ᵥ v = 1)
    (e₁ : h₁ ⬝ᵥ v + h ⬝ᵥ v₁ = 0) (e₂ : h₂ ⬝ᵥ v + h ⬝ᵥ v₂ = 0) :
    Matrix.trace (vecMulVec v h *
      ((vecMulVec v₁ h + vecMulVec v h₁) * (vecMulVec v₂ h + vecMulVec v h₂) -
      (vecMulVec v₂ h + vecMulVec v h₂) * (vecMulVec v₁ h + vecMulVec v h₁))) =
      h₁ ⬝ᵥ v₂ - h₂ ⬝ᵥ v₁ := by
  have e₁' := eq_neg_of_add_eq_zero_left e₁
  have e₂' := eq_neg_of_add_eq_zero_left e₂
  simp only [mul_add, add_mul, mul_sub, vecMulVec_mul_vecMulVec, vecMulVec_smul, mul_smul_comm,
    trace_add, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul, hv, dotProduct_comm v, e₁', e₂']
  ring

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_dotProduct {f g : E → ι → ℂ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : E) :
    fderiv ℝ (fun y => f y ⬝ᵥ g y) z a = fderiv ℝ f z a ⬝ᵥ g z + f z ⬝ᵥ fderiv ℝ g z a := by
  have hfi := fun i => hasFDerivAt_pi'.1 hf.hasFDerivAt i
  have hgi := fun i => hasFDerivAt_pi'.1 hg.hasFDerivAt i
  have h : HasFDerivAt (fun y => f y ⬝ᵥ g y) _ z :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hfi i).mul (hgi i)
  rw [h.fderiv]
  simp [dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]

/-- The exterior derivative of the one-form `h ⬝ dv`. -/
theorem fderiv_dotProduct_fderiv {h v : E → ι → ℂ} {z : E} (hh : DifferentiableAt ℝ h z)
    (hv : ContDiffAt ℝ ∞ v z) (a b : E) :
    fderiv ℝ (fun y => h y ⬝ᵥ fderiv ℝ v y b) z a - fderiv ℝ (fun y => h y ⬝ᵥ fderiv ℝ v y a) z b =
      fderiv ℝ h z a ⬝ᵥ fderiv ℝ v z b - fderiv ℝ h z b ⬝ᵥ fderiv ℝ v z a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hd' : ∀ b, DifferentiableAt ℝ (fun y => fderiv ℝ v y b) z := fun b =>
    hd.clm_apply (differentiableAt_const b)
  have hs := hv.isSymmSndFDerivAt (n := ∞)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) a b
  have hc : ∀ a b, fderiv ℝ (fun y => fderiv ℝ v y b) z a = fderiv ℝ (fderiv ℝ v) z a b :=
    fun a b => by
      rw [fderiv_clm_apply hd (differentiableAt_const b)]
      simp
  rw [fderiv_dotProduct hh (hd' b), fderiv_dotProduct hh (hd' a), hc, hc, hs]
  ring

end Calculus

end FurtherTheory.Faithful

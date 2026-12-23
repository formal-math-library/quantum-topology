/-
Tensor products with the complex conjugate of a representation.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.Tensor

/-!
# Tensor products with the complex conjugate of a representation

The tensor product of a representation with the complex conjugate of another one with the same
central value is a representation of the surface group itself.

## Main results

* `TwistedModuli.exists_tensor_conj`
* `TwistedModuli.kroneckerHom_centre_eq`
* `TwistedModuli.exists_centre_eq_star`
-/

open Matrix FlatConnection Complex Real
open scoped Kronecker

namespace TwistedModuli

/-- The complex conjugate of a special unitary matrix. -/
def conjHom (r : Type*) [Fintype r] [DecidableEq r] :
    specialUnitaryGroup r ℂ →* specialUnitaryGroup r ℂ where
  toFun A := ⟨A.1.map star, mem_specialUnitaryGroup_iff.2 ⟨by
    have h := congrArg transpose (mem_unitaryGroup_iff'.1 A.2.1)
    rw [transpose_mul, transpose_one] at h
    have h1 : star (A.1.map star) = A.1ᵀ := Matrix.ext fun i j => star_star (A.1 j i)
    exact mem_unitaryGroup_iff'.2 (h1 ▸ h), by
    have h := congrArg star (mem_specialUnitaryGroup_iff.1 A.2).2
    rw [← det_conjTranspose, star_one] at h
    exact (det_transpose _).symm.trans h⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (Matrix.map_mul (f := starRingEnd ℂ))

variable {g n r s k p : ℕ} {z : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)}
  {z₀ : Subgroup.center (specialUnitaryGroup (Fin s) ℂ)}

theorem exp_mul_star (t : ℝ) : Complex.exp (t * I) * star (Complex.exp (t * I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add,
    mul_neg, add_neg_cancel, Complex.exp_zero]

/-- The tensor product with the complex conjugate of a representation with the same central
value. -/
theorem exists_tensor_conj {c : ℂ} (h₀ : z₀.1.1 = c • (1 : Matrix (Fin s) (Fin s) ℂ))
    (h : z.1.1 = c • (1 : Matrix (Fin r) (Fin r) ℂ)) (hc : c * star c = 1)
    (σ₀ : centralHolonomyVariety g (specialUnitaryGroup (Fin s) ℂ) z₀)
    (σ : centralHolonomyVariety g (specialUnitaryGroup (Fin r) ℂ) z) (e : Fin s × Fin r ≃ Fin k) :
    ∃ κ : centralHolonomyVariety g (specialUnitaryGroup (Fin k) ℂ) (specialUnitaryCentre k 0),
      ∀ x, (κ.1 x).1 = reindex e e ((σ₀.1 x).1 ⊗ₖ (σ.1 x).1.map star) := by
  refine ⟨combine (f := (kroneckerHom e).comp ((MonoidHom.id _).prodMap (conjHom (Fin r)))) ?_ σ σ₀,
    fun x => rfl⟩
  refine Subtype.ext ?_
  change reindex e e (z₀.1.1 ⊗ₖ z.1.1.map star) = (specialUnitaryCentre k 0).1.1
  have h1 : (c • (1 : Matrix (Fin r) (Fin r) ℂ)).map star = star c • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h₀, h, h1, smul_kronecker, kronecker_smul, smul_smul, hc, one_smul, one_kronecker_one]
  simp [specialUnitaryCentre]

/-- The number by which the centre acts on the first factor, and its inverse on the second: the
tensor product is trivial. -/
theorem kroneckerHom_centre_eq {d : ZMod n}
    (h : z.1.1 = star (Complex.exp ((2 * π * d.val / n : ℝ) * I)) •
      (1 : Matrix (Fin r) (Fin r) ℂ)) (e : Fin n × Fin r ≃ Fin p) :
    kroneckerHom e (specialUnitaryCentre n d, z) = specialUnitaryCentre p 0 := by
  refine Subtype.ext ?_
  change reindex e e ((Complex.exp ((2 * π * d.val / n : ℝ) * I) •
    (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ z.1.1) = (specialUnitaryCentre _ 0).1.1
  rw [h, smul_kronecker, kronecker_smul, smul_smul, exp_mul_star, one_smul, one_kronecker_one]
  simp [specialUnitaryCentre]

/-- The inverse of a central value in another rank. -/
theorem exists_centre_eq_star [NeZero n] [NeZero r] (d : ZMod n) (hr : n ∣ r * d.val) :
    ∃ d' : ZMod r, (specialUnitaryCentre r d').1.1 =
      star (Complex.exp ((2 * π * d.val / n : ℝ) * I)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  obtain ⟨m, hm⟩ := hr
  obtain ⟨q, hq⟩ : (r : ℤ) ∣ (-(m : ZMod r)).val + m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  refine ⟨-m, ?_⟩
  change Complex.exp ((2 * π * (-(m : ZMod r)).val / r : ℝ) * I) • 1 = _
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q, ?_⟩
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hm' : (r : ℂ) * d.val = n * m := by exact_mod_cast hm
  have hq' : ((-(m : ZMod r)).val : ℂ) + m = r * q := by exact_mod_cast hq
  push_cast
  field_simp
  linear_combination n * hq' + hm'

end TwistedModuli

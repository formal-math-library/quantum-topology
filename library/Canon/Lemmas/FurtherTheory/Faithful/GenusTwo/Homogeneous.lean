/-
Division of homogeneous polynomials by a variable, and homogenisation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PolynomialGrowth
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Homogeneous polynomials

## Main results

* `FurtherTheory.Faithful.X_dvd_of_eval_eq_zero`: a polynomial that vanishes where a variable does
  is a multiple of the variable.
* `FurtherTheory.Faithful.exists_isHomogeneous_of_affine`: an equation in affine coordinates as one
  in homogeneous coordinates.
-/

noncomputable section

namespace FurtherTheory.Faithful

variable {σ : Type*}

/-- A polynomial that vanishes at the zeros of a variable is a multiple of the variable. -/
theorem X_dvd_of_eval_eq_zero {i : σ} {P : MvPolynomial σ ℂ}
    (h : ∀ z : σ → ℂ, z i = 0 → MvPolynomial.eval z P = 0) : MvPolynomial.X i ∣ P := by
  classical
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    MvPolynomial.aeval (Function.update MvPolynomial.X i 0)
  have h0 : φ P = 0 := MvPolynomial.funext fun z => by
    have e : (MvPolynomial.aeval z).comp φ = MvPolynomial.aeval (Function.update z i 0) :=
      MvPolynomial.algHom_ext fun j => by
        by_cases hj : j = i
        · subst hj
          simp [φ]
        · simp [φ, hj]
    have h1 := DFunLike.congr_fun e P
    rw [AlgHom.comp_apply] at h1
    rw [map_zero, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, h1]
    exact h _ (Function.update_self i 0 z)
  have e : (Ideal.Quotient.mkₐ ℂ (Ideal.span {MvPolynomial.X i})).comp φ =
      Ideal.Quotient.mkₐ ℂ (Ideal.span {MvPolynomial.X i}) :=
    MvPolynomial.algHom_ext fun j => by
      by_cases hj : j = i
      · subst hj
        simp [φ]
      · simp [φ, hj]
  have h2 := DFunLike.congr_fun e P
  rw [AlgHom.comp_apply, h0, map_zero, eq_comm] at h2
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)

/-- A factor of a homogeneous polynomial, the other being a variable, is homogeneous. -/
theorem isHomogeneous_of_X_mul {i : σ} {P : MvPolynomial σ ℂ} {k : ℕ}
    (h : (MvPolynomial.X i * P).IsHomogeneous (k + 1)) : P.IsHomogeneous k := fun e he => by
  have h1 := h (d := Finsupp.single i 1 + e) (by rwa [MvPolynomial.coeff_X_mul])
  rw [map_add, Finsupp.weight_single] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  omega

/-- The values of a linear form. -/
theorem exists_eq_sum_of_isHomogeneous_one {m : ℕ} {P : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous 1) :
    ∃ a : Fin m → ℂ, ∀ z, MvPolynomial.eval z P = ∑ j, a j * z j := by
  rw [← MvPolynomial.mem_homogeneousSubmodule,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at hP
  obtain ⟨a, rfl⟩ := hP
  exact ⟨a, fun z => by simp [MvPolynomial.smul_eval]⟩

/-- **Homogenisation**: an equation in the quotients of the coordinates by the first of them gives
a homogeneous equation. -/
theorem exists_isHomogeneous_of_affine {m : ℕ} {P : MvPolynomial (Fin m) ℂ} (hP : P ≠ 0) :
    ∃ (l : ℕ) (R : MvPolynomial (Fin (m + 1)) ℂ), R ≠ 0 ∧ R.IsHomogeneous l ∧
      ∀ z : Fin (m + 1) → ℂ, z 0 ≠ 0 →
        MvPolynomial.eval z R = z 0 ^ l * MvPolynomial.eval (fun j => z j.succ / z 0) P := by
  let R : MvPolynomial (Fin (m + 1)) ℂ := ∑ k ∈ Finset.range (P.totalDegree + 1),
    MvPolynomial.X 0 ^ (P.totalDegree - k) *
      MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent k P)
  have hR : ∀ z : Fin (m + 1) → ℂ, z 0 ≠ 0 → MvPolynomial.eval z R =
      z 0 ^ P.totalDegree * MvPolynomial.eval (fun j => z j.succ / z 0) P := by
    intro z hz
    have h1 := congrArg (MvPolynomial.eval fun j => z j.succ / z 0)
      (MvPolynomial.sum_homogeneousComponent P)
    rw [← h1, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ P.totalDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e : (fun j : Fin m => z j.succ / z 0) = (z 0)⁻¹ • fun j => z j.succ :=
      funext fun j => by rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [e, eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k P),
      map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename, ← mul_assoc, inv_pow,
      pow_sub₀ _ hz hk']
    rfl
  refine ⟨P.totalDegree, R, fun h0 => hP (MvPolynomial.funext fun w => ?_), ?_, hR⟩
  · have h1 := hR (Fin.cons 1 w) (by simp)
    simp only [h0, map_zero, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ, div_one] at h1
    rw [← h1, map_zero]
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
    have hk' : k ≤ P.totalDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin (m + 1))
      (P.totalDegree - k)).mul ((MvPolynomial.homogeneousComponent_isHomogeneous k
        P).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel hk'] at h1

end FurtherTheory.Faithful

end

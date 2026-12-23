import Canon.Lemmas.FurtherTheorems.IndexFour.Invariance
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# The outer period of an automorphism of a factor

An automorphism of a factor that is not free is inner, so the powers of an automorphism are free up
to a first inner one, if there is one at all.

## Main results

* `FurtherTheorems.IndexFour.exists_apply_eq_of_not_isFree`: an automorphism that is not free is inner.
* `FurtherTheorems.IndexFour.exists_isTwist_or_isFree`: the outer period, finite or infinite.
* `FurtherTheorems.IndexFour.IsTwist.pow_eq_one`: the obstruction is a root of unity.
-/

namespace FurtherTheorems.IndexFour

section Algebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The obstruction of an automorphism of outer period `n` is an `n`-th root of unity. -/
theorem IsTwist.pow_eq_one [Nontrivial A] {θ : A ≃⋆ₐ[ℂ] A} {n : ℕ} {u : A} {γ : ℂ}
    (h : IsTwist θ n u γ) : γ ^ n = 1 := by
  have h1 : ∀ k, (θ ^ k) u = γ ^ k • u := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [pow_succ]
      show (θ ^ k) (θ u) = _
      rw [h.apply_self, map_smul, ih, smul_smul, ← pow_succ']
  have h2 := h1 n
  rw [h.pow_apply, mul_assoc, h.mul_star_self, mul_one] at h2
  have h3 : u ≠ 0 := fun h0 => by simpa [h0] using h.star_mul_self
  have h4 : (1 - γ ^ n) • u = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
  have h5 := congrArg (· * star u) h4
  simp only [smul_mul_assoc, h.mul_star_self, zero_mul] at h5
  have h6 : (algebraMap ℂ A) (1 - γ ^ n) = algebraMap ℂ A 0 := by
    rw [Algebra.algebraMap_eq_smul_one, h5, map_zero]
  exact (sub_eq_zero.1 ((algebraMap ℂ A).injective h6)).symm

end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : VonNeumannAlgebra H}

/-- An automorphism of a factor that is not free is inner. -/
theorem exists_apply_eq_of_not_isFree (hP : HasTrivialCentre P.toStarSubalgebra)
    {θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra} (hθ : ¬ IsFree θ) :
    ∃ u, star u * u = 1 ∧ u * star u = 1 ∧ ∀ x, θ x = u * x * star u := by
  unfold IsFree at hθ
  push Not at hθ
  obtain ⟨a, ha, ha0⟩ := hθ
  have ha' : ∀ x, star a * x = θ x * star a := fun x => by
    have h := congrArg star (ha (star x))
    rwa [star_mul, star_mul, star_star, map_star, star_star] at h
  obtain ⟨c, hc⟩ := hP (a * star a) fun x => by
    rw [mul_assoc, ha', ← mul_assoc, ← ha, mul_assoc]
  obtain ⟨d, hd⟩ := hP (star a * a) fun x => by
    obtain ⟨y, rfl⟩ := EquivLike.surjective θ x
    rw [mul_assoc, ← ha, ← mul_assoc, ha', mul_assoc]
  have hsa0 : star a ≠ 0 := fun h => ha0 (star_eq_zero.1 h)
  -- the two scalars are one positive number
  have hcd : d = c := by
    have h : (d - c) • star a = 0 := by
      rw [sub_smul, sub_eq_zero, ← one_mul (star a), ← smul_mul_assoc, ← hd, mul_assoc, hc,
        mul_smul_comm, mul_one, one_mul]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hsa0)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, (star a : P.toStarSubalgebra).1 ξ ≠ 0 := by
    by_contra h
    push Not at h
    exact hsa0 (Subtype.ext (ContinuousLinearMap.ext h))
  have h1 : (‖(star a : P.toStarSubalgebra).1 ξ‖ : ℂ) ^ 2 = c * (‖ξ‖ : ℂ) ^ 2 := by
    have h2 := congrArg (fun x : P.toStarSubalgebra => inner ℂ ξ (x.1 ξ)) hc
    have h3 : inner ℂ ξ ((a * star a : P.toStarSubalgebra).1 ξ) =
        inner ℂ ((star a : P.toStarSubalgebra).1 ξ) ((star a : P.toStarSubalgebra).1 ξ) :=
      (ContinuousLinearMap.adjoint_inner_left a.1 _ ξ).symm
    have h4 : inner ℂ ξ ((c • 1 : P.toStarSubalgebra).1 ξ) = c * inner ℂ ξ ξ := inner_smul_right ξ ξ c
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans (h3.symm.trans (h2.trans
      (h4.trans (congrArg (c * ·) (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ)))))
  have hξ0 : ξ ≠ 0 := fun h => hξ (by rw [h, map_zero])
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r :=
    ⟨‖(star a : P.toStarSubalgebra).1 ξ‖ ^ 2 / ‖ξ‖ ^ 2,
      div_pos (pow_pos (norm_pos_iff.2 hξ) 2) (pow_pos (norm_pos_iff.2 hξ0) 2), by
      push_cast
      rw [eq_div_iff (pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.2 hξ0)), h1]⟩
  subst hcd
  have hrr : ((√r : ℝ) : ℂ)⁻¹ * ((√r : ℝ) : ℂ)⁻¹ * r = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hst : star (((√r : ℝ) : ℂ)⁻¹ • star a) = ((√r : ℝ) : ℂ)⁻¹ • a := by
    rw [star_smul, star_star, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  refine ⟨((√r : ℝ) : ℂ)⁻¹ • star a, ?_, ?_, fun x => ?_⟩
  · rw [hst, smul_mul_smul_comm, hc, smul_smul, hrr, one_smul]
  · rw [hst, smul_mul_smul_comm, hd, smul_smul, hrr, one_smul]
  · rw [hst, smul_mul_assoc, ha', smul_mul_smul_comm, mul_assoc, hd, mul_smul_comm, mul_one,
      smul_smul, hrr, one_smul]

/-- **The outer period of an automorphism of a factor.** Either a positive power is inner, and then
the automorphism has a finite outer period and an obstruction, or all positive powers are free. -/
theorem exists_isTwist_or_isFree (hP : HasTrivialCentre P.toStarSubalgebra)
    (θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra) :
    (∃ n u γ, IsTwist θ n u γ) ∨ ∀ k, 0 < k → IsFree (θ ^ k) := by
  classical
  by_cases h : ∃ k, 0 < k ∧ ¬ IsFree (θ ^ k)
  swap
  · push Not at h
    exact Or.inr h
  obtain ⟨hn, hfree⟩ := Nat.find_spec h
  obtain ⟨u, hu, hu', hθ⟩ := exists_apply_eq_of_not_isFree hP hfree
  set n := Nat.find h
  obtain ⟨γ, hγ⟩ := hP (star u * θ u) fun x => by
    obtain ⟨y, rfl⟩ := EquivLike.surjective θ x
    have h1 : θ u * θ y * star (θ u) = u * θ y * star u := by
      rw [← map_star, ← map_mul, ← map_mul, ← hθ, ← hθ, ← StarAlgEquiv.mul_apply,
        ← StarAlgEquiv.mul_apply, ← pow_succ', ← pow_succ]
    have h3 : star (θ u) * θ u = 1 := by rw [← map_star, ← map_mul, hu, map_one]
    calc star u * θ u * θ y = star u * (θ u * θ y * star (θ u)) * θ u := by
          simp only [mul_assoc, h3, mul_one]
      _ = θ y * (star u * θ u) := by
          rw [h1]
          simp only [← mul_assoc, hu, one_mul]
  refine Or.inl ⟨n, u, γ, hn, hu, hu', hθ, fun k hk hkn => ?_, ?_⟩
  · by_contra hk'
    exact Nat.find_min h hkn ⟨hk, hk'⟩
  · calc θ u = u * (star u * θ u) := by rw [← mul_assoc, hu', one_mul]
      _ = γ • u := by rw [hγ, mul_smul_comm, mul_one]

end FurtherTheorems.IndexFour

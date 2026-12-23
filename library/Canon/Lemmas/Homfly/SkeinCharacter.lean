import Canon.Lemmas.Homfly.SkeinAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# One-dimensional representations of the HOMFLY skein algebra of braids

An algebra map from `Homfly.SkeinAlgebra K t x k` to the ground field sends the class of every
Artin generator to a scalar `r` with `t r - 1 / (t r) = x`, and every nonzero such scalar is the
common value of the generators in one such map.  For `x = s - s⁻¹` the scalar is `s / t` or
`-1 / (s t)`.
-/

namespace Homfly

namespace SkeinAlgebra

variable {K : Type*} [Field K] (t x : K) {k : ℕ}

/-- An algebra map from the skein algebra to an algebra sends the classes of a generator and of
its inverse to elements that satisfy the skein relation. -/
theorem algHom_skein {A : Type*} [Ring A] [Algebra K A] (F : SkeinAlgebra K t x k →ₐ[K] A)
    (i : Fin (k - 1)) :
    t • F (ofBraid t x (Braid.BraidGroup.σ i)) - t⁻¹ • F (ofBraid t x (Braid.BraidGroup.σ i)⁻¹) =
      x • (1 : A) := by
  have h := congrArg F (ofBraid_skein t x i)
  rwa [map_sub, map_smul, map_smul, map_smul, map_one] at h

/-- The value `r` of an algebra map to the ground field on the class of a generator satisfies
`t r - 1 / (t r) = x`. -/
theorem character_skein (χ : SkeinAlgebra K t x k →ₐ[K] K) (i : Fin (k - 1)) :
    t * χ (ofBraid t x (Braid.BraidGroup.σ i)) -
      t⁻¹ * (χ (ofBraid t x (Braid.BraidGroup.σ i)))⁻¹ = x := by
  have h := algHom_skein t x χ i
  have hinv : χ (ofBraid t x (Braid.BraidGroup.σ i)⁻¹) =
      (χ (ofBraid t x (Braid.BraidGroup.σ i)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rw [hinv] at h
  simpa using h

/-- A nonzero scalar `r` with `t r - 1 / (t r) = x` is the common value on the classes of the
generators of an algebra map from the skein algebra to the ground field. -/
theorem exists_character (r : K) (hr0 : r ≠ 0) (hr : t * r - t⁻¹ * r⁻¹ = x) (k : ℕ) :
    ∃ χ : SkeinAlgebra K t x k →ₐ[K] K, ∀ i : Fin (k - 1),
      χ (ofBraid t x (Braid.BraidGroup.σ i)) = r := by
  refine ⟨lift t x (scalarHom k r hr0) fun i => ?_, fun i => ?_⟩
  · rw [scalarHom_σ, scalarHom_σ_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    exact hr
  · exact (lift_ofBraid t x _ _ _).trans (scalarHom_σ r hr0 i)

/-- For `t ≠ 0` and `x = s - s⁻¹` with `s ≠ 0`, an algebra map from the skein algebra to the
ground field sends the class of a generator to `s / t` or to `-1 / (s t)`. -/
theorem character_eq_or (ht : t ≠ 0) (s : K) (hs : s ≠ 0) (hx : x = s - s⁻¹)
    (χ : SkeinAlgebra K t x k →ₐ[K] K) (i : Fin (k - 1)) :
    χ (ofBraid t x (Braid.BraidGroup.σ i)) = s * t⁻¹ ∨
      χ (ofBraid t x (Braid.BraidGroup.σ i)) = -(s * t)⁻¹ := by
  subst hx
  have h := congrArg χ (ofBraid_σ_mul_self t (s - s⁻¹) ht i)
  rw [map_mul, map_add, map_smul, map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one] at h
  have key : (χ (ofBraid t (s - s⁻¹) (Braid.BraidGroup.σ i)) - s * t⁻¹) *
      (χ (ofBraid t (s - s⁻¹) (Braid.BraidGroup.σ i)) + (s * t)⁻¹) = 0 := by
    field_simp
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 key with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

end SkeinAlgebra

end Homfly

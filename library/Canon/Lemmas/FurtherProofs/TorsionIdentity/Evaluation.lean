/-
The torsion identity of a group ring at the roots of unity.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Alexander.NormalizedPolynomial

/-!
# The torsion identity at roots of unity

The torsion identity of a lens space surgery holds in the group ring of `ℤ / n` for the normalised
Alexander polynomial.  Every Alexander polynomial is a unit times the normalised one, and an `n`-th
root of unity is a character of `ℤ / n`, so the identity holds at the root of unity for every
Alexander polynomial, up to a sign and a power.

## Main results

* `FurtherProofs.TorsionIdentity.exists_normalized`: the normalised polynomial.
* `FurtherProofs.TorsionIdentity.exists_eval_eq`: the identity at the roots of unity.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial AddMonoidAlgebra

noncomputable section

namespace FurtherProofs.TorsionIdentity

/-- An Alexander polynomial of a knot of the 3-sphere is a unit times the normalised one. -/
theorem exists_normalized (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    ∃ Δ₀ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ₀ ∧
      ∃ (ε : ℤˣ) (j : ℤ), Δ = (ε : ℤ) • (T j * Δ₀) := by
  obtain ⟨k, n, β, hK, hβ⟩ := Alexander.exists_isClosure_of_knot K
  refine ⟨Burau.alexander β, ⟨(Alexander.isAlexanderPolynomial_iff_of_isClosure hK hβ _).2
    ⟨0, Or.inl (by simp)⟩, Alexander.invert_alexander_of_isClosure hβ,
    Alexander.eval₂_one_alexander_of_isClosure hβ⟩, ?_⟩
  obtain ⟨j, rfl | rfl⟩ := (Alexander.isAlexanderPolynomial_iff_of_isClosure hK hβ _).1 hΔ
  · exact ⟨1, j, by simp⟩
  · exact ⟨-1, j, by simp⟩

/-- A root of unity is a character of the group ring of `ℤ / n`. -/
theorem exists_character {n : ℕ} {t : ℂˣ} (ht : t ^ n = 1) :
    ∃ χ : ℤ[ZMod n] →+* ℂ, (∀ k : ℤ, χ (single (k : ZMod n) 1) = (t : ℂ) ^ k) ∧
      ∀ Δ : ℤ[T;T⁻¹], χ (mapDomain Int.cast Δ) = eval₂ (Int.castRingHom ℂ) t Δ := by
  let f : ZMod n →+ Additive ℂˣ := ZMod.lift n
    ⟨zmultiplesHom (Additive ℂˣ) (Additive.ofMul t), by
      rw [zmultiplesHom_apply, natCast_zsmul]
      exact congrArg Additive.ofMul ht⟩
  let F : Multiplicative (ZMod n) →* ℂ :=
    (Units.coeHom ℂ).comp (AddMonoidHom.toMultiplicativeLeft f)
  have hf : ∀ k : ℤ, f k = k • Additive.ofMul t := fun k => ZMod.lift_coe n _ k
  have hF : ∀ k : ℤ, F (Multiplicative.ofAdd (k : ZMod n)) = (t : ℂ) ^ k := fun k => by
    rw [← Units.val_zpow_eq_zpow_val]
    exact congrArg (fun x : Additive ℂˣ => ((Additive.toMul x : ℂˣ) : ℂ)) (hf k)
  refine ⟨(AddMonoidAlgebra.lift ℤ ℂ (ZMod n) F).toRingHom, fun k => ?_, fun Δ => ?_⟩
  · exact (lift_single F _ _).trans ((one_smul _ _).trans (hF k))
  · induction Δ using LaurentPolynomial.induction_on' with
    | add P Q hP hQ => rw [mapDomain_add, map_add, hP, hQ, map_add]
    | C_mul_T k r =>
      rw [eval₂_C_mul_T, ← single_eq_C_mul_T, mapDomain_single]
      refine (lift_single F _ _).trans ?_
      rw [hF, Units.val_zpow_eq_zpow_val, zsmul_eq_mul]
      rfl

/-- **The identity at the roots of unity** for a unit times the polynomial. -/
theorem exists_eval_eq {n : ℕ} {Δ Δ₀ : ℤ[T;T⁻¹]} {ε : ℤˣ} {i : ℤ}
    (hΔ : Δ = (ε : ℤ) • (T i * Δ₀)) {a b : ℤ} {η : ℤˣ} {m : ZMod n}
    (hid : mapDomain (Int.cast : ℤ → ZMod n) Δ₀ * (single (a : ZMod n) 1 - 1) *
      (single (b : ZMod n) 1 - 1) = (η : ℤ) • (single m 1 * (single 1 1 - 1) ^ 2)) :
    ∃ (ε : ℤˣ) (j : ℤ), ∀ t : ℂˣ, t ^ n = 1 →
      eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) * ((t : ℂ) ^ b - 1) =
        ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2 := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective m
  refine ⟨ε * η, i + j, fun t ht => ?_⟩
  obtain ⟨χ, hχ, hχΔ⟩ := exists_character ht
  have h := congrArg χ hid
  have h1 : χ (single (1 : ZMod n) 1) = t := by simpa using hχ 1
  simp only [map_mul, map_sub, map_pow, map_one, map_zsmul, hχ, hχΔ, h1] at h
  have ht0 : (t : ℂ) ≠ 0 := t.ne_zero
  rw [hΔ, map_zsmul, map_mul, eval₂_T, zpow_add₀ ht0, Units.val_zpow_eq_zpow_val, zsmul_eq_mul]
  rw [zsmul_eq_mul] at h
  push_cast
  linear_combination ((ε : ℤ) : ℂ) * (t : ℂ) ^ i * h

end FurtherProofs.TorsionIdentity

end

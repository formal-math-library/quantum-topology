import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting off a first order displacement

Over a `ℚ`-algebra `R` the map `h ↦ h + ε` embeds `R[h]/(h^(n+2))` in the dual numbers over
`R[h]/(h^(n+1))`, lifting the projection: a displacement of order `n + 2` splits into one of order
`n + 1` followed by one of first order.

## Main results

* `DeRhamCrystal.exists_injective_algHom_dualNumber`: the embedding.
-/

open Polynomial

universe u

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R] [Algebra ℚ R]

/-- The embedding of a truncated polynomial ring: it differs by a first order displacement from a
map through the smaller truncation. -/
theorem exists_injective_algHom_dualNumber (n : ℕ) :
    ∃ (Q T : Type u) (_ : CommRing Q) (_ : Algebra k Q) (_ : CommRing T) (_ : Algebra k T)
      (low : (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1 + 1)}) →ₐ[k] Q) (i : Q →ₐ[k] T)
      (ι : (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1 + 1)}) →ₐ[k] T),
      Function.Injective ι ∧
      (∀ r, ι (Ideal.Quotient.mk _ (C r)) = i (low (Ideal.Quotient.mk _ (C r)))) ∧
      (∀ x y, (ι x - i (low x)) * (ι y - i (low y)) = 0) ∧
      low (Ideal.Quotient.mk _ X) ^ (n + 1) = 0 := by
  let q : R[X] →ₐ[k] R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)} := Ideal.Quotient.mkₐ k _
  let l : R →+* DualNumber (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)}) :=
    (TrivSqZeroExt.inlHom _ _).comp (q.toRingHom.comp Polynomial.C)
  let ev : R[X] →ₐ[k] DualNumber (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)}) :=
    { Polynomial.eval₂RingHom l (TrivSqZeroExt.inl (q X) + DualNumber.eps) with
      commutes' := fun r => by
        simp [Polynomial.algebraMap_apply, l, q, TrivSqZeroExt.algebraMap_eq_inl']
        rfl }
  have hev : ∀ p : R[X], ev p = TrivSqZeroExt.inl (q p) + TrivSqZeroExt.inr (q (derivative p)) :=
    fun p => by
      induction p using Polynomial.induction_on with
      | C a => simp [ev, l, -DualNumber.inr_eq_smul_eps]
      | add p p' hp hp' =>
        rw [map_add ev, hp, hp', map_add q, derivative_add, map_add q, TrivSqZeroExt.inl_add,
          TrivSqZeroExt.inr_add]
        abel
      | monomial m a hm =>
        have hX : ev X = TrivSqZeroExt.inl (q X) + DualNumber.eps := Polynomial.eval₂_X _ _
        rw [show C a * X ^ (m + 1) = C a * X ^ m * X by ring, map_mul ev, hm, hX]
        ext
        · simp
        · simp [derivative_mul]
          ring
  have hmem : ∀ p : R[X], q p = 0 ↔ X ^ (n + 1) ∣ p := fun p =>
    (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton
  let low : (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1 + 1)}) →ₐ[k]
      R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)} :=
    Ideal.Quotient.liftₐ _ q fun x hx => (hmem x).2
      ((pow_dvd_pow X (n + 1).le_succ).trans (Ideal.mem_span_singleton.1 hx))
  let i : (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)}) →ₐ[k]
      DualNumber (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)}) :=
    { TrivSqZeroExt.inlHom _ _ with commutes' := fun r => rfl }
  refine ⟨R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)},
    DualNumber (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)}), inferInstance, inferInstance,
    inferInstance, inferInstance, low, i,
    Ideal.Quotient.liftₐ _ ev fun x hx => ?_, ?_, fun r => Polynomial.eval₂_C _ _,
    fun x y => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [hev, (hmem _).2 (Dvd.dvd.mul_right (pow_dvd_pow X (n + 1).le_succ) y), (hmem _).2 ?_]
    · simp [-DualNumber.inr_eq_smul_eps]
    · rw [derivative_mul, derivative_X_pow]
      exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left dvd_rfl _) _)
        (Dvd.dvd.mul_right (pow_dvd_pow X (n + 1).le_succ) _)
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ev p = 0 at hx
    rw [hev] at hx
    have h₀ := X_pow_dvd_iff.1 ((hmem p).1 (by simpa using congrArg TrivSqZeroExt.fst hx))
    have h₁ := X_pow_dvd_iff.1
      ((hmem (derivative p)).1 (by simpa using congrArg TrivSqZeroExt.snd hx))
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (X_pow_dvd_iff.2
      fun i hi => ?_))
    rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
    · exact h₀ i hi'
    · obtain rfl : i = n + 1 := by omega
      have hc := h₁ n (by omega)
      rw [coeff_derivative] at hc
      have hu : IsUnit ((n : R) + 1) := by
        have h0 : IsUnit ((n : ℚ) + 1) := isUnit_iff_ne_zero.2 (by positivity)
        simpa using h0.map (algebraMap ℚ R)
      exact hu.mul_left_eq_zero.1 hc
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective y
    change (ev p - TrivSqZeroExt.inl (q p)) * (ev p' - TrivSqZeroExt.inl (q p')) = 0
    rw [hev, hev, add_sub_cancel_left, add_sub_cancel_left, TrivSqZeroExt.inr_mul_inr]
  · exact (map_pow q X (n + 1)).symm.trans ((hmem _).2 dvd_rfl)

end DeRhamCrystal

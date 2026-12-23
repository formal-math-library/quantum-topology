import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.Reduced
import Mathlib.Algebra.Polynomial.Expand

/-!
# Recursions in the powers of `q` and in those of `q²`

A recursion with coefficients in `q ^ (2 n)` becomes one with coefficients in `q ^ n` when the
square of the inner variable is put for this variable. It stays primitive, and often it still has
the least order.

## Main results

* `Published2.SymmetricHomfly.isPrimitive_map_expand`: the substitution keeps primitive polynomials.
* `Published2.SymmetricHomfly.natDegree_le_of_isRecursion`: a criterion for the least order.
-/

open Polynomial QHolonomic
open scoped LaurentPolynomial

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace Published2.SymmetricHomfly

open Homfly Homfly.SymColour

section Expand

variable {R : Type*} [CommRing R]

/-- A polynomial has an even and an odd part. -/
theorem exists_eq_expand_add (r : R[X]) :
    ∃ r₀ r₁ : R[X], r = expand R 2 r₀ + X * expand R 2 r₁ := by
  induction r using Polynomial.induction_on' with
  | add r s hr hs =>
    obtain ⟨r₀, r₁, rfl⟩ := hr
    obtain ⟨s₀, s₁, rfl⟩ := hs
    exact ⟨r₀ + s₀, r₁ + s₁, by rw [map_add, map_add]; ring⟩
  | monomial n c =>
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · exact ⟨monomial k c, 0, by rw [expand_monomial, mul_comm, map_zero, mul_zero, add_zero]⟩
    · exact ⟨0, monomial k c, by
        rw [expand_monomial, X_mul_monomial, mul_comm, map_zero, zero_add]⟩

/-- A primitive polynomial stays primitive when the square of a variable is put for the inner
variable. -/
theorem isPrimitive_map_expand [IsDomain R] [UniqueFactorizationMonoid R] {γ : R[X][X]}
    (hγ : γ.IsPrimitive) : (γ.map (expand R 2 : R[X] →+* R[X])).IsPrimitive := by
  intro r hr
  have h (i : ℕ) : r ∣ expand R 2 (γ.coeff i) := by
    simpa using (C_dvd_iff_dvd_coeff _ _).1 hr i
  obtain ⟨r₀, r₁, rfl⟩ := exists_eq_expand_add r
  -- the norm
  have hN (i : ℕ) : r₀ ^ 2 - X * r₁ ^ 2 ∣ γ.coeff i ^ 2 := by
    obtain ⟨t, ht⟩ := h i
    obtain ⟨t₀, t₁, rfl⟩ := exists_eq_expand_add t
    refine ⟨t₀ ^ 2 - X * t₁ ^ 2, expand_injective two_pos ?_⟩
    have h1 := congrArg (compRingHom (-X)) ht
    simp only [map_mul, map_add, coe_compRingHom, X_comp, expand_eq_comp_X_pow, comp_assoc,
      X_pow_comp, neg_sq] at h1
    simp only [← expand_eq_comp_X_pow] at h1
    rw [map_pow, sq, map_mul, map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_pow, expand_X]
    nth_rewrite 1 [ht]
    rw [h1]
    ring
  have hu : IsUnit (r₀ ^ 2 - X * r₁ ^ 2) := by
    by_contra hu
    have h0 : r₀ ^ 2 - X * r₁ ^ 2 ≠ 0 := fun h0 => hγ.ne_zero (Polynomial.ext fun i => by
      simpa [h0] using hN i)
    obtain ⟨p, hp, hpN⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    exact hp.not_isUnit (hγ p ((C_dvd_iff_dvd_coeff _ _).2 fun i =>
      hp.prime.dvd_of_dvd_pow (hpN.trans (hN i))))
  refine isUnit_of_dvd_unit ⟨expand R 2 r₀ - X * expand R 2 r₁, ?_⟩ (hu.map (expand R 2))
  rw [map_sub, map_mul, map_pow, map_pow, expand_X]
  ring

/-- The square of a variable commutes with a change of the coefficients. -/
theorem map_map_expand {S : Type*} [CommRing S] (χ : R →+* S) (γ : R[X][X]) :
    (γ.map (expand R 2 : R[X] →+* R[X])).map (mapRingHom χ) =
      (γ.map (mapRingHom χ)).map (expand S 2 : S[X] →+* S[X]) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

/-- The square of a variable does not change the order. -/
theorem natDegree_map_expand (γ : R[X][X]) :
    (γ.map (expand R 2 : R[X] →+* R[X])).natDegree = γ.natDegree :=
  natDegree_map_eq_of_injective (expand_injective two_pos) γ

/-- The multiplication by the square. -/
theorem opValue_map_expand (q : R) (f : ℕ → R) (n : ℕ) (α : R[X][X]) :
    opValue q f n (α.map (expand R 2 : R[X] →+* R[X])) = opValue (q ^ 2) f n α := by
  rw [opValue, opValue, Polynomial.sum_over_range' _ (by simp) (α.natDegree + 1)
    (Nat.lt_succ_of_le natDegree_map_le), Polynomial.sum_over_range _ (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_map, RingHom.coe_coe, expand_eval, ← pow_mul, ← pow_mul, mul_comm]

end Expand

/-- A primitive polynomial is prime when one of its specialisations of the same degree is
irreducible. -/
theorem prime_of_irreducible_map {R F : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field F] {g : R[X]} (hg : g.IsPrimitive) (φ : R →+* F)
    (hd : (g.map φ).natDegree = g.natDegree) (h : Irreducible (g.map φ)) : Prime g := by
  have key {u v : R[X]} (huv : g = u * v) (hu : IsUnit (u.map φ)) : IsUnit u := by
    have h0 := natDegree_mul (left_ne_zero_of_mul (huv ▸ hg.ne_zero))
      (right_ne_zero_of_mul (huv ▸ hg.ne_zero))
    have h1 := hd
    rw [huv, h0, Polynomial.map_mul] at h1
    have h2 := natDegree_mul_le (p := u.map φ) (q := v.map φ)
    have h3 : (v.map φ).natDegree ≤ v.natDegree := natDegree_map_le
    have h4 : (u.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have h5 := eq_C_of_natDegree_eq_zero (p := u) (by omega)
    rw [h5]
    exact isUnit_C.2 (hg _ (h5 ▸ ⟨v, huv⟩))
  refine Irreducible.prime ⟨fun hu => h.not_isUnit (hu.map (mapRingHom φ)), fun u v huv => ?_⟩
  refine (h.isUnit_or_isUnit (a := u.map φ) (b := v.map φ) (by rw [huv, Polynomial.map_mul])).imp
    (key huv) (key (huv.trans (mul_comm u v)))

/-- **The least order.** A sequence in `ℚ(a, q)` with infinitely many terms that are not zero has a
recursion in `q ^ (2 n)`, which at `q = 1` is a coefficient times a primitive polynomial that is
irreducible for one value of the form `m ^ 2` of its inner variable. Then no recursion in `q ^ n`
has smaller order. -/
theorem natDegree_le_of_isRecursion {f : ℕ → AQField} (hf : {n | f n ≠ 0}.Infinite)
    {α : ℤ[T;T⁻¹][T;T⁻¹][X][X]}
    (hα : IsRecursion ((AQField.q : AQField) ^ 2) f (α.map (mapRingHom laurentToAQField)))
    {k : ℤ[T;T⁻¹][X]} {g : ℤ[T;T⁻¹][X][X]} (hk : k ≠ 0) (hg : g.IsPrimitive)
    (hdeg : g.natDegree = α.natDegree)
    (hat : α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) = C k * g)
    {F : Type*} [Field F] (φ : ℤ[T;T⁻¹] →+* F) (m : F)
    (hd : (g.map (eval₂RingHom φ (m ^ 2))).natDegree = g.natDegree)
    (hirr : Irreducible (g.map (eval₂RingHom φ (m ^ 2)))) {β : AQField[X][X]} (hβ : β ≠ 0)
    (hrec : IsRecursion (AQField.q : AQField) f β) : α.natDegree ≤ β.natDegree := by
  let := laurentToAQField.toAlgebra
  have := isFractionRing_laurentToAQField
  have := uniqueFactorizationMonoid_laurent
  have := uniqueFactorizationMonoid_laurentOne
  set ψ := LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1
  have hinj : Function.Injective fun n : ℕ =>
      laurentToAQField (LaurentPolynomial.T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ n := by
    simpa only [laurentToAQField_q] using pow_q_injective
  have hp : (LaurentPolynomial.T 1 - 1 : ℤ[T;T⁻¹][T;T⁻¹]) ≠ 0 := fun h => by
    have h' := congrArg laurentToAQField h
    rw [map_sub, laurentToAQField_q, map_one, map_zero, sub_eq_zero, Units.val_eq_one] at h'
    exact zpow_ne_one_of_independent independent_AQField 1 one_ne_zero (by simpa using h')
  have hev : (eval₂RingHom φ m).comp (expand ℤ[T;T⁻¹] 2 : ℤ[T;T⁻¹][X] →+* ℤ[T;T⁻¹][X]) =
      eval₂RingHom φ (m ^ 2) :=
    Polynomial.ringHom_ext (fun r => by simp) (by simp)
  rw [← natDegree_map_expand α]
  refine natDegree_le_of_prime_at_one (ι := laurentToAQField) (ψ := ψ)
    (q := LaurentPolynomial.T 1) (f := f) rfl hinj (by simp [ψ]) hp (by simp [ψ])
    (fun r hr => sub_one_dvd_of_eval₂_one_eq_zero hr) ⟨0, fun n _ => ?_⟩
    (k := expand _ 2 k) ((expand_ne_zero two_pos).2 hk)
    (g := g.map (expand ℤ[T;T⁻¹] 2 : ℤ[T;T⁻¹][X] →+* ℤ[T;T⁻¹][X]))
    (prime_of_irreducible_map (isPrimitive_map_expand hg) (eval₂RingHom φ m) ?_ ?_) ?_ ?_ hf hβ ?_
  · rw [map_map_expand, opValue_map_expand, laurentToAQField_q]
    exact isRecursion_iff.1 hα n
  · rw [Polynomial.map_map, hev, hd, natDegree_map_expand]
  · rwa [Polynomial.map_map, hev]
  · rw [natDegree_map_expand, natDegree_map_expand, hdeg]
  · rw [map_map_expand, hat, Polynomial.map_mul, map_C, RingHom.coe_coe]
  · rwa [laurentToAQField_q]

end Published2.SymmetricHomfly

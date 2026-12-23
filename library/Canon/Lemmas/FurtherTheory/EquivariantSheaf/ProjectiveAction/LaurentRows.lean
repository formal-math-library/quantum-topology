/-
Normalised rows of Laurent polynomials.
-/
import Canon.Lemmas.RingTheory.LaurentCoaction

/-!
# Normalised rows of Laurent polynomials

The homogeneous coordinates of the orbits of an action of the multiplicative group are a row of
Laurent polynomials, up to a power of the variable.  In a normalised row the least exponent is
zero.

## Main results

* `exists_isNormalised`, `IsNormalised.eq_zero_of_coeff_add`, `IsNormalised.map`
-/

open LaurentPolynomial LaurentCoaction

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {A B I : Type*} [CommRing A] [CommRing B]

/-- A row of Laurent polynomials is normalised if no negative power of the variable occurs in it
and a constant coefficient is not zero. -/
def IsNormalised (p : I → A[T;T⁻¹]) : Prop :=
  (∀ k, ∀ d < 0, (p k).coeff d = 0) ∧ ∃ k, (p k).coeff 0 ≠ 0

/-- A row that is not zero is normalised by a power of the variable. -/
theorem exists_isNormalised [Finite I] {p : I → A[T;T⁻¹]} (hp : p ≠ 0) :
    ∃ m : ℤ, IsNormalised fun k => T m * p k := by
  have hT (m d : ℤ) (f : A[T;T⁻¹]) : (T m * f).coeff d = f.coeff (d - m) :=
    (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (d - m) fun e _ => by omega).trans (one_mul _)
  have hne : (⋃ k, ((p k).coeff.support : Set ℤ)).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
    obtain ⟨d, hd⟩ := Finsupp.support_nonempty_iff.2 fun h =>
      hk (AddMonoidAlgebra.coeff_eq_zero.1 h)
    exact ⟨d, Set.mem_iUnion.2 ⟨k, hd⟩⟩
  obtain ⟨m, hm⟩ := (Set.finite_iUnion fun k => Finset.finite_toSet _).exists_minimal hne
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hm.prop
  refine ⟨-m, fun k d hd => ?_, l, ?_⟩
  · by_contra h
    rw [hT] at h
    have := hm.le_of_le (Set.mem_iUnion.2 ⟨k, Finsupp.mem_support_iff.2 h⟩) (by omega)
    omega
  · rw [hT, zero_sub, neg_neg]
    exact Finsupp.mem_support_iff.1 hl

/-- A multiple of a normalised row that is normalised has the same exponents. -/
theorem IsNormalised.eq_zero_of_coeff_add [NoZeroDivisors A] {p q : I → A[T;T⁻¹]}
    (hp : IsNormalised p) (hq : IsNormalised q) {e : A} (he : e ≠ 0) {m : ℤ}
    (h : ∀ k d, (q k).coeff (d + m) = e * (p k).coeff d) : m = 0 := by
  obtain ⟨k, hk⟩ := hp.2
  obtain ⟨l, hl⟩ := hq.2
  have h1 : ¬ m < 0 := fun hm => mul_ne_zero he hk (by rw [← h, zero_add, hq.1 k m hm])
  have h2 : ¬ -m < 0 := fun hm => hl (by rw [← neg_add_cancel m, h, hp.1 l _ hm, mul_zero])
  omega

/-- An injective map of the coefficients keeps normalised rows. -/
theorem IsNormalised.map {p : I → A[T;T⁻¹]} (hp : IsNormalised p) {f : A →+* B}
    (hf : Function.Injective f) :
    IsNormalised fun k => eval₂ (C.comp f) (unitT B) (p k) := by
  refine ⟨fun k d hd => ?_, hp.2.imp fun k hk => ?_⟩
  · rw [coeff_eval₂_C_comp, hp.1 k d hd, map_zero]
  · rwa [coeff_eval₂_C_comp, (map_ne_zero_iff f hf)]

end FurtherTheory.EquivariantSheaf

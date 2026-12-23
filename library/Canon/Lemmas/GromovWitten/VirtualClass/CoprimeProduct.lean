/-
Monic polynomials whose other coefficients are nilpotent.
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# Products of polynomials with one zero

A monic polynomial whose other coefficients are nilpotent has one zero, up to nilpotent elements.
Two such polynomials, moved by numbers whose difference is invertible, are coprime.

## Main results

* `GromovWitten.dvd_of_map_eq_mul`: divisibility in a larger ring.
* `GromovWitten.eq_prod_of_dvd`: a monic polynomial that such polynomials divide is their product,
  if it has the right degree.
-/

open Polynomial

namespace GromovWitten

variable {R S : Type*} [CommRing R]

/-- Divisibility by a monic polynomial does not change in a larger ring. -/
theorem dvd_of_map_eq_mul [Ring S] {i : R →+* S} (hi : Function.Injective i) {e f : R[X]}
    (he : e.Monic) {b : S[X]} (h : f.map i = b * e.map i) : e ∣ f := by
  nontriviality R
  have h1 : (f %ₘ e).map i = (b - (f /ₘ e).map i) * e.map i := by
    rw [sub_mul, ← h, ← Polynomial.map_mul, ← Polynomial.map_sub, modByMonic_eq_sub_mul_div,
      mul_comm]
  have h2 := congrArg degree h1
  rw [(he.map i).degree_mul, degree_map_eq_of_injective hi, degree_map_eq_of_injective hi] at h2
  have h3 := degree_modByMonic_lt f he
  rw [h2] at h3
  have h4 : b - (f /ₘ e).map i = 0 := by
    by_contra h4
    rw [degree_eq_natDegree h4] at h3
    exact h3.not_ge (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [h4, zero_mul] at h1
  exact (modByMonic_eq_zero_iff_dvd he).1 (Polynomial.map_injective i hi (h1.trans
    (Polynomial.map_zero i).symm))

/-- Coprime elements stay coprime when nilpotent elements are added. -/
theorem isCoprime_of_isNilpotent_sub {a b a' b' : R} (h : IsCoprime a b) (ha : IsNilpotent (a' - a))
    (hb : IsNilpotent (b' - b)) : IsCoprime a' b' := by
  obtain ⟨u, v, huv⟩ := h
  have hn : IsNilpotent (u * (a' - a) + v * (b' - b)) :=
    (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_left ha)
      ((Commute.all _ _).isNilpotent_mul_left hb)
  obtain ⟨w, hw⟩ := hn.isUnit_one_add
  refine ⟨(w⁻¹ : Rˣ) * u, (w⁻¹ : Rˣ) * v, ?_⟩
  have h1 : u * a' + v * b' = w := by
    rw [hw, ← huv]
    ring
  rw [mul_assoc, mul_assoc, ← mul_add, h1, Units.inv_mul]

variable {ι : Type*} [Fintype ι] {a : ι → R} {r : ι → ℕ} {e : ι → R[X]}

/-- **A monic polynomial that moved polynomials with one zero divide** is their product, if it has
the right degree. -/
theorem eq_prod_of_dvd (ha : Pairwise fun i j => IsUnit (a i - a j)) (he : ∀ i, (e i).Monic)
    (hr : ∀ i, (e i).natDegree = r i) (hn : ∀ i, IsNilpotent (e i - X ^ r i)) {f : R[X]}
    (hf : f.Monic) (hd : f.natDegree = ∑ i, r i) (h : ∀ i, e i ∣ f.comp (X - C (a i))) :
    f = ∏ i, (e i).comp (X + C (a i)) := by
  nontriviality R
  have hm : ∀ i, ((e i).comp (X + C (a i))).Monic := fun i => (he i).comp_X_add_C (a i)
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => hm i) hf
    (Fintype.prod_dvd_of_coprime (fun i j hij => ?_) fun i => (dvd_comp_X_sub_C_iff _ _ _).1 (h i))
    ?_
  · have h1 : ∀ i, IsNilpotent ((e i).comp (X + C (a i)) - (X - C (-a i)) ^ r i) := fun i => by
      have h2 := (hn i).map (compRingHom (X + C (a i)))
      rwa [coe_compRingHom_apply, sub_comp, X_pow_comp,
        show (X + C (a i)) ^ r i = (X - C (-a i)) ^ r i by rw [C_neg, sub_neg_eq_add]] at h2
    refine isCoprime_of_isNilpotent_sub (.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)) (h1 i) (h1 j)
    rw [neg_sub_neg]
    exact ha hij.symm
  · rw [natDegree_prod_of_monic _ _ fun i _ => hm i, hd]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [natDegree_comp_eq_of_mul_ne_zero (by
      rw [(he i).leadingCoeff, (monic_X_add_C _).leadingCoeff, one_pow, one_mul]
      exact one_ne_zero), natDegree_X_add_C, mul_one, hr]

end GromovWitten

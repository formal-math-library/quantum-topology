import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Chamber
import Canon.Published3.Cluster.PointedElement

/-!
# Expansions of elements in the torus of a quantum seed

An expansion with finitely many coefficients is that of a polynomial, and the pointed elements are
those with a pointed expansion.

## Main results

* `Published3.Links.PointedExpansions.isExpansion_iff`: expansions agree.
* `Published3.Links.PointedExpansions.isPointedExpansion_iff`,
  `Published3.Links.PointedExpansions.exists_isPointedExpansion_iff`: pointed expansions agree.
-/

noncomputable section

open Finset Matrix Canon.QuantumSeed
open scoped LaurentPolynomial
open Published3.Links.QuantumSeed (seedEquiv)

namespace Published3.Links.PointedExpansions

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F] (S : Canon.QuantumSeed v F ex) (m : ι → ℤ)

omit [Fintype ι] in
/-- A function with finitely many values that are not zero is the coefficient function of a
polynomial. -/
theorem exists_coeff_eq {R : Type*} [CommRing R] {P : (ex →₀ ℕ) → R} {s : Finset (ex →₀ ℕ)}
    (hs : ∀ n ∉ s, P n = 0) : ∃ Q : MvPolynomial ex R, ∀ n, Q.coeff n = P n := by
  classical
  refine ⟨∑ n ∈ s, MvPolynomial.monomial n (P n), fun n => ?_⟩
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sum_ite_eq', ite_eq_left_iff]
  exact fun h => (hs n h).symm

/-- **Expansions agree**: an expansion is that of a polynomial with the same coefficients. -/
theorem isExpansion_iff (P : (ex →₀ ℕ) → k) (f : F) :
    S.IsExpansion m P f ↔ ∃ Q : MvPolynomial ex k, (∀ n, Q.coeff n = P n) ∧
      f = Published3.QuantumSeed.expansion (seedEquiv S) m Q := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_coeff_eq hs
    refine ⟨Q, hQ, Eq.symm ((sum_subset (fun n hn => ?_) fun n _ hn => ?_).trans
      (sum_congr rfl fun n _ => by rw [hQ]; rfl))⟩
    · by_contra h
      exact MvPolynomial.mem_support_iff.1 hn ((hQ n).trans (hs n h))
    · rw [MvPolynomial.notMem_support_iff.1 hn, zero_smul]
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q.support, fun n hn => (hQ n).symm.trans (MvPolynomial.notMem_support_iff.1 hn),
      sum_congr rfl fun n _ => by rw [hQ]; rfl⟩

/-- **Pointed expansions agree**: the coefficients are integral Laurent polynomials, evaluated at
the unit of the seed. -/
theorem isPointedExpansion_iff (P : (ex →₀ ℕ) → ℤ[T;T⁻¹]) (f : F) :
    S.IsPointedExpansion m P f ↔ P 0 = 1 ∧ ∃ Q : MvPolynomial ex ℤ[T;T⁻¹], (∀ n, Q.coeff n = P n) ∧
      f = Published3.QuantumSeed.expansion (seedEquiv S) m
        (Q.map (LaurentPolynomial.eval₂ (Int.castRingHom k) v)) := by
  refine and_congr_right fun _ => ⟨fun ⟨s, hs, hf⟩ => ?_, fun ⟨Q, hQ, hf⟩ => ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_coeff_eq hs
    obtain ⟨Q', hQ', hf'⟩ := (isExpansion_iff S m
      (fun n => LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n)) f).1
        ⟨s, fun n hn => by simp [hs n hn], hf⟩
    refine ⟨Q, hQ, hf'.trans (congrArg _ (MvPolynomial.ext _ _ fun n => ?_))⟩
    rw [hQ', MvPolynomial.coeff_map, hQ]
  · refine ⟨Q.support, fun n hn => (hQ n).symm.trans (MvPolynomial.notMem_support_iff.1 hn),
      hf.trans ((sum_subset (fun n hn => ?_) fun n _ hn => ?_).trans
        (sum_congr rfl fun n _ => by rw [MvPolynomial.coeff_map, hQ]; rfl))⟩
    · exact MvPolynomial.support_map_subset _ _ hn
    · rw [MvPolynomial.notMem_support_iff.1 hn, zero_smul]

/-- The elements with a pointed expansion are the pointed elements, when the ground ring consists of
the Laurent polynomials in the unit of the seed. -/
theorem exists_isPointedExpansion_iff
    (h : Function.Surjective (LaurentPolynomial.eval₂ (Int.castRingHom k) v)) (f : F) :
    (∃ P, S.IsPointedExpansion m P f) ↔ Published3.QuantumSeed.IsPointedAt (seedEquiv S) m f := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨h0, Q, hQ, hf⟩ := (isPointedExpansion_iff S m P f).1 hP
    exact ⟨_, by rw [MvPolynomial.coeff_map, hQ, h0, map_one], hf⟩
  · rintro ⟨Q, h0, hf⟩
    choose r hr using h
    obtain ⟨Q', hQ'⟩ := exists_coeff_eq (P := fun n => if n = 0 then 1 else
      if n ∈ Q.support then r (Q.coeff n) else 0) (s := insert 0 Q.support) fun n hn => by
        rw [mem_insert, not_or] at hn
        rw [if_neg hn.1, if_neg hn.2]
    refine ⟨_, (isPointedExpansion_iff S m _ f).2 ⟨if_pos rfl, Q', hQ', hf.trans (congrArg _
      (MvPolynomial.ext _ _ fun n => ?_))⟩⟩
    rw [MvPolynomial.coeff_map, hQ']
    split_ifs with h1 h2
    · rw [h1, h0, map_one]
    · rw [hr]
    · rw [MvPolynomial.notMem_support_iff.1 h2, map_zero]

end Published3.Links.PointedExpansions

end

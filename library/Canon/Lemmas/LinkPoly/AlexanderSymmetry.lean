/-
The symmetrised Alexander polynomial of a link diagram is symmetric up to sign.
-/
import Canon.Lemmas.LinkPoly.ConwayParity

/-!
# Symmetry of the symmetrised Alexander polynomial

The exponents in the Conway polynomial of an oriented link diagram all have the same parity.  So the
symmetrised Alexander polynomial is symmetric or antisymmetric.

## Main results

* `LinkPoly.exists_invert_symmetrizedAlexander`.
-/

open LaurentPolynomial

namespace LinkPoly

variable {D : Diagram.PD} {o : D.Orientation}

/-- The exponents in the Conway polynomial all have the same parity. -/
theorem neg_one_pow_eq_of_coeff_conway_ne_zero {k k' : ℕ} (hk : (conway D o).coeff k ≠ 0)
    (hk' : (conway D o).coeff k' ≠ 0) : (-1 : ℤˣ) ^ k = (-1) ^ k' := by
  have key : ∀ {j : ℕ}, (conway D o).coeff j ≠ 0 →
      ∃ S : Finset D.Crossing, S.card = j ∧ conway.Contributes D o S := fun {j} hj => by
    rw [coeff_conway, conway.coeff] at hj
    obtain ⟨S, hS, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨S, hS.1.2, hS.2⟩
  obtain ⟨S, rfl, hS⟩ := key hk
  obtain ⟨S', rfl, hS'⟩ := key hk'
  rcases Nat.eq_zero_or_pos D.numCrossings with hn | hn
  · have : IsEmpty D.Crossing := ⟨fun c => (hn ▸ c.pos).false⟩
    rw [Subsingleton.elim S S']
  · unfold conway.Contributes at hS hS'
    rw [dif_pos hn] at hS hS'
    exact conway.neg_one_pow_card_eq o (conway.out_start D o hn) (conway.out_start D o hn) hS.2
      hS'.2

/-- **The symmetrised Alexander polynomial** of a link diagram is symmetric or antisymmetric. -/
theorem exists_invert_symmetrizedAlexander (D : Diagram.PD) (o : D.Orientation) :
    ∃ ε : ℤˣ, invert (symmetrizedAlexander D o) = (ε : ℤ) • symmetrizedAlexander D o := by
  by_cases h : ∃ k, (conway D o).coeff k ≠ 0
  · obtain ⟨k₀, hk₀⟩ := h
    refine ⟨(-1) ^ k₀, ?_⟩
    unfold symmetrizedAlexander
    rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (conway D o).coeff k = 0
    · rw [hk, zero_smul, map_zero, smul_zero]
    · rw [map_zsmul, map_pow, map_sub, invert_T, invert_T, neg_neg, ← neg_sub (T 1) (T (-1)),
        neg_pow, ← neg_one_pow_eq_of_coeff_conway_ne_zero hk hk₀, smul_comm]
      congr 1
      rw [zsmul_eq_mul]
      push_cast
      rfl
  · push Not at h
    have h0 : conway D o = 0 := Polynomial.ext h
    exact ⟨1, by simp [symmetrizedAlexander, h0]⟩

end LinkPoly

/-
The second bound of a pair of parameters, and the transposition of a pair.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Galois

/-!
# The second bound

If `q ^ 2` is a primitive root of unity of order `l`, `r` satisfies the relation of a bound on
the columns and the loop value is not zero, then `-r⁻¹` satisfies the relation of a bound on the
rows: the two exponents add up to `l`. Replacing `q` by `-q⁻¹` keeps `q - q⁻¹` and exchanges the
two bounds.

* `TubaWenzl.exists_second_bound`: the bound on the rows.
* `TubaWenzl.Bound.negInv`: a bound under `(q, r) ↦ (-q⁻¹, -r⁻¹)`.
* `TubaWenzl.isFusionParameter_transpose`: the transposed parameter pair.
-/

namespace TubaWenzl

/-- A bound is kept when `q` and `r` are replaced by their negated inverses. -/
theorem Bound.negInv {o : Bool} {l N : ℕ} {q r : ℂ} (h : Bound o l N q r) :
    Bound o l N (-q⁻¹) (-r⁻¹) := by
  cases o
  · exact ⟨h.1, by rw [h.2, (odd_two_mul_add_one N).neg_pow, inv_pow, inv_neg]⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, ?_⟩
    rcases Nat.even_or_odd N with hN | hN
    · have hodd : Odd (N - 1) := Nat.Even.sub_odd (by omega) hN odd_one
      rcases h3 with rfl | ⟨h4, -⟩
      · exact Or.inl (by rw [hodd.neg_pow, inv_pow])
      · exact absurd hN (Nat.not_even_iff_odd.2 h4)
    · have heven : Even (N - 1) := Nat.Odd.sub_odd hN odd_one
      rcases h3 with rfl | ⟨-, rfl⟩
      · exact Or.inr ⟨hN, by rw [heven.neg_pow, inv_pow]⟩
      · exact Or.inl (by rw [heven.neg_pow, inv_pow, inv_neg, neg_neg])

/-- The order of `(-q⁻¹) ^ 2` is that of `q ^ 2`. -/
theorem isPrimitiveRoot_neg_inv_sq {l : ℕ} {q : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l) :
    IsPrimitiveRoot ((-q⁻¹) ^ 2) l := by
  rw [neg_sq, inv_pow]
  exact hl.inv

/-- **The second bound.** If `r` satisfies the relation of a bound and the loop value is not zero,
`-r⁻¹` satisfies that of a bound of positive rank. -/
theorem exists_second_bound {o : Bool} {l N : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (hd : (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0) (h : Bound o l N q r) :
    ∃ (o' : Bool) (M : ℕ), 0 < M ∧ Bound o' l M q (-r⁻¹) ∧
      IsFusionParameter (labelSet o o' N M) q r := by
  obtain ⟨he, hel, hr, -⟩ := h.eq_pow
  suffices ∃ (o' : Bool) (M : ℕ), 0 < M ∧ Bound o' l M q (-r⁻¹) by
    obtain ⟨o', M, hM, hb⟩ := this
    exact ⟨o', M, hM, hb,
      isFusionParameter_iff.2 ⟨l, N, M, o, o', hl, hd, rfl, h, hb⟩⟩
  set e := exponent o N
  set f := l - e with hf
  have hs : (q ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; exact hl.pow_eq_one
  have hfe : q ^ e * q ^ f = q ^ l := by rw [← pow_add, Nat.add_sub_cancel' hel.le]
  have hinv : ∀ a : ℂ, r = a * q ^ e → a ^ 2 = 1 → -r⁻¹ = -(a * q ^ l) * q ^ f := by
    intro a ha ha2
    rw [neg_mul, neg_inj, inv_eq_of_mul_eq_one_right]
    calc r * (a * q ^ l * q ^ f) = a ^ 2 * (q ^ l * (q ^ e * q ^ f)) := by rw [ha]; ring
      _ = 1 := by rw [hfe, ha2, ← sq, hs, one_mul]
  have hr' : -r⁻¹ = q ^ f ∨ -r⁻¹ = -q ^ f := by
    have hl2 : q ^ l = 1 ∨ q ^ l = -1 := sq_eq_one_iff.1 hs
    rcases hr with hr | hr
    · rw [hinv 1 (by rw [hr, one_mul]) (one_pow 2)]
      rcases hl2 with h2 | h2 <;> simp [h2]
    · rw [hinv (-1) (by rw [hr, neg_one_mul]) (by norm_num)]
      rcases hl2 with h2 | h2 <;> simp [h2]
  rcases hr' with hr' | hr'
  · exact ⟨true, f + 1, Nat.succ_pos f, by omega, by omega, Or.inl (by simpa using hr')⟩
  · rcases Nat.even_or_odd f with hev | ⟨j, hj⟩
    · exact ⟨true, f + 1, Nat.succ_pos f, by omega, by omega,
        Or.inr ⟨hev.add_one, by simpa using hr'⟩⟩
    · have hb : SymplecticBound l j q (-r⁻¹) := ⟨by omega, by rw [hr', hj]⟩
      exact ⟨false, j, pos_of_symplecticBound hl hd (Or.inr hb), hb⟩

/-- Transposed parameter pairs: `q ↦ -q⁻¹` exchanges the bounds on columns and rows. -/
theorem isFusionParameter_transpose {o o' : Bool} {l N M : ℕ} {q r : ℂ}
    (hl : IsPrimitiveRoot (q ^ 2) l) (hd : (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0)
    (h : Bound o l N q r) (h' : Bound o' l M q (-r⁻¹)) :
    Bound o' l M (-q⁻¹) r ∧ Bound o l N (-q⁻¹) (-r⁻¹) ∧
      IsFusionParameter (labelSet o' o M N) (-q⁻¹) r := by
  have hb : Bound o' l M (-q⁻¹) r := by simpa [inv_neg] using h'.negInv
  refine ⟨hb, h.negInv, isFusionParameter_iff.2
    ⟨l, M, N, o', o, isPrimitiveRoot_neg_inv_sq hl, ?_, rfl, hb, h.negInv⟩⟩
  rwa [inv_neg, inv_inv, sub_neg_eq_add, neg_add_eq_sub]

end TubaWenzl

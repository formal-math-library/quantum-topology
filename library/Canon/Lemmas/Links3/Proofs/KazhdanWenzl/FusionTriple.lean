/-
The fusion triples of a set of Young diagrams and the official parameter pairs.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Fusion

/-!
# Fusion triples

The proofs about braided fusion categories of orthogonal and symplectic type use triples
`(q, r, γ)`.  Such a triple consists of an official parameter pair `TubaWenzl.IsFusionParameter`, of
the set of labels, up to a common change of sign of `q` and `r`, and of a number `γ` which is `1` or
`i`.

## Main results

* `Published3.Links.FusionTriple.isFusionTriple_iff`: this description of the triples.
-/

namespace Published3.Links.FusionTriple

open TubaWenzl

/-- In a parameter pair `q` is a root of unity other than `1` and `-1`, and `r` is a power of `q` up
to sign. -/
theorem isOfFinOrder_and_exists_pow {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) :
    IsOfFinOrder q ∧ q ≠ 1 ∧ q ≠ -1 ∧ ∃ n : ℕ, r = q ^ n ∨ r = -q ^ n := by
  obtain ⟨l, N, M, hl, -, h⟩ := h
  have hr : 1 < l ∧ ∃ n : ℕ, r = q ^ n ∨ r = -q ^ n := by
    have ho : OrthogonalBound l N q r → 1 < l ∧ ∃ n : ℕ, r = q ^ n ∨ r = -q ^ n :=
      fun h => ⟨h.1.trans_le h.2.1, N - 1, h.2.2.imp_right And.right⟩
    have hs : SymplecticBound l N q r → 1 < l ∧ ∃ n : ℕ, r = q ^ n ∨ r = -q ^ n :=
      fun h => ⟨by have := h.1; omega, 2 * N + 1, Or.inr h.2⟩
    obtain h | h | h | h := h
    exacts [ho h.2.1, ho h.2.1, hs h.2.1, hs h.2.1]
  have h1 : q ^ 2 ≠ 1 := hl.ne_one hr.1
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨2 * l, by omega, by rw [pow_mul, hl.pow_eq_one]⟩, ?_, ?_,
    hr.2⟩
  · rintro rfl
    exact h1 (one_pow 2)
  · rintro rfl
    exact h1 neg_one_sq

/-- **The fusion triples are the official parameter pairs** with a number `γ` which is `1` or `i`,
up to a common change of sign of `q` and `r`. -/
theorem isFusionTriple_iff (S : Set YoungDiagram) (q r γ : ℂ) :
    IsFusionTriple S q r γ ↔ (γ = 1 ∨ γ = Complex.I) ∧
      (IsFusionParameter S q r ∨ IsFusionParameter S (-q) (-r)) := by
  refine ⟨fun h => ⟨h.1, h.2.2.2.2.2⟩, fun ⟨hγ, h⟩ => ⟨hγ, ?_⟩⟩
  suffices hq : IsOfFinOrder q ∧ q ≠ 1 ∧ q ≠ -1 ∧ ∃ n : ℕ, r = q ^ n ∨ r = -q ^ n by
    obtain ⟨h1, h2, h3, n, hn⟩ := hq
    exact ⟨h1, h2, h3, ⟨n, by simpa only [zpow_natCast] using hn⟩, h⟩
  obtain h | h := h
  · exact isOfFinOrder_and_exists_pow h
  · obtain ⟨h1, h2, h3, n, hn⟩ := isOfFinOrder_and_exists_pow h
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h1
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨2 * m, by omega, ?_⟩, fun h => h3 (by rw [h]),
      fun h => h2 (by rw [h, neg_neg]), n, ?_⟩
    · rw [← (even_two_mul m).neg_pow, pow_mul', h1, one_pow]
    · rw [neg_eq_iff_eq_neg, neg_inj] at hn
      obtain he | ho := n.even_or_odd
      · rw [he.neg_pow] at hn
        exact hn.symm
      · rwa [ho.neg_pow, neg_neg] at hn

end Published3.Links.FusionTriple

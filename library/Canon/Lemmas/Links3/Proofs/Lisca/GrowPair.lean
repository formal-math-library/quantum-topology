import Canon.Lemmas.Links3.Proofs.Lisca.LinearLattice
import Canon.Published3.Lisca.DualStrings

/-!
# Grown pairs of strings are dual strings

The proof that slice two-bridge knots are ribbon grows pairs of strings from `([2], [2])`: one
string gets a further `2`, and the entry next to it in the other string is increased by one. These
are the pairs of dual strings.

## Main results

* `Published3.Links.LiscaGrowPair.growPair_iff`: the pairs of strings.
* `Published3.Links.LiscaGrowPair.excess_eq`: the excess of a string over three.
-/

namespace Published3.Links.LiscaGrowPair

open Knot.SliceRibbon

/-- The excess of a string over three is the same number. -/
theorem excess_eq (a : List ℤ) : Lisca.excess a = Published3.Lisca.stringExcess a :=
  rfl

/-- A string of integers that are at least two is determined by the numerator and the denominator of
its continued fraction. -/
private theorem eq_of_ncfPair_eq {a b : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) (hb : ∀ x ∈ b, 2 ≤ x)
    (h : Lisca.ncfPair a = Lisca.ncfPair b) : a = b := by
  induction a generalizing b with
  | nil =>
    by_contra hne
    have := (Lisca.ncfPair_lt hb).2.2 (Ne.symm hne)
    rw [← h] at this
    exact lt_irrefl _ this
  | cons x a ih =>
    cases b with
    | nil =>
      have := (Lisca.ncfPair_lt ha).2.2 (List.cons_ne_nil x a)
      rw [h] at this
      exact absurd this (lt_irrefl _)
    | cons y b =>
      rw [List.forall_mem_cons] at ha hb
      have h1 := Lisca.ncfPair_lt ha.2
      have h2 := Lisca.ncfPair_lt hb.2
      rw [Lisca.ncfPair_cons, Lisca.ncfPair_cons, Prod.ext_iff] at h
      simp only at h
      obtain ⟨h3, h4⟩ := h
      rw [h4] at h1 h3
      obtain rfl : x = y := by nlinarith
      rw [ih ha.2 hb.2 (Prod.ext h4 (by linarith))]

/-- The pair of a string whose continued fraction is a reduced fraction. -/
private theorem ncfPair_eq_of_eq_div {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {p q : ℕ} (hp : p ≠ 0)
    (hq : 0 < q) (hpq : p.Coprime q) (h : Published3.Lisca.negContFrac a = (p : ℤ) / (q : ℤ)) :
    Lisca.ncfPair a = ((p : ℤ), (q : ℤ)) := by
  have hne : a ≠ [] := by
    rintro rfl
    rw [show Published3.Lisca.negContFrac [] = 0 from div_zero _, eq_comm, div_eq_zero_iff] at h
    norm_cast at h
    omega
  have hc : Nat.Coprime (p : ℤ).natAbs (q : ℤ).natAbs := by simpa using hpq
  rw [LiscaLattice.ncfPair_eq hne ha, h, Rat.num_div_eq_of_coprime (by exact_mod_cast hq) hc,
    Rat.den_div_eq_of_coprime (by exact_mod_cast hq) hc]

/-- **The pairs of strings** that are grown from two twos are the pairs of dual strings. -/
theorem growPair_iff {a b : List ℤ} : Lisca.GrowPair a b ↔ Published3.Lisca.IsDualPair a b := by
  constructor
  · intro h
    have ha := LiscaLattice.ncfPair_eq h.ne_nil.1 h.two_le.1
    have hb := LiscaLattice.ncfPair_eq h.ne_nil.2 h.two_le.2
    have hlt := Lisca.ncfPair_lt h.two_le.1
    have hpos := hlt.2.2 h.ne_nil.1
    rw [h.ncfPair_eq, ha, Prod.ext_iff] at hb
    rw [ha] at hlt hpos
    refine ⟨h.two_le.1, h.two_le.2, _, _, hpos, hlt.2.1, Rat.isCoprime_num_den _,
      (Rat.num_div_den _).symm, ?_⟩
    obtain ⟨h1, h2⟩ := hb
    simp only at h1 h2 ⊢
    rw [← Int.cast_sub, h2, h1]
    exact (Rat.num_div_den _).symm
  · rintro ⟨ha, hb, p, q, hq, hpq, hcop, h1, h2⟩
    lift q to ℕ using by omega
    lift p to ℕ using by omega
    have hlt : q < p := by exact_mod_cast hpq
    have hc : p.Coprime q := Nat.isCoprime_iff_coprime.1 hcop
    obtain ⟨X, Y, h, hX, hY⟩ := Lisca.exists_growPair_of_coprime (by omega) hlt hc
    rw [← ncfPair_eq_of_eq_div ha (by omega) (by omega) hc h1] at hX
    rw [← ncfPair_eq_of_eq_div hb (by omega) (by omega)
      ((Nat.coprime_self_sub_right hlt.le).2 hc) (by rw [h2, Nat.cast_sub hlt.le]; push_cast; rfl)]
      at hY
    rwa [eq_of_ncfPair_eq ha h.two_le.1 hX.symm, eq_of_ncfPair_eq hb h.two_le.2 hY.symm]

end Published3.Links.LiscaGrowPair

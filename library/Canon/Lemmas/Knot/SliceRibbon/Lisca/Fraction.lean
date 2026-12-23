/-
The continued fractions of the strings of Lisca.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Chain
import Canon.Lemmas.Knot.SliceRibbon.Lisca.GrowPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Continued fractions of the strings of the shapes

A reversed string has the numerator of the string and a denominator inverse to its one modulo the
numerator, so it gives a ribbon pair when the string does.  The strings `X̅ 2 Y` of grown pairs
`(X, Y)` give the pairs `(m², m k + 1)`, and the five further families of strings give the other
constructors, after `q ↦ p - q` for some.

## Main results

* `Knot.SliceRibbon.Lisca.ncfPair_lt`: the bounds `0 < q < p`.
* `Knot.SliceRibbon.Lisca.exists_isRibbonPair_reverse`: reversal keeps ribbon pairs.
* `Knot.SliceRibbon.Lisca.GrowPair.exists_isRibbonPair`: the strings of a single column.
* `Knot.SliceRibbon.Lisca.exists_growPair_of_coprime`: `p / q` and `p / (p - q)` have grown
  strings, whose excesses over three add up to `-2`.
-/

namespace Knot.SliceRibbon.Lisca

/-- Twos in front of a string. -/
theorem ncfPair_replicate_append (t : ℕ) (l : List ℤ) :
    ncfPair (List.replicate t 2 ++ l) = ((t + 1) * (ncfPair l).1 - t * (ncfPair l).2,
      t * (ncfPair l).1 - (t - 1) * (ncfPair l).2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, ncfPair_cons, ih]
    push_cast
    refine Prod.ext ?_ ?_ <;> ring

/-- A string of twos. -/
theorem ncfPair_replicate (t : ℕ) : ncfPair (List.replicate t 2) = ((t : ℤ) + 1, (t : ℤ)) := by
  have := ncfPair_replicate_append t []
  simpa using this

/-- Two entries after a string. -/
theorem ncfPair_append_pair (l : List ℤ) (a b : ℤ) : ncfPair (l ++ [a, b]) =
    (b * (ncfPair (l ++ [a])).1 - (ncfPair l).1, b * (ncfPair (l ++ [a])).2 - (ncfPair l).2) := by
  induction l with
  | nil => exact Prod.ext (by simp; ring) (by simp)
  | cons x l ih =>
    simp only [List.cons_append, ncfPair_cons, ih]
    refine Prod.ext ?_ ?_ <;> ring

/-- An entry after a string, and the reversed string: the pair of the string without its last
entry gives the denominator of the reversed string. -/
theorem exists_ncfPair_concat (l : List ℤ) : ∃ p' q', p' * (ncfPair l).2 - (ncfPair l).1 * q' = 1 ∧
    ncfPair l.reverse = ((ncfPair l).1, p') ∧
    (∀ b, ncfPair (l ++ [b]) = (b * (ncfPair l).1 - p', b * (ncfPair l).2 - q')) ∧
    ∀ b, ncfPair (l.reverse ++ [b]) =
      (b * (ncfPair l).1 - (ncfPair l).2, b * p' - q') := by
  induction l with
  | nil => exact ⟨0, -1, by simp, by simp, fun b => by simp, fun b => by simp⟩
  | cons a l ih =>
    obtain ⟨p', q', hd, hr, hc, hrc⟩ := ih
    refine ⟨a * p' - q', p', ?_, ?_, fun b => ?_, fun b => ?_⟩
    · rw [ncfPair_cons]; linear_combination hd
    · rw [List.reverse_cons, hrc, ncfPair_cons]
    · rw [List.cons_append, ncfPair_cons, hc, ncfPair_cons]
      refine Prod.ext ?_ ?_ <;> ring
    · rw [List.reverse_cons, List.append_assoc, List.singleton_append, ncfPair_append_pair, hrc,
        hr, ncfPair_cons]

/-- A string with entries at least two has `0 ≤ q < p`, and `0 < q` unless it is empty. -/
theorem ncfPair_lt {l : List ℤ} (h : ∀ x ∈ l, 2 ≤ x) :
    0 ≤ (ncfPair l).2 ∧ (ncfPair l).2 < (ncfPair l).1 ∧ (l ≠ [] → 0 < (ncfPair l).2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h0, h1, -⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    simp only [ncfPair_cons]
    exact ⟨by linarith, by nlinarith, fun _ => by linarith⟩

/-- Reversal keeps ribbon pairs. -/
theorem exists_isRibbonPair_reverse {l : List ℤ} (h2 : ∀ x ∈ l, 2 ≤ x)
    (h : ∃ p q : ℕ, ncfPair l = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q) :
    ∃ p q : ℕ, ncfPair l.reverse = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  obtain ⟨p, q, hl, hR⟩ := h
  obtain ⟨p', q', hd, hr, -, -⟩ := exists_ncfPair_concat l
  rcases eq_or_ne l [] with rfl | hne
  · exact ⟨p, q, by simpa using hl, hR⟩
  obtain ⟨h0, h1, hpos⟩ := ncfPair_lt (l := l.reverse) fun x hx => h2 x (List.mem_reverse.1 hx)
  have hpos := hpos (by simpa using hne)
  rw [hl] at hr hd
  rw [hr] at h0 h1 hpos
  lift p' to ℕ using h0 with r
  refine ⟨p, r, hr, .inv hR (by exact_mod_cast hpos) (by exact_mod_cast h1) ?_⟩
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  exact ⟨-q', by push_cast; linear_combination -hd⟩

/-- One more at the last entry. -/
theorem bumpLast_concat (l : List ℤ) (a : ℤ) : bumpLast (l ++ [a]) = l ++ [a + 1] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => simpa [bumpLast] using ih

/-- One more at the last entry adds the pair of the string without it. -/
theorem ncfPair_bump_last (l : List ℤ) (a : ℤ) : ncfPair (l ++ [a + 1]) =
    ((ncfPair (l ++ [a])).1 + (ncfPair l).1, (ncfPair (l ++ [a])).2 + (ncfPair l).2) := by
  obtain ⟨p', q', -, -, hc, -⟩ := exists_ncfPair_concat l
  rw [hc, hc]
  refine Prod.ext ?_ ?_ <;> ring

/-- The pair of the string `X̅ 2 Y` of a grown pair, with the one of the string extended. -/
theorem GrowPair.exists_ncfPair {X Y : List ℤ} (h : GrowPair X Y) :
    ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ Nat.Coprime k j ∧
      ncfPair (X.reverse ++ 2 :: Y) = (((k : ℤ) + j) ^ 2, ((k : ℤ) + j) * k + 1) ∧
      ∀ b, ncfPair (X.reverse ++ 2 :: Y ++ [b]) =
        (b * ((k : ℤ) + j) ^ 2 - (((k : ℤ) + j) * j + 1),
          b * (((k : ℤ) + j) * k + 1) - ((k : ℤ) * j + 1)) := by
  refine GrowPair.far_induction (motive := fun X Y => ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ Nat.Coprime k j ∧
    ncfPair (X.reverse ++ 2 :: Y) = (((k : ℤ) + j) ^ 2, ((k : ℤ) + j) * k + 1) ∧
      ∀ b, ncfPair (X.reverse ++ 2 :: Y ++ [b]) =
        (b * ((k : ℤ) + j) ^ 2 - (((k : ℤ) + j) * j + 1),
          b * (((k : ℤ) + j) * k + 1) - ((k : ℤ) * j + 1))) ?_ (fun {X Y} hp ih => ?_)
    (fun {X Y} hp ih => ?_) h
  · refine ⟨1, 1, one_pos, one_pos, Nat.coprime_one_left 1, by simp, fun b => ?_⟩
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  · obtain ⟨k, j, hk, hj, hc, hS, hb⟩ := ih
    obtain ⟨L, a, rfl⟩ := (List.eq_nil_or_concat Y).resolve_left hp.ne_nil.2
    rw [List.concat_eq_append] at hS hb ⊢
    have hL : ncfPair (X.reverse ++ 2 :: L) =
        (((k : ℤ) + j) * j + 1, (k : ℤ) * j + 1) := by
      have h0 := hb 0
      rw [show X.reverse ++ 2 :: (L ++ [a]) ++ [(0 : ℤ)] = (X.reverse ++ 2 :: L) ++ [a, 0] by simp,
        ncfPair_append_pair] at h0
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h0
      simp only [zero_mul, zero_sub] at e1 e2
      exact Prod.ext (by linear_combination -e1) (by linear_combination -e2)
    refine ⟨k + j, j, by omega, hj, by simpa using hc, ?_, fun b => ?_⟩
    · have e : (X ++ [(2 : ℤ)]).reverse ++ 2 :: bumpLast (L ++ [a]) =
          2 :: ((X.reverse ++ 2 :: L) ++ [a + 1]) := by simp [bumpLast_concat]
      rw [e, ncfPair_cons, ncfPair_bump_last, show (X.reverse ++ 2 :: L) ++ [a] =
          X.reverse ++ 2 :: (L ++ [a]) by simp, hS, hL]
      push_cast
      refine Prod.ext ?_ ?_ <;> ring
    · have e : (X ++ [(2 : ℤ)]).reverse ++ 2 :: bumpLast (L ++ [a]) ++ [b] =
          2 :: ((X.reverse ++ 2 :: L) ++ [a + 1, b]) := by simp [bumpLast_concat]
      rw [e, ncfPair_cons, ncfPair_append_pair, ncfPair_bump_last,
        show (X.reverse ++ 2 :: L) ++ [a] = X.reverse ++ 2 :: (L ++ [a]) by simp, hS, hL]
      push_cast
      refine Prod.ext ?_ ?_ <;> ring
  · obtain ⟨k, j, hk, hj, hc, hS, hb⟩ := ih
    obtain ⟨L, a, rfl⟩ := (List.eq_nil_or_concat X).resolve_left hp.ne_nil.1
    rw [List.concat_eq_append] at hS hb ⊢
    simp only [bumpLast_concat, List.reverse_append, List.reverse_singleton,
      List.nil_append, List.cons_append, ncfPair_cons] at hS hb ⊢
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hS
    refine ⟨k, k + j, hk, by omega, by simpa using hc, ?_, fun b => ?_⟩
    · have h1 := hb 2
      obtain ⟨f1, f2⟩ := Prod.ext_iff.1 h1
      have happ : L.reverse ++ 2 :: (Y ++ [(2 : ℤ)]) = L.reverse ++ 2 :: Y ++ [2] := by simp
      simp only [happ] at e1 e2 f1 f2 ⊢
      push_cast
      refine Prod.ext ?_ ?_
      · linear_combination f1 + f2
      · linear_combination f2
    · obtain ⟨f1, f2⟩ := Prod.ext_iff.1 (hb 2)
      have happ : L.reverse ++ 2 :: (Y ++ [(2 : ℤ)]) ++ [b] =
          (L.reverse ++ 2 :: Y) ++ [2, b] := by simp
      rw [happ, ncfPair_append_pair]
      push_cast at e1 e2 f1 f2 ⊢
      refine Prod.ext ?_ ?_
      · linear_combination b * f1 + b * f2 - e1 - e2
      · linear_combination b * f2 - e2

/-- The string `X̅ 2 Y` of a grown pair gives a ribbon pair. -/
theorem GrowPair.exists_isRibbonPair {X Y : List ℤ} (h : GrowPair X Y) :
    ∃ p q : ℕ, ncfPair (X.reverse ++ 2 :: Y) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  obtain ⟨k, j, hk, hj, hc, hS, -⟩ := h.exists_ncfPair
  exact ⟨(k + j) ^ 2, (k + j) * k + 1, by rw [hS]; push_cast; rfl,
    .succ hk (by omega) (by simpa using hc.symm)⟩

/-- A bound for the denominators of the families. -/
private theorem mul_succ_lt_sq {d m : ℕ} (h : d < m) : d * (m + 1) < m ^ 2 := by
  nlinarith

/-- The string `(2ᵗ, 3, s + 2, t + 2, 3, 2ˢ)`. -/
theorem exists_isRibbonPair_one (t s : ℕ) : ∃ p q : ℕ,
    ncfPair (List.replicate t 2 ++ 3 :: ((s : ℤ) + 2) :: ((t : ℤ) + 2) :: 3 ::
      List.replicate s 2) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  have hm : 1 ≤ 2 * s * t + 3 * s + 3 * t + 4 := by omega
  have hlt : (2 * s + 3) * (2 * s * t + 3 * s + 3 * t + 4 - 1) <
      (2 * s * t + 3 * s + 3 * t + 4) ^ 2 := by
    rw [show 2 * s * t + 3 * s + 3 * t + 4 - 1 = 2 * s * t + 3 * s + 3 * t + 3 by omega]
    nlinarith
  refine ⟨_, _, ?_, .compl (.sub_dvd (d := 2 * s + 3) (by omega)
    ⟨2 * t + 3, by ring⟩ hlt)⟩
  rw [Nat.cast_sub hlt.le]
  push_cast [Nat.cast_sub hm]
  simp only [ncfPair_replicate_append, ncfPair_cons, ncfPair_replicate]
  refine Prod.ext ?_ ?_ <;> ring

/-- The string `(2ᵗ, s + 3, 2, t + 2, 3, 2ˢ)`. -/
theorem exists_isRibbonPair_two (t s : ℕ) : ∃ p q : ℕ,
    ncfPair (List.replicate t 2 ++ ((s : ℤ) + 3) :: 2 :: ((t : ℤ) + 2) :: 3 ::
      List.replicate s 2) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  have hm : 1 ≤ 2 * s * t + 2 * s + 3 * t + 4 := by omega
  have hlt : (2 * s + 3) * (2 * s * t + 2 * s + 3 * t + 4 - 1) <
      (2 * s * t + 2 * s + 3 * t + 4) ^ 2 := by
    rw [show 2 * s * t + 2 * s + 3 * t + 4 - 1 = 2 * s * t + 2 * s + 3 * t + 3 by omega]
    nlinarith
  have hm1 : 2 * s * t + 2 * s + 3 * t + 4 - 1 = (2 * s + 3) * (t + 1) := by
    rw [show 2 * s * t + 2 * s + 3 * t + 4 = (2 * s + 3) * (t + 1) + 1 by ring, Nat.add_sub_cancel]
  refine ⟨_, _, ?_, .compl (.sub_odd (d := 2 * s + 3) (by omega) ⟨s + 1, by ring⟩ ⟨t + 1, hm1⟩
    hlt)⟩
  rw [Nat.cast_sub hlt.le]
  push_cast [Nat.cast_sub hm]
  simp only [ncfPair_replicate_append, ncfPair_cons, ncfPair_replicate]
  refine Prod.ext ?_ ?_ <;> ring

/-- The string `(t + 2, s + 2, 3, 2ᵗ, 4, 2ˢ)`. -/
theorem exists_isRibbonPair_three (t s : ℕ) : ∃ p q : ℕ,
    ncfPair (((t : ℤ) + 2) :: ((s : ℤ) + 2) :: 3 :: (List.replicate t 2 ++ 4 ::
      List.replicate s 2)) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  refine ⟨_, _, ?_, .add_odd (m := 2 * s * t + 4 * s + 3 * t + 5) (d := 2 * s + 3) (by omega)
    ⟨s + 1, by ring⟩ ⟨t + 2, by ring⟩ (mul_succ_lt_sq (by nlinarith))⟩
  push_cast
  simp only [ncfPair_replicate_append, ncfPair_cons, ncfPair_replicate]
  refine Prod.ext ?_ ?_ <;> ring

/-- The string `(t + 2, 2, s + 3, 2ᵗ, 4, 2ˢ)`. -/
theorem exists_isRibbonPair_four (t s : ℕ) : ∃ p q : ℕ,
    ncfPair (((t : ℤ) + 2) :: 2 :: ((s : ℤ) + 3) :: (List.replicate t 2 ++ 4 ::
      List.replicate s 2)) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  have hm : 2 * (2 * s * t + 3 * s + 3 * t + 5) - 1 = (2 * s + 3) * (2 * t + 3) := by
    rw [show 2 * (2 * s * t + 3 * s + 3 * t + 5) = (2 * s + 3) * (2 * t + 3) + 1 by ring,
      Nat.add_sub_cancel]
  refine ⟨_, _, ?_, .add_dvd (m := 2 * s * t + 3 * s + 3 * t + 5) (d := 2 * s + 3) (by omega)
    ⟨2 * t + 3, hm⟩ (mul_succ_lt_sq (by nlinarith))⟩
  push_cast
  simp only [ncfPair_replicate_append, ncfPair_cons, ncfPair_replicate]
  refine Prod.ext ?_ ?_ <;> ring

/-- The string `(2ˢ, 3, 2ᵗ, 3, s + 3, 2, t + 3)`. -/
theorem exists_isRibbonPair_five (t s : ℕ) : ∃ p q : ℕ,
    ncfPair (List.replicate s 2 ++ 3 :: (List.replicate t 2 ++ 3 ::
      [((s : ℤ) + 3), 2, ((t : ℤ) + 3)])) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  have hlt : (2 * t + 5) * (2 * s * t + 4 * t + 5 * s + 9 + 1) <
      (2 * s * t + 4 * t + 5 * s + 9) ^ 2 := mul_succ_lt_sq (by nlinarith)
  refine ⟨_, _, ?_, .compl (.add_odd (d := 2 * t + 5) (by omega) ⟨t + 2, by ring⟩
    ⟨s + 2, by ring⟩ hlt)⟩
  rw [Nat.cast_sub hlt.le]
  push_cast
  simp only [ncfPair_replicate_append, ncfPair_cons, ncfPair_nil]
  refine Prod.ext ?_ ?_ <;> ring

/-- The strings of a grown pair have the numerators of `p / q` and `p / (p - q)`. -/
theorem GrowPair.ncfPair_eq {X Y : List ℤ} (h : GrowPair X Y) :
    ncfPair Y = ((ncfPair X).1, (ncfPair X).1 - (ncfPair X).2) := by
  induction h with
  | base => rfl
  | left _ ih =>
    simp only [ncfPair_cons, Prod.ext_iff] at ih ⊢
    exact ⟨by linear_combination ih.1 + ih.2, by linear_combination ih.2⟩
  | right _ ih =>
    simp only [ncfPair_cons, Prod.ext_iff] at ih ⊢
    exact ⟨by linear_combination 2 * ih.1 - ih.2, by linear_combination ih.1⟩

/-- Every reduced fraction `p / q > 1` has a string in a grown pair; the partner is one of
`p / (p - q)`. -/
theorem exists_growPair_of_coprime {p q : ℕ} (h0 : 0 < q) (hlt : q < p) (hc : Nat.Coprime p q) :
    ∃ X Y, GrowPair X Y ∧ ncfPair X = ((p : ℤ), (q : ℤ)) ∧
      ncfPair Y = ((p : ℤ), ((p - q : ℕ) : ℤ)) := by
  suffices hs : ∃ X Y, GrowPair X Y ∧ ncfPair X = ((p : ℤ), (q : ℤ)) by
    obtain ⟨X, Y, h, hX⟩ := hs
    exact ⟨X, Y, h, hX, by rw [h.ncfPair_eq, hX, Nat.cast_sub hlt.le]⟩
  induction p using Nat.strong_induction_on generalizing q with
  | _ p ih =>
    rcases lt_trichotomy (2 * q) p with hl | he | hg
    · have hc' : Nat.Coprime (p - q) (p - q - q) := by
        rw [Nat.coprime_self_sub_right (by omega), Nat.coprime_sub_self_left hlt.le]
        exact hc
      obtain ⟨X, Y, h, hX⟩ := ih (p - q) (by omega) (q := p - q - q) (by omega) (by omega) hc'
      obtain ⟨b, Y', rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil.2
      refine ⟨_, _, (h.left).symm, ?_⟩
      rw [h.left.ncfPair_eq, ncfPair_cons, hX]
      push_cast [Nat.cast_sub hlt.le, Nat.cast_sub (show q ≤ p - q by omega)]
      exact Prod.ext (by ring) (by ring)
    · obtain rfl : q = 1 := by
        subst he
        exact Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd ⟨2, mul_comm 2 q⟩ dvd_rfl)
      subst he
      exact ⟨_, _, .base, by norm_num⟩
    · have hc' : Nat.Coprime q (2 * q - p) := by
        rw [show 2 * q - p = q - (p - q) by omega, Nat.coprime_self_sub_right (by omega),
          Nat.coprime_sub_self_right hlt.le]
        exact hc.symm
      obtain ⟨X, Y, h, hX⟩ := ih q (by omega) (q := 2 * q - p) (by omega) (by omega) hc'
      obtain ⟨b, Y', rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil.2
      refine ⟨_, _, h.left, ?_⟩
      rw [ncfPair_cons, hX]
      push_cast [Nat.cast_sub (show p ≤ 2 * q by omega)]
      exact Prod.ext (by ring) rfl

end Knot.SliceRibbon.Lisca

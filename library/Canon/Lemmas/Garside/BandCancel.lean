import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Garside.BandComplement
import Canon.Lemmas.Monoid.ComplementedPresented
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Tactic.Ring

/-!
# Cancellation in the monoid of positive band words

The defining relations of `Braid.BandMonoid n` generate the same congruence as the
relations `a :: compl a b = b :: compl b a` of the band complement `Braid.Chord.compl`: the
relation for two crossing chords, which is not among the defining ones, follows from three
triangle relations and one commutation.  Hence the cancellation theorem for the band
complement holds in `Braid.BandMonoid n`: this file states it for the generators
`Braid.BandMonoid.a t s`, case by case, and deduces that the monoid is left cancellative and
has conditional right least common multiples.  Reversing words and reflecting the strands is
an anti-automorphism `Braid.BandMonoid.flip`, which turns left into right cancellation.
-/

namespace Braid

namespace BandMonoid

variable {n : ℕ}

/-- The class of the one-letter word of a chord. -/
def gen (c : BandIndex n) : BandMonoid n :=
  PresentedMonoid.of (bandRel n) c

/-- The class of a positive word, given as a list of chords. -/
def word (l : List (BandIndex n)) : BandMonoid n :=
  PresentedMonoid.mk (bandRel n) (FreeMonoid.ofList l)

/-- The generator `a t s` for `s < t` is the class of the letter `(t, s)`. -/
theorem a_eq_gen {t s : Fin n} (h : s < t) : a t s = gen ⟨(t, s), h⟩ :=
  a_of_lt h

/-- The positivity of the product of differences in the commutation relation says that the
two chords lie side by side or are nested. -/
theorem sep_iff {t s r q : Fin n} (hst : s < t) (hqr : q < r) :
    0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) ↔
      (t < q ∨ r < s ∨ (q < s ∧ t < r) ∨ (s < q ∧ r < t)) := by
  simp only [mul_pos_iff, mul_neg_iff, sub_pos, sub_neg, Nat.cast_lt, Fin.lt_def] at *
  omega

/-- The class of a two-letter word. -/
theorem mk_pair (c d : BandIndex n) :
    (PresentedMonoid.mk (bandRel n) (FreeMonoid.of c * FreeMonoid.of d) : BandMonoid n) =
      gen c * gen d :=
  rfl

/-- Commutation of the generators of two chords side by side. -/
theorem gen_comm_apart {w x y z : Fin n} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    gen (⟨(x, w), hwx⟩ : BandIndex n) * gen ⟨(z, y), hyz⟩ =
      gen ⟨(z, y), hyz⟩ * gen ⟨(x, w), hwx⟩ := by
  rw [← mk_pair, ← mk_pair]
  refine PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨x, w, z, y, ?_, hwx, hyz, ?_, ?_⟩)
  · exact (sep_iff hwx hyz).2 (Or.inl hxy)
  · rw [bandLetter_of_lt hwx, bandLetter_of_lt hyz]
  · rw [bandLetter_of_lt hwx, bandLetter_of_lt hyz]

/-- Commutation of the generators of two nested chords. -/
theorem gen_comm_nested {w x y z : Fin n} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    gen (⟨(z, w), (hwx.trans hxy).trans hyz⟩ : BandIndex n) * gen ⟨(y, x), hxy⟩ =
      gen ⟨(y, x), hxy⟩ * gen ⟨(z, w), (hwx.trans hxy).trans hyz⟩ := by
  rw [← mk_pair, ← mk_pair]
  refine PresentedMonoid.mk_eq_mk_of_rel
    (Or.inl ⟨z, w, y, x, ?_, (hwx.trans hxy).trans hyz, hxy, ?_, ?_⟩)
  · exact (sep_iff ((hwx.trans hxy).trans hyz) hxy).2 (Or.inr (Or.inr (Or.inr ⟨hwx, hyz⟩)))
  · rw [bandLetter_of_lt ((hwx.trans hxy).trans hyz), bandLetter_of_lt hxy]
  · rw [bandLetter_of_lt ((hwx.trans hxy).trans hyz), bandLetter_of_lt hxy]

/-- The first triangle relation: `a z y * a y x = a z x * a z y` for `x < y < z`. -/
theorem gen_triangle {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    gen (⟨(z, y), hyz⟩ : BandIndex n) * gen ⟨(y, x), hxy⟩ =
      gen ⟨(z, x), hxy.trans hyz⟩ * gen ⟨(z, y), hyz⟩ := by
  rw [← mk_pair, ← mk_pair]
  refine PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨z, y, x, hxy, hyz, Or.inl ⟨?_, ?_⟩⟩)
  · rw [bandLetter_of_lt hyz, bandLetter_of_lt hxy]
  · rw [bandLetter_of_lt (hxy.trans hyz), bandLetter_of_lt hyz]

/-- The second triangle relation: `a z x * a z y = a y x * a z x` for `x < y < z`. -/
theorem gen_triangle' {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    gen (⟨(z, x), hxy.trans hyz⟩ : BandIndex n) * gen ⟨(z, y), hyz⟩ =
      gen ⟨(y, x), hxy⟩ * gen ⟨(z, x), hxy.trans hyz⟩ := by
  rw [← mk_pair, ← mk_pair]
  refine PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨z, y, x, hxy, hyz, Or.inr ⟨?_, ?_⟩⟩)
  · rw [bandLetter_of_lt (hxy.trans hyz), bandLetter_of_lt hyz]
  · rw [bandLetter_of_lt hxy, bandLetter_of_lt (hxy.trans hyz)]

/-- The defining relations of the band monoid hold up to the positive equivalence of the band
complement. -/
theorem equiv_of_bandRel {u v : FreeMonoid (BandIndex n)} (h : bandRel n u v) :
    Complemented.Equiv Chord.compl (FreeMonoid.toList u) (FreeMonoid.toList v) := by
  rcases h with ⟨t, s, r, q, hpos, hst, hqr, rfl, rfl⟩ |
    ⟨t, s, r, hrs, hst, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [bandLetter_of_lt hst, bandLetter_of_lt hqr]
    have key : Chord.compl (⟨(t, s), hst⟩ : BandIndex n) ⟨(r, q), hqr⟩ = [⟨(r, q), hqr⟩] ∧
        Chord.compl (⟨(r, q), hqr⟩ : BandIndex n) ⟨(t, s), hst⟩ = [⟨(t, s), hst⟩] := by
      rcases (sep_iff hst hqr).1 hpos with h | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨Chord.compl_apart_left hst h hqr, Chord.compl_apart_right hst h hqr⟩
      · exact ⟨Chord.compl_apart_right hqr h hst, Chord.compl_apart_left hqr h hst⟩
      · exact ⟨Chord.compl_nested_right h₁ hst h₂, Chord.compl_nested_left h₁ hst h₂⟩
      · exact ⟨Chord.compl_nested_left h₁ hqr h₂, Chord.compl_nested_right h₁ hqr h₂⟩
    have h := Complemented.equiv_rel Chord.compl (⟨(t, s), hst⟩ : BandIndex n) ⟨(r, q), hqr⟩
    rw [key.1, key.2] at h
    exact h
  · rw [bandLetter_of_lt hst, bandLetter_of_lt hrs, bandLetter_of_lt (hrs.trans hst)]
    have h := Complemented.equiv_rel Chord.compl (⟨(t, s), hst⟩ : BandIndex n)
      ⟨(t, r), hrs.trans hst⟩
    rw [Chord.compl_hi_left hrs hst, Chord.compl_hi_right hrs hst] at h
    exact h
  · rw [bandLetter_of_lt hst, bandLetter_of_lt hrs, bandLetter_of_lt (hrs.trans hst)]
    have h := Complemented.equiv_rel Chord.compl (⟨(t, r), hrs.trans hst⟩ : BandIndex n)
      ⟨(s, r), hrs⟩
    rw [Chord.compl_lo_left hrs hst, Chord.compl_lo_right hrs hst] at h
    exact h

/-- The class of a word is the product of the classes of its letters. -/
theorem word_cons (c : BandIndex n) (l : List (BandIndex n)) : word (c :: l) = gen c * word l :=
  rfl

/-- The class of the empty word is the unit. -/
theorem word_nil : word ([] : List (BandIndex n)) = 1 :=
  rfl

/-- The relations of the band complement hold in the band monoid. -/
theorem word_compl_eq (c d : BandIndex n) :
    word (c :: Chord.compl c d) = word (d :: Chord.compl d c) := by
  revert c d
  apply Chord.pair_induction
  · intro c d h
    exact h.symm
  · intro c
    rfl
  · intro x y z hxy hyz
    rw [Chord.compl_hi_left hxy hyz, Chord.compl_hi_right hxy hyz]
    simp only [word_cons, word_nil, mul_one]
    exact gen_triangle hxy hyz
  · intro x y z hxy hyz
    rw [Chord.compl_mid_left hxy hyz, Chord.compl_mid_right hxy hyz]
    simp only [word_cons, word_nil, mul_one]
    exact ((gen_triangle hxy hyz).trans (gen_triangle' hxy hyz)).symm
  · intro x y z hxy hyz
    rw [Chord.compl_lo_left hxy hyz, Chord.compl_lo_right hxy hyz]
    simp only [word_cons, word_nil, mul_one]
    exact gen_triangle' hxy hyz
  · intro w x y z hwx hxy hyz
    rw [Chord.compl_apart_left hwx hxy hyz, Chord.compl_apart_right hwx hxy hyz]
    simp only [word_cons, word_nil, mul_one]
    exact gen_comm_apart hwx hxy hyz
  · intro w x y z hwx hxy hyz
    rw [Chord.compl_nested_left hwx hxy hyz, Chord.compl_nested_right hwx hxy hyz]
    simp only [word_cons, word_nil, mul_one]
    exact gen_comm_nested hwx hxy hyz
  · intro w x y z hwx hxy hyz
    rw [Chord.compl_cross_left hwx hxy hyz, Chord.compl_cross_right hwx hxy hyz]
    simp only [word_cons, word_nil, mul_one]
    -- `a z x * a z y * a x w = a y w * a y x * a z w`
    calc gen (⟨(z, x), hxy.trans hyz⟩ : BandIndex n) * (gen ⟨(z, y), hyz⟩ * gen ⟨(x, w), hwx⟩)
        = gen ⟨(z, y), hyz⟩ * (gen ⟨(y, x), hxy⟩ * gen ⟨(x, w), hwx⟩) := by
          rw [← mul_assoc, ← gen_triangle hxy hyz, mul_assoc]
      _ = gen ⟨(z, y), hyz⟩ * (gen ⟨(y, w), hwx.trans hxy⟩ * gen ⟨(y, x), hxy⟩) := by
          rw [gen_triangle hwx hxy]
      _ = gen ⟨(y, w), hwx.trans hxy⟩ * (gen ⟨(z, w), (hwx.trans hxy).trans hyz⟩ *
            gen ⟨(y, x), hxy⟩) := by
          rw [← mul_assoc, gen_triangle (hwx.trans hxy) hyz, gen_triangle' (hwx.trans hxy) hyz,
            mul_assoc]
      _ = gen ⟨(y, w), hwx.trans hxy⟩ * (gen ⟨(y, x), hxy⟩ *
            gen ⟨(z, w), (hwx.trans hxy).trans hyz⟩) := by
          rw [gen_comm_nested hwx hxy hyz]

/-- The relations of the band complement, in the congruence of the defining relations. -/
theorem conGen_compl (c d : BandIndex n) :
    conGen (bandRel n) (FreeMonoid.ofList (c :: Chord.compl c d))
      (FreeMonoid.ofList (d :: Chord.compl d c)) :=
  PresentedMonoid.mk_eq_mk_iff.1 (word_compl_eq c d)

/-- **Cancellation in the band monoid**, for the generators of two chords `c`, `d`: if
`c * X = d * Y` then `X = [compl c d] * Z` and `Y = [compl d c] * Z` for some `Z`, where the
brackets denote the class of a word. -/
theorem gen_mul_eq_gen_mul {c d : BandIndex n} {X Y : BandMonoid n}
    (h : gen c * X = gen d * Y) :
    ∃ Z, X = word (Chord.compl c d) * Z ∧ Y = word (Chord.compl d c) * Z :=
  Complemented.presented_main (fun _ _ => equiv_of_bandRel) conGen_compl Chord.compl_self
    Chord.length_compl (fun a b c _ _ _ => Chord.cube_compl a b c) h

/-- The band monoid is left cancellative. -/
theorem mul_left_cancel' {X Y Z : BandMonoid n} (h : X * Y = X * Z) : Y = Z :=
  Complemented.presented_left_cancel (fun _ _ => equiv_of_bandRel) conGen_compl Chord.compl_self
    Chord.length_compl (fun a b c _ _ _ => Chord.cube_compl a b c) X Y Z h

/-- Two elements of the band monoid with a common right multiple have a least common right
multiple. -/
theorem exists_lcm (X Y : BandMonoid n) (h : ∃ Z, X ∣ Z ∧ Y ∣ Z) :
    ∃ M, X ∣ M ∧ Y ∣ M ∧ ∀ Z, X ∣ Z → Y ∣ Z → M ∣ Z :=
  Complemented.presented_exists_lcm (fun _ _ => equiv_of_bandRel) conGen_compl Chord.compl_self
    Chord.length_compl (fun a b c _ _ _ => Chord.cube_compl a b c) X Y h

/-- Left cancellation of a band generator. -/
theorem cancel_same {t s : Fin n} {X Y : BandMonoid n} (h : a t s * X = a t s * Y) : X = Y :=
  mul_left_cancel' h

/-- Cancellation for two band generators with the same larger index, `q < s < t`:
if `a t s * X = a t q * Y` then `X = a s q * Z` and `Y = a t s * Z`. -/
theorem cancel_hi {t s q : Fin n} (hqs : q < s) (hst : s < t) {X Y : BandMonoid n}
    (h : a t s * X = a t q * Y) : ∃ Z, X = a s q * Z ∧ Y = a t s * Z := by
  rw [a_eq_gen hst, a_eq_gen (hqs.trans hst)] at h
  obtain ⟨Z, h₁, h₂⟩ := gen_mul_eq_gen_mul h
  rw [Chord.compl_hi_left hqs hst] at h₁
  rw [Chord.compl_hi_right hqs hst] at h₂
  refine ⟨Z, ?_, ?_⟩
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hqs] using h₁
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hst] using h₂

/-- Cancellation for two band generators with the same larger index, `s < q < t`:
if `a t s * X = a t q * Y` then `X = a t q * Z` and `Y = a q s * Z`. -/
theorem cancel_hi' {t s q : Fin n} (hsq : s < q) (hqt : q < t) {X Y : BandMonoid n}
    (h : a t s * X = a t q * Y) : ∃ Z, X = a t q * Z ∧ Y = a q s * Z := by
  obtain ⟨Z, h₁, h₂⟩ := cancel_hi hsq hqt h.symm
  exact ⟨Z, h₂, h₁⟩

/-- Cancellation for two band generators that form a chain, `s < t < r`:
if `a t s * X = a r t * Y` then `X = a r s * Z` and `Y = a t s * Z`. -/
theorem cancel_mid {t s r : Fin n} (hst : s < t) (htr : t < r) {X Y : BandMonoid n}
    (h : a t s * X = a r t * Y) : ∃ Z, X = a r s * Z ∧ Y = a t s * Z := by
  rw [a_eq_gen hst, a_eq_gen htr] at h
  obtain ⟨Z, h₁, h₂⟩ := gen_mul_eq_gen_mul h
  rw [Chord.compl_mid_left hst htr] at h₁
  rw [Chord.compl_mid_right hst htr] at h₂
  refine ⟨Z, ?_, ?_⟩
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen (hst.trans htr)] using h₁
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hst] using h₂

/-- Cancellation for two band generators that form a chain, `q < s < t`:
if `a t s * X = a s q * Y` then `X = a s q * Z` and `Y = a t q * Z`. -/
theorem cancel_mid' {t s q : Fin n} (hqs : q < s) (hst : s < t) {X Y : BandMonoid n}
    (h : a t s * X = a s q * Y) : ∃ Z, X = a s q * Z ∧ Y = a t q * Z := by
  obtain ⟨Z, h₁, h₂⟩ := cancel_mid hqs hst h.symm
  exact ⟨Z, h₂, h₁⟩

/-- Cancellation for two band generators with the same smaller index, `s < r < t`:
if `a t s * X = a r s * Y` then `X = a t r * Z` and `Y = a t s * Z`. -/
theorem cancel_lo {t s r : Fin n} (hsr : s < r) (hrt : r < t) {X Y : BandMonoid n}
    (h : a t s * X = a r s * Y) : ∃ Z, X = a t r * Z ∧ Y = a t s * Z := by
  rw [a_eq_gen (hsr.trans hrt), a_eq_gen hsr] at h
  obtain ⟨Z, h₁, h₂⟩ := gen_mul_eq_gen_mul h
  rw [Chord.compl_lo_left hsr hrt] at h₁
  rw [Chord.compl_lo_right hsr hrt] at h₂
  refine ⟨Z, ?_, ?_⟩
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hrt] using h₁
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen (hsr.trans hrt)] using h₂

/-- Cancellation for two band generators with the same smaller index, `s < t < r`:
if `a t s * X = a r s * Y` then `X = a r s * Z` and `Y = a r t * Z`. -/
theorem cancel_lo' {t s r : Fin n} (hst : s < t) (htr : t < r) {X Y : BandMonoid n}
    (h : a t s * X = a r s * Y) : ∃ Z, X = a r s * Z ∧ Y = a r t * Z := by
  obtain ⟨Z, h₁, h₂⟩ := cancel_lo hst htr h.symm
  exact ⟨Z, h₂, h₁⟩

/-- Cancellation for two band generators on four strands that do not interlace: if
`a t s * X = a r q * Y` and `(t - r) * (t - q) * (s - r) * (s - q)` is positive, then
`X = a r q * Z` and `Y = a t s * Z`. -/
theorem cancel_sep {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (hpos : 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q))
    {X Y : BandMonoid n} (h : a t s * X = a r q * Y) : ∃ Z, X = a r q * Z ∧ Y = a t s * Z := by
  rw [a_eq_gen hst, a_eq_gen hqr] at h
  obtain ⟨Z, h₁, h₂⟩ := gen_mul_eq_gen_mul h
  have key : Chord.compl (⟨(t, s), hst⟩ : BandIndex n) ⟨(r, q), hqr⟩ = [⟨(r, q), hqr⟩] ∧
      Chord.compl (⟨(r, q), hqr⟩ : BandIndex n) ⟨(t, s), hst⟩ = [⟨(t, s), hst⟩] := by
    rcases (sep_iff hst hqr).1 hpos with h | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨Chord.compl_apart_left hst h hqr, Chord.compl_apart_right hst h hqr⟩
    · exact ⟨Chord.compl_apart_right hqr h hst, Chord.compl_apart_left hqr h hst⟩
    · exact ⟨Chord.compl_nested_right h₁ hst h₂, Chord.compl_nested_left h₁ hst h₂⟩
    · exact ⟨Chord.compl_nested_left h₁ hqr h₂, Chord.compl_nested_right h₁ hqr h₂⟩
  rw [key.1] at h₁
  rw [key.2] at h₂
  refine ⟨Z, ?_, ?_⟩
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hqr] using h₁
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hst] using h₂

/-- Cancellation for two band generators that interlace, `q < s < r < t`: if
`a t s * X = a r q * Y` then `X = a t r * a s q * Z` and `Y = a t q * a r s * Z`. -/
theorem cancel_cross {t s r q : Fin n} (hqs : q < s) (hsr : s < r) (hrt : r < t)
    {X Y : BandMonoid n} (h : a t s * X = a r q * Y) :
    ∃ Z, X = a t r * a s q * Z ∧ Y = a t q * a r s * Z := by
  rw [a_eq_gen (hsr.trans hrt), a_eq_gen (hqs.trans hsr)] at h
  obtain ⟨Z, h₁, h₂⟩ := gen_mul_eq_gen_mul h
  rw [Chord.compl_cross_left hqs hsr hrt] at h₁
  rw [Chord.compl_cross_right hqs hsr hrt] at h₂
  refine ⟨Z, ?_, ?_⟩
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hrt, ← a_eq_gen hqs] using h₁
  · rw [a_eq_gen ((hqs.trans hsr).trans hrt), a_eq_gen hsr, gen_comm_nested hqs hsr hrt]
    simpa only [word_cons, word_nil, mul_one] using h₂

/-- Cancellation for two band generators that interlace, `s < q < t < r`: if
`a t s * X = a r q * Y` then `X = a t q * a r s * Z` and `Y = a r t * a q s * Z`. -/
theorem cancel_cross' {t s r q : Fin n} (hsq : s < q) (hqt : q < t) (htr : t < r)
    {X Y : BandMonoid n} (h : a t s * X = a r q * Y) :
    ∃ Z, X = a t q * a r s * Z ∧ Y = a r t * a q s * Z := by
  rw [a_eq_gen (hsq.trans hqt), a_eq_gen (hqt.trans htr)] at h
  obtain ⟨Z, h₁, h₂⟩ := gen_mul_eq_gen_mul h
  rw [Chord.compl_cross_right hsq hqt htr] at h₁
  rw [Chord.compl_cross_left hsq hqt htr] at h₂
  refine ⟨Z, ?_, ?_⟩
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen hqt,
      ← a_eq_gen ((hsq.trans hqt).trans htr)] using h₁
  · simpa only [word_cons, word_nil, mul_one, ← a_eq_gen htr, ← a_eq_gen hsq] using h₂

/-! ### Right cancellation -/

/-- The reflection of a strand, as an integer. -/
theorem cast_rev (i : Fin n) : ((Fin.rev i : Fin n) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
  rw [Fin.val_rev]
  have := i.2
  omega

/-- The anti-automorphism of the band monoid that reverses a word and reflects the strands:
it sends `a t s` to `a (rev s) (rev t)`. -/
def flip (n : ℕ) : BandMonoid n →* (BandMonoid n)ᵐᵒᵖ :=
  lift (fun t s => MulOpposite.op (a (Fin.rev s) (Fin.rev t)))
    (by
      intro t s r q hst hqr h
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      congr 1
      refine a_mul_a_comm (Fin.rev_lt_rev.2 hqr) (Fin.rev_lt_rev.2 hst) ?_
      rw [cast_rev, cast_rev, cast_rev, cast_rev]
      convert h using 1
      ring)
    (by
      intro t s r hrs hst
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      congr 1
      exact ((a_mul_a (Fin.rev_lt_rev.2 hst) (Fin.rev_lt_rev.2 hrs)).trans
        (a_mul_a' (Fin.rev_lt_rev.2 hst) (Fin.rev_lt_rev.2 hrs))))
    (by
      intro t s r hrs hst
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      congr 1
      exact (a_mul_a' (Fin.rev_lt_rev.2 hst) (Fin.rev_lt_rev.2 hrs)).symm)


/-- The anti-automorphism on generators. -/
theorem flip_a (t s : Fin n) : flip n (a t s) = MulOpposite.op (a (Fin.rev s) (Fin.rev t)) := by
  rcases lt_trichotomy s t with h | h | h
  · exact lift_a _ _ _ _ h
  · subst h
    simp
  · rw [a_comm t s, a_comm (Fin.rev s) (Fin.rev t)]
    exact lift_a _ _ _ _ h

/-- The anti-automorphism is an involution. -/
theorem flip_flip (X : BandMonoid n) : (flip n (flip n X).unop).unop = X := by
  have key : ((MulEquiv.opOp (BandMonoid n)).symm.toMonoidHom.comp
      ((MonoidHom.op (flip n)).comp (flip n))) = MonoidHom.id (BandMonoid n) := by
    apply hom_ext
    intro t s _
    simp [flip_a]
  exact DFunLike.congr_fun key X

/-- The anti-automorphism is injective. -/
theorem flip_injective : Function.Injective (flip n) := by
  intro X Y h
  rw [← flip_flip X, ← flip_flip Y, h]

/-- The band monoid is right cancellative. -/
theorem mul_right_cancel' {X Y Z : BandMonoid n} (h : X * Z = Y * Z) : X = Y := by
  have h' := congrArg (fun W => (flip n W).unop) h
  simp only [map_mul, MulOpposite.unop_mul] at h'
  exact flip_injective (MulOpposite.unop_injective (mul_left_cancel' h'))

end BandMonoid

end Braid

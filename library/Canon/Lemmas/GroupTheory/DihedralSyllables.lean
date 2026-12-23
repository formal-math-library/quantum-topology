import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Relations of a dihedral Artin group have at least `2 m` syllables

The Artin group of two generators `s`, `t` with entry `m` maps to `(ℤ/2 * ℤ/m) × ℤ` by
`s ↦ (US, 1)`, `t ↦ (SU, 1)`, the second component being the exponent sum. A reduced word in `s`,
`t` with trivial image has at least `m` negative syllables: an alternating positive subword of
length `m` may be moved to the end as a power of the Garside element, which lengthens no negative
part, and without such subwords of either sign the normal form of the image is visible.

* `DihedralSyllable.Image`, `DihedralSyllable.letter`: the group and the images of the letters.
* `DihedralSyllable.letter_relation`: the braid relation holds in the image.
* `DihedralSyllable.two_mul_le_card_turns`: a cyclically reduced relation changes its generator
  at least `2 m` times.
-/

namespace DihedralSyllable

open Monoid

variable (m : ℕ)

/-- The two cyclic factors: the first of order two, the second of order `m`. -/
abbrev Factor (b : Bool) : Type := Multiplicative (ZMod (bif b then m else 2))

/-- The free product `ℤ/2 * ℤ/m` times the exponent sum. -/
abbrev Image : Type := CoprodI (Factor m) × Multiplicative ℤ

/-- The generator of order two. -/
def swapGen : CoprodI (Factor m) := CoprodI.of (i := false) (Multiplicative.ofAdd 1)

/-- The powers of the generator of order `m`. -/
def rotPow : Multiplicative (ZMod m) →* CoprodI (Factor m) := CoprodI.of (M := Factor m) (i := true)

/-- The generator of order `m` to an integer power. -/
def rot (k : ℤ) : CoprodI (Factor m) := rotPow m (Multiplicative.ofAdd (k : ZMod m))

/-- Powers add. -/
theorem rot_add (a b : ℤ) : rot m (a + b) = rot m a * rot m b := by
  simp [rot, ofAdd_add]

/-- The power zero. -/
theorem rot_zero : rot m 0 = 1 := by simp [rot]

/-- The generator of order two squares to one. -/
theorem swapGen_mul_self : swapGen m * swapGen m = 1 := by
  rw [swapGen, ← map_mul, ← ofAdd_add]
  exact (map_one _ : CoprodI.of (M := Factor m) (i := false) 1 = 1)

/-- The generator of order two is its own inverse. -/
theorem inv_swapGen : (swapGen m)⁻¹ = swapGen m :=
  inv_eq_of_mul_eq_one_left (swapGen_mul_self m)

/-- The `m`th power of the generator of order `m`. -/
theorem rot_self : rot m m = 1 := by simp [rot]

/-- The image of a generator: `false` is `s` and `true` is `t`. -/
def gen (g : Bool) : Image m :=
  (bif g then swapGen m * rot m 1 else rot m 1 * swapGen m, Multiplicative.ofAdd 1)

/-- The image of a letter, a generator with a sign, `true` being positive. -/
def letter (x : Bool × Bool) : Image m := bif x.2 then gen m x.1 else (gen m x.1)⁻¹

/-- The image of a word. -/
def value (L : List (Bool × Bool)) : Image m := (L.map (letter m)).prod

@[simp] theorem value_nil : value m [] = 1 := rfl

@[simp] theorem value_cons (x : Bool × Bool) (L : List (Bool × Bool)) :
    value m (x :: L) = letter m x * value m L := by simp [value]

/-- The image of a concatenation. -/
theorem value_append (L L' : List (Bool × Bool)) :
    value m (L ++ L') = value m L * value m L' := by simp [value]

/-- A letter followed by its inverse. -/
theorem letter_mul_letter_not (g e : Bool) : letter m (g, e) * letter m (g, !e) = 1 := by
  cases e <;> simp [letter]

/-- The alternating word of length `n` with the sign of `x` that starts with `x`. -/
def alternate : Bool × Bool → ℕ → List (Bool × Bool)
  | _, 0 => []
  | x, n + 1 => x :: alternate (!x.1, x.2) n

/-- The positive alternating words in the image. -/
theorem fst_value_alternate (n : ℕ) :
    (value m (alternate (false, true) n)).1 = rot m n * swapGen m ^ n ∧
      (value m (alternate (true, true) n)).1 = swapGen m * rot m n * swapGen m ^ (n + 1) := by
  induction n with
  | zero => simp [alternate, rot_zero, swapGen_mul_self]
  | succ n ih =>
    have h : rot m ((n + 1 : ℕ) : ℤ) = rot m 1 * rot m n := by
      rw [← rot_add]; congr 1; push_cast; ring
    simp only [alternate, value_cons, Prod.fst_mul, Bool.not_false, Bool.not_true, ih.1, ih.2, h]
    constructor
    · simp [letter, gen, ← mul_assoc, mul_assoc _ (swapGen m) (swapGen m), swapGen_mul_self]
    · simp [letter, gen, mul_assoc, pow_succ, swapGen_mul_self]

/-- The exponent sum of a positive alternating word. -/
theorem snd_value_alternate (g : Bool) (n : ℕ) :
    (value m (alternate (g, true) n)).2 = Multiplicative.ofAdd (n : ℤ) := by
  induction n generalizing g with
  | zero => simp [alternate]
  | succ n ih =>
    simp only [alternate, value_cons, Prod.snd_mul, ih]
    simp [letter, gen, ← ofAdd_add, add_comm]

/-- The image of the Garside element. -/
def garside : Image m := (swapGen m ^ m, Multiplicative.ofAdd (m : ℤ))

/-- Both alternating words of length `m` give the Garside element. -/
theorem value_alternate (g : Bool) : value m (alternate (g, true) m) = garside m := by
  refine Prod.ext ?_ (snd_value_alternate m g m)
  cases g
  · rw [(fst_value_alternate m m).1, rot_self, one_mul]; rfl
  · rw [(fst_value_alternate m m).2, rot_self, mul_one, pow_succ', ← mul_assoc, swapGen_mul_self,
      one_mul]
    rfl

/-- The braid relation holds in the image. -/
theorem letter_relation :
    value m (alternate (false, true) m) = value m (alternate (true, true) m) := by
  rw [value_alternate, value_alternate]

/-- The effect of the Garside element on letters. -/
def flip (x : Bool × Bool) : Bool × Bool := (xor x.1 (decide (Odd m)), x.2)

/-- Conjugation by `S` exchanges the generators. -/
theorem swapGen_mul_fst_gen (g : Bool) :
    swapGen m * (gen m g).1 = (gen m !g).1 * swapGen m := by
  cases g
  · simp [gen, ← mul_assoc]
  · simp [gen, ← mul_assoc, swapGen_mul_self, mul_assoc _ (swapGen m) (swapGen m)]

/-- The Garside element moves past a letter. -/
theorem garside_mul_letter (x : Bool × Bool) :
    garside m * letter m x = letter m (flip m x) * garside m := by
  have h : ∀ g, garside m * gen m g = gen m (xor g (decide (Odd m))) * garside m := by
    intro g
    refine Prod.ext ?_ (mul_comm _ _)
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have he : swapGen m ^ m = 1 := by
        conv_lhs => rw [show swapGen m ^ m = swapGen m ^ (2 * k) by rw [two_mul, ← hk]]
        rw [pow_mul, sq, swapGen_mul_self, one_pow]
      have hn : ¬Odd m := Nat.not_odd_iff_even.2 ⟨k, hk⟩
      simp [garside, he, hn, gen]
    · have he : swapGen m ^ m = swapGen m := by
        conv_lhs => rw [show swapGen m ^ m = swapGen m ^ (2 * k + 1) by rw [← hk]]
        rw [pow_succ, pow_mul, sq, swapGen_mul_self, one_pow, one_mul]
      simp only [Prod.fst_mul, garside, he, show decide (Odd m) = true by simpa using ⟨k, hk⟩,
        Bool.xor_true]
      exact swapGen_mul_fst_gen m g
  obtain ⟨g, _ | _⟩ := x
  · simp only [letter, flip, cond_false]
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_inv_cancel_right]
  · exact h g

/-- The Garside element moves past a word. -/
theorem garside_mul_value (L : List (Bool × Bool)) :
    garside m * value m L = value m (L.map (flip m)) * garside m := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, value_cons, value_cons, ← mul_assoc, garside_mul_letter, mul_assoc, ih,
      mul_assoc]

/-- The number of negative syllables. -/
def negSyllables : List (Bool × Bool) → ℕ
  | [] => 0
  | [x] => bif x.2 then 0 else 1
  | x :: y :: L => negSyllables (y :: L) + bif x.2 || decide (y = x) then 0 else 1

/-- A word beginning with a negative letter has a negative syllable. -/
theorem one_le_negSyllables (g : Bool) (L : List (Bool × Bool)) :
    1 ≤ negSyllables ((g, false) :: L) := by
  induction L with
  | nil => simp [negSyllables]
  | cons y L ih =>
    by_cases hy : y = (g, false)
    · subst hy; simpa [negSyllables] using ih
    · simp [negSyllables, hy]

/-- Syllables of a concatenation are at most those of the parts. -/
theorem negSyllables_append_le (u v : List (Bool × Bool)) :
    negSyllables (u ++ v) ≤ negSyllables u + negSyllables v := by
  induction u with
  | nil => simp [negSyllables]
  | cons x u ih =>
    cases u with
    | nil => cases v <;> simp [negSyllables]; cases x.2 <;> grind
    | cons y u => simp only [List.cons_append, negSyllables] at ih ⊢; omega

/-- A part at the end has no more syllables. -/
theorem negSyllables_le_append (u v : List (Bool × Bool)) :
    negSyllables v ≤ negSyllables (u ++ v) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    refine ih.trans ?_
    rw [List.cons_append]
    cases u ++ v <;> simp [negSyllables]

/-- A positive letter separates syllables. -/
theorem negSyllables_append_cons {x : Bool × Bool} (hx : x.2 = true) (u v : List (Bool × Bool)) :
    negSyllables (u ++ x :: v) = negSyllables u + negSyllables (x :: v) := by
  induction u with
  | nil => simp [negSyllables]
  | cons y u ih =>
    cases u with
    | nil =>
      obtain ⟨g, e⟩ := x
      obtain ⟨g', e'⟩ := y
      cases hx
      cases e' <;> simp [negSyllables, add_comm]
    | cons z u => simp only [List.cons_append, negSyllables] at ih ⊢; omega

/-- A part at the start, followed by one letter, has no more syllables. -/
theorem negSyllables_le_concat (u : List (Bool × Bool)) (x : Bool × Bool) :
    negSyllables u ≤ negSyllables (u ++ [x]) := by
  induction u with
  | nil => simp [negSyllables]
  | cons y u ih =>
    cases u with
    | nil => cases y.2 <;> simp [negSyllables] <;> grind
    | cons z u => simp only [List.cons_append, negSyllables] at ih ⊢; omega

/-- An injective change of letters that keeps signs keeps the negative syllables. -/
theorem negSyllables_map {f : Bool × Bool → Bool × Bool} (hf : Function.Injective f)
    (hs : ∀ x, (f x).2 = x.2) (L : List (Bool × Bool)) :
    negSyllables (L.map f) = negSyllables L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => simp [negSyllables, hs]
    | cons y L =>
      simp only [List.map_cons, negSyllables] at ih ⊢
      rw [ih, hs, decide_eq_decide.2 hf.eq_iff]

/-- `flip` is injective. -/
theorem flip_injective : Function.Injective (flip m) :=
  Function.Involutive.injective fun x => by simp [flip]

/-- No letter is followed by its inverse. -/
def IsReduced (L : List (Bool × Bool)) : Prop :=
  L.IsChain fun x y => y ≠ (x.1, !x.2)

/-- The length of the alternating part of one sign at the start. -/
def lead : List (Bool × Bool) → ℕ
  | [] => 0
  | [_] => 1
  | x :: y :: L => if y = (!x.1, x.2) then lead (y :: L) + 1 else 1

/-- A nonempty word has a nonempty leading part. -/
theorem one_le_lead (x : Bool × Bool) (L : List (Bool × Bool)) : 1 ≤ lead (x :: L) := by
  cases L with
  | nil => simp [lead]
  | cons y L => simp only [lead]; split_ifs <;> omega

/-- The leading part is alternating. -/
theorem exists_eq_alternate_append {n : ℕ} {x : Bool × Bool} {L : List (Bool × Bool)}
    (h : n ≤ lead (x :: L)) : ∃ L', x :: L = alternate x n ++ L' := by
  induction n generalizing x L with
  | zero => exact ⟨x :: L, rfl⟩
  | succ n ih =>
    rcases n with _ | n
    · exact ⟨L, rfl⟩
    cases L with
    | nil => simp [lead] at h
    | cons y L =>
      simp only [lead] at h
      split_ifs at h with hy
      · obtain ⟨L', hL'⟩ := ih (x := y) (L := L) (by omega)
        exact ⟨L', by rw [hL', hy]; rfl⟩
      · omega

/-- A negative alternating part consists of syllables. -/
theorem le_negSyllables_alternate (g : Bool) (n : ℕ) (L : List (Bool × Bool)) :
    n ≤ negSyllables (alternate (g, false) n ++ L) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · exact one_le_negSyllables g L
    have h := ih (!g)
    simp only [alternate, List.cons_append, negSyllables] at h ⊢
    cases g <;> simp at h ⊢ <;> omega

/-- The optional `S` in front of the leading part. -/
def pre (x : Bool × Bool) : CoprodI (Factor m) := if x.1 = x.2 then swapGen m else 1

/-- The power of the generator of order `m` of a sign. -/
def signed (e : Bool) (j : ℤ) : ℤ := bif e then j else -j

/-- The optional `S` at the end of a letter. -/
def post (x : Bool × Bool) : CoprodI (Factor m) := if x.1 = x.2 then 1 else swapGen m

/-- A letter in the free product. -/
theorem fst_letter (x : Bool × Bool) :
    (letter m x).1 = pre m x * rot m (signed x.2 1) * post m x := by
  have hneg : (rot m 1)⁻¹ = rot m (-1) :=
    inv_eq_of_mul_eq_one_left (by rw [← rot_add]; simp [rot_zero])
  obtain ⟨_ | _, _ | _⟩ := x <;>
    simp [letter, gen, pre, post, signed, inv_swapGen, hneg]

/-- The empty word does not begin in a factor. -/
theorem fstIdx_empty_ne (i : Bool) :
    (CoprodI.Word.empty : CoprodI.Word (Factor m)).fstIdx ≠ some i := by
  simp [CoprodI.Word.fstIdx, CoprodI.Word.empty]

/-- **Normal form.** In a reduced word without alternating parts of length `m` the leading part
stays as one syllable of the free product. -/
theorem exists_normalForm [NeZero m] (L : List (Bool × Bool)) (hL : IsReduced L)
    (hlead : ∀ v, v <:+ L → lead v < m) (x : Bool × Bool) (L₀ : List (Bool × Bool))
    (he : L = x :: L₀) :
    ∃ r : CoprodI.Word (Factor m), r.fstIdx ≠ some true ∧
      (value m L).1 = pre m x * rot m (signed x.2 (lead L)) * r.prod := by
  classical
  induction L₀ generalizing L x with
  | nil =>
    subst he
    by_cases h : x.1 = x.2
    · exact ⟨.empty, by simp [CoprodI.Word.fstIdx, CoprodI.Word.empty],
        by simp [fst_letter, post, h, lead]⟩
    · refine ⟨.cons (i := false) (Multiplicative.ofAdd 1) .empty
        (fstIdx_empty_ne m _) ?_,
        by rw [CoprodI.Word.fstIdx_cons]; simp, ?_⟩
      · exact fun hh => absurd (Multiplicative.ofAdd.injective hh : (1 : ZMod 2) = 0) (by decide)
      · rw [CoprodI.Word.prod_cons, CoprodI.Word.prod_empty, mul_one]
        simp [fst_letter, post, h, lead, swapGen]
  | cons y L₁ ih =>
    subst he
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.1 hL
    obtain ⟨r, hr, hval⟩ := ih (y :: L₁) htail
      (fun v hv => hlead v (hv.trans (List.suffix_cons _ _))) y rfl
    rw [value_cons, Prod.fst_mul, hval, fst_letter]
    by_cases hy : y = (!x.1, x.2)
    · refine ⟨r, hr, ?_⟩
      have hl : lead (x :: y :: L₁) = lead (y :: L₁) + 1 := by simp [lead, hy]
      have hcancel : post m x * pre m y = 1 := by
        obtain ⟨_ | _, _ | _⟩ := x <;> subst hy <;> simp [post, pre, swapGen_mul_self]
      have hsum : signed x.2 1 + signed y.2 (lead (y :: L₁)) =
          signed x.2 ((lead (y :: L₁) + 1 : ℕ) : ℤ) := by
        subst hy; cases x.2 <;> simp [signed]
        omega
      rw [hl, ← hsum, rot_add]
      simp only [mul_assoc]
      rw [← mul_assoc (post m x), hcancel, one_mul]
    · have hl : lead (x :: y :: L₁) = 1 := by simp [lead, hy]
      have hS : post m x * pre m y = swapGen m := by
        obtain ⟨_ | _, _ | _⟩ := x <;> obtain ⟨_ | _, _ | _⟩ := y <;>
          simp at hxy hy <;> simp [post, pre]
      have hj : Multiplicative.ofAdd ((signed y.2 (lead (y :: L₁)) : ℤ) : ZMod m) ≠ 1 := by
        rw [ne_eq, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
        have h1 := hlead (y :: L₁) (List.suffix_cons _ _)
        have h2 := one_le_lead y L₁
        have h0 : ((lead (y :: L₁) : ℤ) : ZMod m) ≠ 0 := by
          rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by omega) h1
        cases y.2 <;> simpa [signed] using h0
      refine ⟨.cons (i := false) (Multiplicative.ofAdd 1) (.cons (i := true) _ r hr hj)
        (by simp) ?_, by simp, ?_⟩
      · exact fun hh => absurd (Multiplicative.ofAdd.injective hh : (1 : ZMod 2) = 0) (by decide)
      · rw [hl, CoprodI.Word.prod_cons, CoprodI.Word.prod_cons]
        simp only [mul_assoc, Nat.cast_one]
        rw [← mul_assoc (post m x), hS]
        rfl

/-- Such a word is nontrivial modulo the Garside element. -/
theorem fst_value_ne [NeZero m] {x : Bool × Bool} {L : List (Bool × Bool)}
    (hL : IsReduced (x :: L)) (hlead : ∀ v, v <:+ x :: L → lead v < m) :
    (value m (x :: L)).1 ≠ 1 ∧ (value m (x :: L)).1 ≠ swapGen m := by
  classical
  obtain ⟨r, hr, hval⟩ := exists_normalForm m (x :: L) hL hlead x L rfl
  have hj : Multiplicative.ofAdd ((signed x.2 (lead (x :: L)) : ℤ) : ZMod m) ≠ 1 := by
    rw [ne_eq, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
    have h1 := hlead _ (List.suffix_refl _)
    have h2 := one_le_lead x L
    have h0 : ((lead (x :: L) : ℤ) : ZMod m) ≠ 0 := by
      rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) h1
    cases x.2 <;> simpa [signed] using h0
  have hS : (Multiplicative.ofAdd (1 : ZMod 2) : Factor m false) ≠ 1 := fun hh =>
    absurd (Multiplicative.ofAdd.injective hh : (1 : ZMod 2) = 0) (by decide)
  have key : ∃ w : CoprodI.Word (Factor m), (value m (x :: L)).1 = w.prod ∧
      ∃ z ∈ w.toList, z.1 = true := by
    let w := CoprodI.Word.cons (i := true) _ r hr hj
    by_cases h : x.1 = x.2
    · refine ⟨.cons (i := false) _ w (by simp [w]) hS, ?_, ?_⟩
      · rw [hval, pre, if_pos h, CoprodI.Word.prod_cons, CoprodI.Word.prod_cons, mul_assoc]
        rfl
      · exact ⟨⟨true, _⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
    · refine ⟨w, ?_, ⟨⟨true, _⟩, List.mem_cons_self .., rfl⟩⟩
      rw [hval, pre, if_neg h, one_mul, CoprodI.Word.prod_cons]
      rfl
  obtain ⟨w, hw, z, hz, hz1⟩ := key
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : w = .empty := CoprodI.Word.equiv.symm.injective
      (show w.prod = CoprodI.Word.empty.prod by rw [← hw, h, CoprodI.Word.prod_empty])
    subst this
    simp [CoprodI.Word.empty] at hz
  · have : w = .cons (i := false) (Multiplicative.ofAdd (1 : ZMod 2)) .empty
        (fstIdx_empty_ne m _) hS :=
      CoprodI.Word.equiv.symm.injective (show w.prod = _ by
        rw [← hw, h]; simp [swapGen]; rfl)
    subst this
    simp [CoprodI.Word.empty, CoprodI.Word.cons] at hz
    subst hz
    simp at hz1

/-- The exponent sum shows that a product of Garside elements and nothing else is not trivial. -/
theorem garside_pow_eq_one [NeZero m] {p : ℕ} (h : garside m ^ p = 1) : p = 0 := by
  have h2 := congrArg (fun a : Image m => a.2.toAdd) h
  simpa [garside, NeZero.ne m] using h2

/-- A word with fewer than `m` negative syllables that is the inverse of a power of the Garside
element in the image is freely trivial. -/
theorem eq_nil_of_value_mul_garside_pow [NeZero m] (L : List (Bool × Bool)) (p : ℕ)
    (hn : negSyllables L < m) (h : value m L * garside m ^ p = 1) :
    p = 0 ∧ (IsReduced L → L = []) := by
  induction hk : L.length using Nat.strong_induction_on generalizing L p with
  | _ k ih =>
    by_cases hred : IsReduced L
    swap
    · obtain ⟨u, g, e, v, rfl⟩ : ∃ u g e v, L = u ++ (g, e) :: (g, !e) :: v := by
        clear hn h hk ih
        induction L with
        | nil => exact absurd .nil hred
        | cons x L ih =>
          cases L with
          | nil => exact absurd (.singleton _) hred
          | cons y L =>
            by_cases hxy : y = (x.1, !x.2)
            · exact ⟨[], x.1, x.2, L, by rw [hxy]; rfl⟩
            · obtain ⟨u, g, e, v, hu⟩ := ih fun hc => hred (List.isChain_cons_cons.2 ⟨hxy, hc⟩)
              exact ⟨x :: u, g, e, v, by rw [hu]; rfl⟩
      refine ⟨(ih _ (by simp at hk ⊢; omega) (u ++ v) p ?_ ?_ rfl).1, fun h' => absurd h' hred⟩
      · refine (negSyllables_append_le u v).trans_lt (lt_of_le_of_lt ?_ hn)
        cases e
        · rw [show u ++ (g, false) :: (g, !false) :: v = (u ++ [(g, false)]) ++ (g, true) :: v by
            simp, negSyllables_append_cons rfl]
          exact Nat.add_le_add (negSyllables_le_concat u _) (negSyllables_le_append [(g, true)] v)
        · rw [negSyllables_append_cons rfl]
          exact Nat.add_le_add_left (negSyllables_le_append [(g, true), (g, !true)] v) _
      · rw [value_append] at h ⊢
        rw [value_cons, value_cons, ← mul_assoc (letter m _), letter_mul_letter_not,
          one_mul] at h
        exact h
    by_cases hlead : ∀ v, v <:+ L → lead v < m
    · cases L with
      | nil => exact ⟨garside_pow_eq_one m (by simpa using h), fun _ => rfl⟩
      | cons x L =>
        exfalso
        obtain ⟨h1, h2⟩ := fst_value_ne m hred hlead
        have hS : ∀ n : ℕ, swapGen m ^ n = 1 ∨ swapGen m ^ n = swapGen m := fun n => by
          induction n with
          | zero => simp
          | succ n hn => rcases hn with hn | hn <;> simp [pow_succ, hn, swapGen_mul_self]
        have hfst : (value m (x :: L)).1 = (swapGen m ^ (m * p))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [pow_mul]; exact congrArg Prod.fst h)
        rcases hS (m * p) with hp | hp <;> rw [hp] at hfst <;> simp [inv_swapGen] at hfst
        · exact h1 hfst
        · exact h2 hfst
    · exfalso
      simp only [not_forall, not_lt] at hlead
      obtain ⟨v, ⟨u, rfl⟩, hv⟩ := hlead
      cases v with
      | nil => simp [lead, NeZero.ne m] at hv
      | cons y v =>
        obtain ⟨w, hw⟩ := exists_eq_alternate_append hv
        rw [hw] at hn h hk
        obtain ⟨g, _ | _⟩ := y
        · exact absurd ((le_negSyllables_alternate g m w).trans
            (negSyllables_le_append u _)) hn.not_ge
        have hlen : (alternate (g, true) m).length = m := by
          have : ∀ z n, (alternate z n).length = n := fun z n => by
            induction n generalizing z with
            | zero => rfl
            | succ n ih => simp [alternate, ih]
          exact this _ _
        refine Nat.succ_ne_zero p (ih _ ?_ (u ++ w.map (flip m)) (p + 1) ?_ ?_ rfl).1
        · have := NeZero.pos m
          simp [hlen] at hk ⊢
          omega
        · refine (negSyllables_append_le _ _).trans_lt (lt_of_le_of_lt ?_ hn)
          rw [negSyllables_map (flip_injective m) (fun _ => rfl)]
          obtain ⟨a, rest, hca, ha⟩ : ∃ a rest, alternate (g, true) m = a :: rest ∧ a.2 = true := by
            obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
            exact ⟨(g, true), alternate (!g, true) q, by rw [hq]; rfl, rfl⟩
          rw [hca, List.cons_append, negSyllables_append_cons ha]
          exact Nat.add_le_add_left (negSyllables_le_append (a :: rest) w) _
        · rw [value_append, pow_succ', ← mul_assoc, mul_assoc (value m u), ← garside_mul_value]
          rw [value_append, value_append, value_alternate] at h
          exact h

/-- The change of all signs and generators is an automorphism of the image. -/
def mirror : Image m →* Image m :=
  MonoidHom.prodMap
    (CoprodI.lift fun b => (CoprodI.of (M := Factor m) (i := b)).comp
      ⟨⟨Inv.inv, inv_one⟩, fun _ _ => mul_inv _ _⟩)
    ⟨⟨Inv.inv, inv_one⟩, fun _ _ => mul_inv _ _⟩

/-- The automorphism on a letter. -/
theorem mirror_letter (x : Bool × Bool) : mirror m (letter m x) = letter m (!x.1, !x.2) := by
  have hS : mirror m (swapGen m, 1) = (swapGen m, 1) := by
    simp [mirror, swapGen]
    exact inv_swapGen m
  have h : ∀ g, mirror m (gen m g) = (gen m !g)⁻¹ := by
    intro g
    have h2 := congrArg Prod.fst hS
    cases g <;>
      simp [mirror, gen, rot, rotPow, swapGen] at h2 ⊢
  obtain ⟨g, _ | _⟩ := x <;> simp [letter, map_inv, h]

/-- The number of changes of the generator inside a word. -/
def changes : List (Bool × Bool) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: L => changes (y :: L) + if x.1 = y.1 then 0 else 1

/-- A reduced word has at most one syllable more than changes of the generator. -/
theorem negSyllables_add_le (L : List (Bool × Bool)) (hL : IsReduced L) :
    negSyllables L + negSyllables (L.map fun x => (!x.1, !x.2)) ≤ changes L + 1 := by
  induction L with
  | nil => simp [negSyllables]
  | cons x L ih =>
    cases L with
    | nil => obtain ⟨g, _ | _⟩ := x <;> simp [negSyllables, changes]
    | cons y L =>
      obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 hL
      have := ih hc
      obtain ⟨_ | _, _ | _⟩ := x <;> obtain ⟨_ | _, _ | _⟩ := y <;>
        simp [negSyllables, changes] at hxy this ⊢ <;> omega

/-- The product over the first indices of a shifted periodic word. -/
theorem value_shift_eq_one {n : ℕ} {f : ℕ → Bool × Bool} (hf : ∀ i, f (i + n) = f i)
    (h : value m ((List.range n).map f) = 1) (k : ℕ) :
    value m ((List.range n).map fun i => f (i + k)) = 1 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases n with _ | n
    · simp
    have h1 : value m ((List.range (n + 1)).map fun i => f (i + k)) =
        letter m (f k) * value m ((List.range n).map fun i => f (i + (k + 1))) := by
      rw [List.range_succ_eq_map, List.map_cons, value_cons, List.map_map]
      simp [Function.comp_def, Nat.succ_eq_add_one, add_comm 1 k, add_assoc]
    have h2 : value m ((List.range (n + 1)).map fun i => f (i + (k + 1))) =
        value m ((List.range n).map fun i => f (i + (k + 1))) * letter m (f k) := by
      rw [List.range_succ, List.map_append, value_append, List.map_singleton, value_cons,
        value_nil, mul_one, show n + (k + 1) = k + (n + 1) by omega, hf]
    rw [h2]
    rw [h1] at ih
    exact mul_eq_one_comm.1 ih

/-- **A cyclically reduced relation changes its generator at least `2 m` times.** -/
theorem two_mul_le_card_turns [NeZero m] {n : ℕ} (hn : 0 < n) {f : ℕ → Bool × Bool}
    (hf : ∀ i, f (i + n) = f i) (hred : ∀ i, f (i + 1) ≠ ((f i).1, !(f i).2))
    (h : value m ((List.range n).map f) = 1) :
    2 * m ≤ ((Finset.range n).filter fun i => (f i).1 ≠ (f (i + 1)).1).card := by
  have hchain : ∀ (k j : ℕ), IsReduced ((List.range k).map fun i => f (i + j)) := fun k j => by
    simp only [IsReduced, List.isChain_iff_getElem, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range]
    intro i _
    rw [show i + 1 + j = i + j + 1 by omega]
    exact hred _
  have hlow : ∀ (k j : ℕ), value m ((List.range (k + 1)).map fun i => f (i + j)) = 1 →
      2 * m ≤ changes ((List.range (k + 1)).map fun i => f (i + j)) + 1 := by
    intro k j hv
    refine le_trans ?_ (negSyllables_add_le _ (hchain _ _))
    set L := (List.range (k + 1)).map fun i => f (i + j)
    have hne : L ≠ [] := by simp [L]
    have h1 : m ≤ negSyllables L := by
      by_contra hc
      exact hne ((eq_nil_of_value_mul_garside_pow m L 0 (by omega) (by simpa using hv)).2
        (hchain _ _))
    have h2 : m ≤ negSyllables (L.map fun x => (!x.1, !x.2)) := by
      by_contra hc
      have hv' : value m (L.map fun x => (!x.1, !x.2)) = 1 := by
        rw [value, List.map_map, show letter m ∘ (fun x => (!x.1, !x.2)) = mirror m ∘ letter m
          from funext fun x => (mirror_letter m x).symm, ← List.map_map, ← map_list_prod]
        exact (congrArg (mirror m) hv).trans (map_one _)
      have hred' : IsReduced (L.map fun x => (!x.1, !x.2)) := by
        refine (List.isChain_map _).2 ((hchain _ _).imp fun x y hxy he => hxy ?_)
        obtain ⟨_ | _, _ | _⟩ := x <;> obtain ⟨_ | _, _ | _⟩ := y <;> simp at he ⊢
      have := (eq_nil_of_value_mul_garside_pow m _ 0 (by omega) (by simpa using hv')).2 hred'
      exact hne (List.map_eq_nil_iff.1 this)
    omega
  have hchanges : ∀ (k j : ℕ), changes ((List.range (k + 1)).map fun i => f (i + j)) =
      ((Finset.range k).filter fun i => (f (i + j)).1 ≠ (f (i + j + 1)).1).card := by
    intro k
    induction k with
    | zero => simp [changes]
    | succ k ih =>
      intro j
      have hshift : ∀ i, f (i + 1 + j) = f (i + (j + 1)) := fun i => by
        rw [show i + 1 + j = i + (j + 1) by omega]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map,
        show ((fun i => f (i + j)) ∘ Nat.succ) = fun i => f (i + (j + 1)) from funext hshift]
      have hcons : (List.range (k + 1)).map (fun i => f (i + (j + 1))) =
          f (0 + (j + 1)) :: ((List.range k).map fun i => f (i + 1 + (j + 1))) := by
        simp [List.range_succ_eq_map, Function.comp_def]
      rw [hcons, changes, ← hcons, ih]
      have hr : Finset.range (k + 1) = insert 0 ((Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩) :=
        Finset.ext fun i => by cases i <;> simp
      rw [hr, Finset.filter_insert, Finset.filter_map]
      simp only [Nat.zero_add, Function.comp_def, Function.Embedding.coeFn_mk,
        Nat.succ_eq_add_one, hshift]
      split_ifs <;> simp_all [add_assoc, add_comm 1 j]
  by_cases hturn : ∃ j < n, (f j).1 ≠ (f (j + 1)).1
  · obtain ⟨j, -, hj⟩ := hturn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h' := hlow k (j + 1) (value_shift_eq_one m hf h (j + 1))
    rw [hchanges] at h'
    let p : ℕ → Prop := fun i => (f i).1 ≠ (f (i + 1)).1
    have hp : Function.Periodic p (k + 1) := fun i => by
      simp only [p, show i + (k + 1) + 1 = i + 1 + (k + 1) by omega, hf]
    have hc := Nat.filter_Ico_card_eq_of_periodic (j + 1) (k + 1) p hp
    rw [Nat.count_eq_card_filter_range] at hc
    refine h'.trans (le_of_le_of_eq ?_ hc)
    have hlast : p (k + (j + 1)) := by
      have h2 := hp j
      rw [show k + (j + 1) = j + (k + 1) by omega, h2]
      exact hj
    calc _ = (insert (k + (j + 1)) (((Finset.range k).filter fun i => p (i + (j + 1))).map
          (addRightEmbedding (j + 1)))).card := by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
      _ ≤ _ := Finset.card_le_card fun i hi => by
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
              addRightEmbedding_apply, Finset.mem_Ico] at hi ⊢
            rcases hi with rfl | ⟨a, ⟨ha, hpa⟩, rfl⟩
            · exact ⟨⟨by omega, by omega⟩, hlast⟩
            · exact ⟨⟨by omega, by omega⟩, hpa⟩
  · push Not at hturn
    have hper : ∀ i, (f i).1 = (f (i + 1)).1 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        rcases lt_or_ge i n with hi | hi
        · exact hturn i hi
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
          rw [show n + a + 1 = a + 1 + n by omega, hf, add_comm n a, hf]
          exact ih a (by omega)
    have hconst : ∀ i, f i = f 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← ih]
        refine Prod.ext (hper i).symm ?_
        by_contra hne
        exact hred i (Prod.ext (hper i).symm (Bool.eq_not.2 hne))
    exfalso
    have h2 : ∀ k, (value m ((List.range k).map f)).2.toAdd = signed (f 0).2 k := by
      intro k
      induction k with
      | zero => cases (f 0).2 <;> simp [signed]
      | succ k ih =>
        rw [List.range_succ, List.map_append, value_append, Prod.snd_mul, toAdd_mul, ih,
          List.map_singleton, value_cons, value_nil, mul_one, hconst k]
        obtain ⟨g, _ | _⟩ := f 0 <;> simp [letter, gen, signed, add_comm]
    have h3 := h2 n
    rw [h] at h3
    cases he : (f 0).2 <;> simp [signed, he] at h3 <;> omega

end DihedralSyllable

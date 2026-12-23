import Canon.Lemmas.TemperleyLieb.WordStack

/-!
# The plat closure of a word in the Temperley–Lieb generators

On `2n` strands the product `e_0 e_2 ⋯ e_{2n-2}` of the generators at the even places is the
diagram with `n` caps above `n` cups. Stacking a word `T` in the generators between two copies of
this product closes the word as a plat: the strands `2j` and `2j + 1` are joined above and below
the word. The closed loops that appear are the circles of the plat closure of `T`.

## Main definitions

* `Braid.capWord n`: the word `0, 2, …, 2n - 2`.
* `Braid.platLoops n T`: the number of circles of the plat closure of the word `T` in the
  Temperley–Lieb generators on `2n` strands.

## Main statements

* `Braid.wordMatrix_capWord_apply`: the colourings compatible with the diagram of `capWord n`.
* `Braid.two_pow_platLoops`: the colourings with two colours of the points between the letters of
  a word that are compatible with its generators and with the caps and the cups number
  `2 ^ platLoops n T`.
* `Braid.capWord_mul_word_mul_capWord`: in the Temperley–Lieb algebra with loop value `δ`,
  `W * X * W = δ ^ platLoops n T • W`, where `W` is the product of the generators of `capWord n`
  and `X` that of the generators of `T`.
-/

open TemperleyLiebB

namespace Braid

variable {C : Type*}

/-- A colouring `a` of the bottom points and a colouring `z` of the top points of the generator
`e_i` on `N` strands give one colour to the two ends of each of its arcs: `a` takes one value at
`i` and `i + 1`, so does `z`, and the two agree elsewhere. -/
def LetterCompat (N i : ℕ) (a z : Fin N → C) : Prop :=
  (∀ p q : Fin N, (p : ℕ) = i → (q : ℕ) = i + 1 → a p = a q ∧ z p = z q) ∧
    ∀ p : Fin N, (p : ℕ) ≠ i → (p : ℕ) ≠ i + 1 → a p = z p

open Classical in
/-- The colouring matrix of the generator `e_i` has the entry `1` at the pairs of colourings
that are compatible with it. -/
theorem colMatrix_cupCapOrId_apply {N i : ℕ} (h : i + 1 < N) (a z : Fin N → C) :
    colMatrix C (Diagram.cupCapOrId N i).1 a z = if LetterCompat N i a z then 1 else 0 := by
  rw [Diagram.cupCapOrId_of_lt h]
  unfold colMatrix wt
  have hi : i < N := by omega
  have e : Compat (Diagram.cupCap i h).1 (Sum.elim a z) ↔ LetterCompat N i a z := by
    rw [show (Diagram.cupCap i h).1 = cupCapPartner i h from rfl,
      compat_cupCap_iff (isPairing_cupCapPartner i h) (isCupCapAt_cupCapPartner i h)]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      refine ⟨fun p q hp hq => ?_, h3⟩
      have ep : p = ⟨i, hi⟩ := Fin.ext hp
      have eq : q = ⟨i + 1, h⟩ := Fin.ext hq
      rw [ep, eq]
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h, (h1 ⟨i, hi⟩ ⟨i + 1, h⟩ rfl rfl).1, (h1 ⟨i, hi⟩ ⟨i + 1, h⟩ rfl rfl).2, h3⟩
  by_cases hc : LetterCompat N i a z
  · rw [if_pos hc, if_pos (e.2 hc)]
  · rw [if_neg hc, if_neg fun h' => hc (e.1 h')]

/-- A sum of products of two indicators that are both `1` at one index at most. -/
theorem sum_ite_mul_ite_eq {ι : Type*} [Fintype ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (b₀ : ι) (R : Prop) [Decidable R] (h : ∀ b, P b ∧ Q b ↔ b = b₀ ∧ R) :
    ∑ b, (if P b then 1 else 0) * (if Q b then 1 else 0) = if R then (1 : ℕ) else 0 := by
  classical
  have e : ∀ b, (if P b then 1 else 0) * (if Q b then 1 else 0) =
      if b = b₀ then (if R then (1 : ℕ) else 0) else 0 := by
    intro b
    by_cases hb : b = b₀
    · rw [if_pos hb]
      by_cases hR : R
      · have := (h b).2 ⟨hb, hR⟩
        rw [if_pos this.1, if_pos this.2, if_pos hR]
      · rw [if_neg hR]
        by_cases hP : P b
        · rw [if_pos hP, if_neg fun hQ => hR ((h b).1 ⟨hP, hQ⟩).2]
        · rw [if_neg hP, zero_mul]
    · rw [if_neg hb]
      by_cases hP : P b
      · rw [if_pos hP, if_neg fun hQ => hb ((h b).1 ⟨hP, hQ⟩).1]
      · rw [if_neg hP, zero_mul]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The word `0, 2, …, 2n - 2` in the Temperley–Lieb generators on `2n` strands: the product of
its generators is the diagram of `n` caps above `n` cups. -/
def capWord (n : ℕ) : List ℕ :=
  (List.range n).map (2 * ·)

/-- A colouring of `2n` points in a row that gives one colour to the points `2j` and `2j + 1`,
for every `j`. -/
def IsPairColouring {n : ℕ} (a : Fin (2 * n) → C) : Prop :=
  ∀ p q : Fin (2 * n), (p : ℕ) / 2 = (q : ℕ) / 2 → a p = a q

section matrix

variable [Fintype C] [DecidableEq C]

open Classical in
/-- The colourings compatible with the product of the first `J` generators at the even places:
each of the first `J` pairs of points has one colour at the bottom and one colour at the top,
and the other points have the same colour at the bottom and at the top. -/
theorem wordMatrix_map_range_apply (n : ℕ) {J : ℕ} (hJ : J ≤ n) (a z : Fin (2 * n) → C) :
    wordMatrix C (2 * n) ((List.range J).map (2 * ·)) a z =
      if (∀ p q : Fin (2 * n), (p : ℕ) / 2 = (q : ℕ) / 2 → (p : ℕ) / 2 < J →
          a p = a q ∧ z p = z q) ∧ ∀ p : Fin (2 * n), J ≤ (p : ℕ) / 2 → a p = z p
      then 1 else 0 := by
  induction J generalizing a z with
  | zero =>
    rw [List.range_zero, List.map_nil, wordMatrix_nil, Matrix.one_apply]
    by_cases h : a = z
    · rw [if_pos h, if_pos]
      exact ⟨fun p q _ hp => absurd hp (Nat.not_lt_zero _), fun p _ => congrFun h p⟩
    · rw [if_neg h, if_neg]
      rintro ⟨-, h'⟩
      exact h (funext fun p => h' p (Nat.zero_le _))
  | succ J ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, wordMatrix_append,
      Matrix.mul_apply]
    have h1 : wordMatrix C (2 * n) [2 * J] =
        colMatrix C (Diagram.cupCapOrId (2 * n) (2 * J)).1 := by
      rw [wordMatrix_cons, wordMatrix_nil, Matrix.one_mul]
    simp only [h1, colMatrix_cupCapOrId_apply (show 2 * J + 1 < 2 * n by omega),
      ih (by omega)]
    refine sum_ite_mul_ite_eq _ _ (fun p : Fin (2 * n) => if (p : ℕ) / 2 = J then z p else a p) _
      fun b => ?_
    constructor
    · rintro ⟨⟨hL1, hL2⟩, hc1, hc2⟩
      have hb : b = fun p : Fin (2 * n) => if (p : ℕ) / 2 = J then z p else a p := by
        funext p
        by_cases hp : (p : ℕ) / 2 = J
        · rw [if_pos hp]
          exact hc2 p (by omega)
        · rw [if_neg hp]
          exact (hL2 p (by omega) (by omega)).symm
      refine ⟨hb, fun p q hpq hp => ?_, fun p hp => ?_⟩
      · by_cases hpJ : (p : ℕ) / 2 = J
        · have hzp := hc2 p (by omega)
          have hzq := hc2 q (by omega)
          rcases Nat.lt_trichotomy (p : ℕ) (q : ℕ) with hlt | heq | hgt
          · have := hL1 p q (by omega) (by omega)
            exact ⟨this.1, by rw [← hzp, ← hzq]; exact this.2⟩
          · obtain rfl : p = q := Fin.ext heq
            exact ⟨rfl, rfl⟩
          · have := hL1 q p (by omega) (by omega)
            exact ⟨this.1.symm, by rw [← hzp, ← hzq]; exact this.2.symm⟩
        · have := hc1 p q hpq (by omega)
          rw [← hL2 p (by omega) (by omega), ← hL2 q (by omega) (by omega)] at this
          exact this
      · rw [hL2 p (by omega) (by omega)]
        exact hc2 p (by omega)
    · rintro ⟨rfl, hc1, hc2⟩
      refine ⟨⟨fun p q hp hq => ?_, fun p hp hp' => ?_⟩, fun p q hpq hp => ?_, fun p hp => ?_⟩
      all_goals beta_reduce
      · have := hc1 p q (by omega) (by omega)
        rw [if_pos (by omega), if_pos (by omega)]
        exact this
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
        exact hc1 p q hpq (by omega)
      · by_cases hpJ : (p : ℕ) / 2 = J
        · rw [if_pos hpJ]
        · rw [if_neg hpJ]
          exact hc2 p (by omega)

open Classical in
/-- The colourings compatible with the diagram of `capWord n`: all pairs of a colouring of the
bottom points and a colouring of the top points that each give one colour to the points `2j`
and `2j + 1`. -/
theorem wordMatrix_capWord_apply (n : ℕ) (a z : Fin (2 * n) → C) :
    wordMatrix C (2 * n) (capWord n) a z =
      (if IsPairColouring a then 1 else 0) * (if IsPairColouring z then 1 else 0) := by
  rw [capWord, wordMatrix_map_range_apply n le_rfl]
  have e : ((∀ p q : Fin (2 * n), (p : ℕ) / 2 = (q : ℕ) / 2 → (p : ℕ) / 2 < n →
      a p = a q ∧ z p = z q) ∧ ∀ p : Fin (2 * n), n ≤ (p : ℕ) / 2 → a p = z p) ↔
      IsPairColouring a ∧ IsPairColouring z := by
    constructor
    · rintro ⟨h, -⟩
      exact ⟨fun p q hpq => (h p q hpq (by omega)).1, fun p q hpq => (h p q hpq (by omega)).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun p q hpq _ => ⟨h1 p q hpq, h2 p q hpq⟩, fun p hp => absurd p.isLt (by omega)⟩
  by_cases ha : IsPairColouring a <;> by_cases hz : IsPairColouring z <;> simp [e, ha, hz]

end matrix

/-- The number of circles of the plat closure of a word `T` in the Temperley–Lieb generators on
`2n` strands: the number of closed loops that appear when the generators `e_0, e_2, …, e_{2n-2}`,
then the generators of `T`, then again `e_0, e_2, …, e_{2n-2}` are stacked, the first on top. The
caps and the cups of the two outer layers join the strands `2j` and `2j + 1` above and below the
word. -/
def platLoops (n : ℕ) (T : List (Fin (2 * n - 1))) : ℕ :=
  (wordStack (2 * n) (capWord n ++ T.map Fin.val ++ capWord n)).2

open Classical in
/-- The colouring matrix of a word stacked between two copies of `capWord n` is a multiple of
the colouring matrix of `capWord n`. -/
theorem wordMatrix_capWord_append_append [Fintype C] [DecidableEq C] (n : ℕ) (T : List ℕ) :
    wordMatrix C (2 * n) (capWord n ++ T ++ capWord n) =
      (∑ a, ∑ z, (if IsPairColouring a then 1 else 0) * wordMatrix C (2 * n) T a z *
        (if IsPairColouring z then 1 else 0)) • wordMatrix C (2 * n) (capWord n) := by
  ext a z
  rw [wordMatrix_append, wordMatrix_append, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    wordMatrix_capWord_apply, Finset.sum_mul]
  simp only [Matrix.mul_apply, wordMatrix_capWord_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The diagram of `capWord n` is obtained without closing a loop. -/
theorem wordStack_capWord_snd (n : ℕ) : (wordStack (2 * n) (capWord n)).2 = 0 := by
  classical
  have h := congrFun (congrFun (wordMatrix_eq Bool (2 * n) (capWord n)) fun _ => true)
    fun _ => true
  have hp : IsPairColouring fun _ : Fin (2 * n) => true := fun _ _ _ => rfl
  rw [wordMatrix_capWord_apply, Matrix.smul_apply, colMatrix_const, if_pos hp,
    Fintype.card_bool] at h
  have h' : 2 ^ (wordStack (2 * n) (capWord n)).2 = 2 ^ 0 := by simpa using h.symm
  exact Nat.pow_right_injective (le_refl 2) h'

open Classical in
/-- **Counting the circles of a plat closure by colourings.** The number of ways to colour with
two colours the points between the letters of a word in the Temperley–Lieb generators, so that
every arc of a generator has one colour and the points `2j`, `2j + 1` have one colour above and
below the word, is two to the number of circles of the plat closure of the word. -/
theorem two_pow_platLoops (n : ℕ) (T : List (Fin (2 * n - 1))) :
    2 ^ platLoops n T = ∑ a : Fin (2 * n) → Bool, ∑ z : Fin (2 * n) → Bool,
      (if IsPairColouring a then 1 else 0) * wordMatrix Bool (2 * n) (T.map Fin.val) a z *
        (if IsPairColouring z then 1 else 0) := by
  have h := congrFun (congrFun (wordMatrix_capWord_append_append (C := Bool) n (T.map Fin.val))
    fun _ => true) fun _ => true
  have hp : IsPairColouring fun _ : Fin (2 * n) => true := fun _ _ _ => rfl
  rw [wordMatrix_eq, Matrix.smul_apply, Matrix.smul_apply, colMatrix_const,
    wordMatrix_capWord_apply, if_pos hp, Fintype.card_bool] at h
  simpa [platLoops] using h

/-- Stacking a word between two copies of `capWord n` gives back the diagram of `capWord n`. -/
theorem wordStack_capWord_append_append_fst (n : ℕ) (T : List (Fin (2 * n - 1))) :
    (wordStack (2 * n) (capWord n ++ T.map Fin.val ++ capWord n)).1 =
      (wordStack (2 * n) (capWord n)).1 := by
  classical
  have h := wordMatrix_capWord_append_append (C := Bool) n (T.map Fin.val)
  rw [← two_pow_platLoops, wordMatrix_eq, wordMatrix_eq Bool (2 * n) (capWord n),
    wordStack_capWord_snd, pow_zero, one_smul, Fintype.card_bool] at h
  refine Diagram.ext (colMatrix_injective (Diagram.isPairing _) (Diagram.isPairing _) ?_)
  ext a z
  have h2 := congrFun (congrFun h a) z
  simp only [Matrix.smul_apply, smul_eq_mul] at h2
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h2

universe u

/-- **The plat closure of a word in the Temperley–Lieb algebra.** Let `W` be the product
`e_0 e_2 ⋯ e_{2n-2}` of the generators at the even places in the Temperley–Lieb algebra on `2n`
strands with loop value `δ`, and let `X` be the product of the generators of a word `T`. Then
`W * X * W = δ ^ platLoops n T • W`: each circle of the plat closure of `T` gives a factor
`δ`. -/
theorem capWord_mul_word_mul_capWord (k : Type u) [CommRing k] (δ : k) (n : ℕ)
    (T : List (Fin (2 * n - 1))) :
    ((capWord n).map (TL.genOrOne k δ (2 * n))).prod *
        (T.map fun i : Fin (2 * n - 1) => TL.genOrOne k δ (2 * n) i.val).prod *
        ((capWord n).map (TL.genOrOne k δ (2 * n))).prod =
      δ ^ platLoops n T • ((capWord n).map (TL.genOrOne k δ (2 * n))).prod := by
  have e : (T.map fun i : Fin (2 * n - 1) => TL.genOrOne k δ (2 * n) i.val) =
      (T.map Fin.val).map (TL.genOrOne k δ (2 * n)) := by
    rw [List.map_map]
    rfl
  rw [e, ← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append,
    TL.prod_genOrOne, TL.prod_genOrOne, wordStack_capWord_append_append_fst,
    wordStack_capWord_snd, pow_zero, one_smul]
  rfl

end Braid

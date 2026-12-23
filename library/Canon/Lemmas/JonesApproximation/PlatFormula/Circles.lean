import Canon.Lemmas.JonesApproximation.PlatFormula.CapWord
import Canon.Lemmas.JonesApproximation.PlatFormula.Picture
import Canon.Lemmas.JonesApproximation.PlatFormula.StateSum

/-!
# The circles of a state of a plat closure

A state of the plat closure of a braid word on `2n` strands smooths the crossing of each letter
horizontally or vertically; the letters smoothed horizontally form a word in the generators of
the Temperley–Lieb algebra. This file shows that the circles of the state are as many as the
circles of the plat closure of that word, `Braid.platLoops`.

The closed curves of the smoothed picture are counted by their colourings with two colours. A
colouring of the picture that is constant along the curves is a chain of colourings of the
lines, one colouring of `2n` points for each line, in which the first and the last give one
colour to the points `2j` and `2j + 1` and two consecutive ones are compatible with the
smoothing of the letter between their lines.

## Main definitions

* `Braid.PlatModel.IsChain w hz c`: the colourings `c 0, …, c w.length` of the lines form a
  chain for the smoothing `hz`.

## Main statements

* `Matrix.reverse_ofFn_prod_apply`: an entry of a product of matrices as a sum over the chains
  of indices.
* `TemperleyLiebB.wordMatrix_stateWord`: the colouring matrix of the word of a state as a
  product over all the letters of the braid word.
* `Braid.PlatModel.card_invariant_eq_card_isChain`: the colourings of the smoothed picture that
  are constant along the curves are as many as the chains.
* `Braid.numCircles_platClosure_eq_platLoops`: the circles of a state of the plat closure of a
  braid word are as many as the circles of the plat closure of the word of the state.
-/

open TemperleyLiebB JonesApproximation

/-- An entry of the product of the matrices `M (m - 1), …, M 0`, in this order, is the sum over
the chains `c 0, …, c m` of indices from the column index to the row index of the products of
the entries of `M l` at `(c (l + 1), c l)`. -/
theorem Matrix.reverse_ofFn_prod_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (M : Fin m → Matrix ι ι ℕ) (a z : ι) :
    (List.ofFn M).reverse.prod a z = ∑ c : Fin (m + 1) → ι, (if c 0 = z then 1 else 0) *
      (if c (Fin.last m) = a then 1 else 0) * ∏ l : Fin m, M l (c l.succ) (c l.castSucc) := by
  induction m generalizing a z with
  | zero =>
    rw [List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply,
      ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [eq_comm]
  | succ m ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (m + 2) => ι).sum_comp, Fintype.sum_prod_type]
    simp only [ih, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      Fin.castSucc_zero, Finset.sum_mul]
    have h1 : ∀ (x : ι) (c : Fin (m + 1) → ι),
        (Fin.cons x c : Fin (m + 2) → ι) (Fin.last (m + 1)) = c (Fin.last m) := by
      intro x c
      rw [← Fin.succ_last, Fin.cons_succ]
    have h2 : ∀ (x : ι) (c : Fin (m + 1) → ι) (i : Fin m),
        (Fin.cons x c : Fin (m + 2) → ι) i.succ.castSucc = c i.castSucc := by
      intro x c i
      rw [← Fin.succ_castSucc, Fin.cons_succ]
    simp only [h1, h2]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (c 0), Finset.sum_eq_single z]
    · simp only [if_true, one_mul]
      ring
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The colouring matrix of the word of a state of a braid word is the product, over all the
letters of the braid word from the last to the first, of the colouring matrix of the generator
of the letter, if the state smooths the letter to a cup over a cap, and of the identity matrix
otherwise. -/
theorem TemperleyLiebB.wordMatrix_stateWord (C : Type*) [Fintype C] [DecidableEq C] {N m : ℕ}
    (w : List (Fin m × Bool)) (s : Fin w.length → Bool) :
    wordMatrix C N ((stateWord w s).map Fin.val) =
      (List.ofFn fun l : Fin w.length => if s l = (w.get l).2 then
        colMatrix C (Diagram.cupCapOrId N (w.get l).1.val).1 else 1).reverse.prod := by
  induction w with
  | nil => simp [stateWord_nil, wordMatrix_nil]
  | cons x w ih =>
    rw [stateWord_cons, List.map_append, wordMatrix_append, ih, List.ofFn_succ, List.reverse_cons,
      List.prod_append, List.prod_singleton]
    congr 1
    by_cases h : s 0 = x.2
    · simp [h, wordMatrix_cons, wordMatrix_nil]
    · simp [h, wordMatrix_nil]

namespace Braid.PlatModel

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool)) (hz : ℕ → Bool)

/-- The colourings `c 0, …, c w.length` of the lines of the picture of a plat closure, each a
colouring of the `2n` points of a line, form a chain for the smoothing `hz`: the first and the
last give one colour to the points `2j` and `2j + 1`, and at every level the colourings of the
line below and of the line above are compatible with the generator of the letter, if the level
is smoothed horizontally, and equal otherwise. -/
def IsChain (c : Fin (w.length + 1) → Fin (2 * n) → Bool) : Prop :=
  IsPairColouring (c 0) ∧ IsPairColouring (c (Fin.last w.length)) ∧
    ∀ l : Fin w.length,
      if hz l.val = true then LetterCompat (2 * n) (w.get l).1.val (c l.succ) (c l.castSucc)
      else c l.succ = c l.castSucc

/-- Two positions in the same pair are equal or partners. -/
theorem eq_or_eq_platMate_of_div_two_eq {p q : ℕ} (h : p / 2 = q / 2) :
    q = p ∨ q = platMate p := by
  unfold platMate
  split_ifs <;> omega

variable {w hz}

/-- A colouring of the lines of the picture is a chain exactly if it has the same value at the
two ends of every piece of curve of the smoothed picture. -/
theorem isChain_iff (Γ : ℕ → ℕ → Bool) :
    IsChain w hz (fun l p => Γ l.val p.val) ↔
      ∀ x : PlatPoint w, Γ (x.across hz).1.1 (x.across hz).1.2.1 = Γ x.1.1 x.1.2.1 := by
  constructor
  · rintro ⟨htop, hbot, hlayer⟩ ⟨⟨l, p, s⟩, hx⟩
    obtain ⟨hl, hp⟩ := (mem_platPoints w _).1 hx
    simp only at hl hp
    change Γ (smoothAcross w hz (l, p, s)).1 (smoothAcross w hz (l, p, s)).2.1 = Γ l p
    cases s
    · cases l with
      | zero =>
        rw [smoothAcross_cap]
        exact htop ⟨platMate p, platMate_lt hp⟩ ⟨p, hp⟩ (platMate_div_two p)
      | succ l =>
        have hl' : l < w.length := by omega
        have hi : (w[l]).1.val + 1 < 2 * n := by have := (w[l]).1.isLt; omega
        have hL := hlayer ⟨l, hl'⟩
        rw [smoothAcross_above w hz hl']
        by_cases hh : hz l = true
        · rw [if_pos hh] at hL
          obtain ⟨hL1, hL2⟩ := hL
          have h12 := hL1 ⟨(w[l]).1.val, by omega⟩ ⟨(w[l]).1.val + 1, hi⟩ rfl rfl
          split_ifs with h3 h4
          · rw [h3.2]
            exact h12.1.symm
          · rw [h4.2, Nat.add_sub_cancel]
            exact h12.1
          · have hp1 : p ≠ (w[l]).1.val := fun e => h3 ⟨hh, e⟩
            have hp2 : p ≠ (w[l]).1.val + 1 := fun e => h4 ⟨hh, e⟩
            exact (hL2 ⟨p, hp⟩ hp1 hp2).symm
        · rw [if_neg hh] at hL
          rw [if_neg fun h => hh h.1, if_neg fun h => hh h.1]
          exact (congrFun hL ⟨p, hp⟩).symm
    · by_cases hl' : l < w.length
      · have hi : (w[l]).1.val + 1 < 2 * n := by have := (w[l]).1.isLt; omega
        have hL := hlayer ⟨l, hl'⟩
        rw [smoothAcross_below w hz hl']
        by_cases hh : hz l = true
        · rw [if_pos hh] at hL
          obtain ⟨hL1, hL2⟩ := hL
          have h12 := hL1 ⟨(w[l]).1.val, by omega⟩ ⟨(w[l]).1.val + 1, hi⟩ rfl rfl
          split_ifs with h3 h4
          · rw [h3.2]
            exact h12.2.symm
          · rw [h4.2, Nat.add_sub_cancel]
            exact h12.2
          · have hp1 : p ≠ (w[l]).1.val := fun e => h3 ⟨hh, e⟩
            have hp2 : p ≠ (w[l]).1.val + 1 := fun e => h4 ⟨hh, e⟩
            exact hL2 ⟨p, hp⟩ hp1 hp2
        · rw [if_neg hh] at hL
          rw [if_neg fun h => hh h.1, if_neg fun h => hh h.1]
          exact congrFun hL ⟨p, hp⟩
      · have hlw : l = w.length := by omega
        subst hlw
        rw [smoothAcross_cup w hz le_rfl]
        exact hbot ⟨platMate p, platMate_lt hp⟩ ⟨p, hp⟩ (platMate_div_two p)
  · intro h
    have hraw : ∀ (l p : ℕ) (s : Bool), l ≤ w.length → p < 2 * n →
        Γ (smoothAcross w hz (l, p, s)).1 (smoothAcross w hz (l, p, s)).2.1 = Γ l p :=
      fun l p s hl hp => h ⟨(l, p, s), mk_mem_platPoints w s hl hp⟩
    refine ⟨fun p q hpq => ?_, fun p q hpq => ?_, fun l => ?_⟩
    · rcases eq_or_eq_platMate_of_div_two_eq hpq with e | e
      · rw [Fin.ext e]
      · have h1 := hraw 0 p.val false (Nat.zero_le _) p.isLt
        rw [smoothAcross_cap] at h1
        change Γ 0 p.val = Γ 0 q.val
        rw [e]
        exact h1.symm
    · rcases eq_or_eq_platMate_of_div_two_eq hpq with e | e
      · rw [Fin.ext e]
      · have h1 := hraw w.length p.val true le_rfl p.isLt
        rw [smoothAcross_cup w hz le_rfl] at h1
        change Γ w.length p.val = Γ w.length q.val
        rw [e]
        exact h1.symm
    · have hl := l.isLt
      have hi : (w[l.val]).1.val + 1 < 2 * n := by have := (w[l.val]).1.isLt; omega
      by_cases hh : hz l.val = true
      · rw [if_pos hh]
        refine ⟨fun p q hp hq => ⟨?_, ?_⟩, fun p hp1 hp2 => ?_⟩
        · have h1 := hraw (l.val + 1) (w[l.val]).1.val false (by omega) (by omega)
          rw [smoothAcross_above w hz hl, if_pos ⟨hh, rfl⟩] at h1
          change Γ (l.val + 1) p.val = Γ (l.val + 1) q.val
          rw [hp, hq]
          exact h1.symm
        · have h1 := hraw l.val (w[l.val]).1.val true (by omega) (by omega)
          rw [smoothAcross_below w hz hl, if_pos ⟨hh, rfl⟩] at h1
          change Γ l.val p.val = Γ l.val q.val
          rw [hp, hq]
          exact h1.symm
        · have h1 := hraw l.val p.val true (by omega) p.isLt
          rw [smoothAcross_below w hz hl, if_neg fun h' => hp1 h'.2,
            if_neg fun h' => hp2 h'.2] at h1
          exact h1
      · rw [if_neg hh]
        funext p
        have h1 := hraw l.val p.val true (by omega) p.isLt
        rw [smoothAcross_below w hz hl, if_neg fun h' => hh h'.1, if_neg fun h' => hh h'.1] at h1
        exact h1

variable (w hz)

/-- **Colourings of the smoothed picture are chains.** The colourings with two colours of the
half-edges of the smoothed picture that are constant along the pieces of curve and across the
lines are as many as the chains of colourings of the lines. -/
theorem card_invariant_eq_card_isChain :
    Nat.card {g : PlatPoint w → Bool //
        (∀ x, g (x.across hz) = g x) ∧ ∀ x, g x.flip = g x} =
      Nat.card {c : Fin (w.length + 1) → Fin (2 * n) → Bool // IsChain w hz c} := by
  refine Nat.card_congr
    { toFun := fun g => ⟨fun l p => g.1 ⟨(l.val, p.val, true),
          mk_mem_platPoints w true (Nat.lt_succ_iff.1 l.isLt) p.isLt⟩, ?_⟩
      invFun := fun c => ⟨fun x => c.1 ⟨x.1.1, Nat.lt_succ_of_le ((mem_platPoints w x.1).1 x.2).1⟩
          ⟨x.1.2.1, ((mem_platPoints w x.1).1 x.2).2⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- a colouring of the picture gives a chain
    obtain ⟨g, hg1, hg2⟩ := g
    let Γ : ℕ → ℕ → Bool := fun l p =>
      if h : l ≤ w.length ∧ p < 2 * n then g ⟨(l, p, true), mk_mem_platPoints w true h.1 h.2⟩
      else false
    have hΓ : ∀ x : PlatPoint w, Γ x.1.1 x.1.2.1 = g x := by
      rintro ⟨⟨l, p, s⟩, hx⟩
      obtain ⟨hl, hp⟩ := (mem_platPoints w _).1 hx
      simp only at hl hp
      change (if h : l ≤ w.length ∧ p < 2 * n then
        g ⟨(l, p, true), mk_mem_platPoints w true h.1 h.2⟩ else false) = g ⟨(l, p, s), hx⟩
      rw [dif_pos ⟨hl, hp⟩]
      cases s
      · exact hg2 ⟨(l, p, false), hx⟩
      · rfl
    have e : (fun (l : Fin (w.length + 1)) (p : Fin (2 * n)) => g ⟨(l.val, p.val, true),
        mk_mem_platPoints w true (Nat.lt_succ_iff.1 l.isLt) p.isLt⟩) =
        fun l p => Γ l.val p.val := by
      funext l p
      exact (hΓ ⟨(l.val, p.val, true), _⟩).symm
    change IsChain w hz _
    rw [e, isChain_iff]
    intro x
    rw [hΓ, hΓ, hg1]
  · -- a chain gives a colouring of the picture
    obtain ⟨c, hc⟩ := c
    let Γ : ℕ → ℕ → Bool := fun l p =>
      if h : l < w.length + 1 ∧ p < 2 * n then c ⟨l, h.1⟩ ⟨p, h.2⟩ else false
    have e : c = fun l p => Γ l.val p.val := by
      funext l p
      change c l p = if h : l.val < w.length + 1 ∧ p.val < 2 * n then
        c ⟨l.val, h.1⟩ ⟨p.val, h.2⟩ else false
      rw [dif_pos ⟨l.isLt, p.isLt⟩]
    have hΓ : ∀ x : PlatPoint w, Γ x.1.1 x.1.2.1 =
        c ⟨x.1.1, Nat.lt_succ_of_le ((mem_platPoints w x.1).1 x.2).1⟩
          ⟨x.1.2.1, ((mem_platPoints w x.1).1 x.2).2⟩ := fun x =>
      dif_pos ⟨Nat.lt_succ_of_le ((mem_platPoints w x.1).1 x.2).1, ((mem_platPoints w x.1).1 x.2).2⟩
    rw [e, isChain_iff] at hc
    refine ⟨fun x => ?_, fun x => rfl⟩
    change c _ _ = c _ _
    rw [← hΓ, ← hΓ]
    exact hc x
  · rintro ⟨g, hg1, hg2⟩
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨⟨l, p, s⟩, hx⟩ := x
    cases s
    · exact hg2 ⟨(l, p, false), hx⟩
    · rfl
  · rintro ⟨c, hc⟩
    rfl

/-- A double sum against the indicators of two coordinates of the index of an inner sum. -/
theorem sum_sum_mul_sum_ite {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A Z : ι → ℕ) (f g : κ → ι) (F : κ → ℕ) :
    ∑ a, ∑ z, A a * (∑ c, (if f c = z then 1 else 0) * (if g c = a then 1 else 0) * F c) * Z z =
      ∑ c, A (g c) * F c * Z (f c) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (g c), Finset.sum_eq_single (f c)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
/-- The indicator of the chains for the smoothing of a state is the product of the entries, at
consecutive colourings, of the colouring matrices of the levels, times the indicators of the
two conditions at the ends. -/
theorem ite_isChain (s : (platClosure n w).State) (c : Fin (w.length + 1) → Fin (2 * n) → Bool) :
    (if IsChain w (horizontal w s) c then 1 else 0) =
      (if IsPairColouring (c (Fin.last w.length)) then 1 else 0) *
        (∏ l : Fin w.length, (if s l = (w.get l).2 then
          colMatrix Bool (Diagram.cupCapOrId (2 * n) (w.get l).1.val).1
          else (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℕ))
            (c l.succ) (c l.castSucc)) *
        (if IsPairColouring (c 0) then 1 else 0) := by
  have hM : ∀ l : Fin w.length, (if s l = (w.get l).2 then
      colMatrix Bool (Diagram.cupCapOrId (2 * n) (w.get l).1.val).1
      else (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℕ)) (c l.succ) (c l.castSucc) =
      if (if horizontal w s l.val = true then
        LetterCompat (2 * n) (w.get l).1.val (c l.succ) (c l.castSucc)
        else c l.succ = c l.castSucc) then 1 else 0 := by
    intro l
    have hi : (w.get l).1.val + 1 < 2 * n := by have := (w.get l).1.isLt; omega
    by_cases h : s l = (w.get l).2
    · have hP : (if horizontal w s l.val = true then
          LetterCompat (2 * n) (w.get l).1.val (c l.succ) (c l.castSucc)
          else c l.succ = c l.castSucc) =
          LetterCompat (2 * n) (w.get l).1.val (c l.succ) (c l.castSucc) :=
        if_pos ((horizontal_eq_true_iff w s l).2 h)
      simp only [hP, if_pos h, colMatrix_cupCapOrId_apply hi]
    · have hP : (if horizontal w s l.val = true then
          LetterCompat (2 * n) (w.get l).1.val (c l.succ) (c l.castSucc)
          else c l.succ = c l.castSucc) = (c l.succ = c l.castSucc) :=
        if_neg fun h' => h ((horizontal_eq_true_iff w s l).1 h')
      simp only [hP, if_neg h, Matrix.one_apply]
  simp only [hM, Finset.prod_boole, Finset.mem_univ, forall_true_left]
  unfold IsChain
  by_cases h1 : IsPairColouring (c 0) <;> by_cases h2 : IsPairColouring (c (Fin.last w.length)) <;>
    by_cases h3 : ∀ l : Fin w.length, if horizontal w s l.val = true then
        LetterCompat (2 * n) (w.get l).1.val (c l.succ) (c l.castSucc)
        else c l.succ = c l.castSucc <;> simp [h1, h2]

open Classical in
/-- The chains of colourings of the lines for the smoothing of a state are counted by the
colouring matrix of the word of the state, summed over the pairs of colourings of the bottom and
of the top line that give one colour to the points `2j` and `2j + 1`. -/
theorem card_isChain (s : (platClosure n w).State) :
    Nat.card {c : Fin (w.length + 1) → Fin (2 * n) → Bool // IsChain w (horizontal w s) c} =
      ∑ a : Fin (2 * n) → Bool, ∑ z : Fin (2 * n) → Bool,
        (if IsPairColouring a then 1 else 0) *
          wordMatrix Bool (2 * n) ((stateWord w s).map Fin.val) a z *
          (if IsPairColouring z then 1 else 0) := by
  rw [wordMatrix_stateWord Bool (N := 2 * n) w s]
  simp only [Matrix.reverse_ofFn_prod_apply]
  rw [sum_sum_mul_sum_ite, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun c _ => ite_isChain w s c

/-- **The circles of a state of a plat closure.** The circles of a state of the plat closure of
a braid word are as many as the circles of the plat closure of the word, in the generators of
the Temperley–Lieb algebra, of the letters that the state smooths to a cup over a cap. -/
theorem _root_.Braid.numCircles_platClosure_eq_platLoops (s : (platClosure n w).State) :
    (platClosure n w).numCircles s = platLoops n (stateWord w s) := by
  classical
  have h1 := StateCircles.card_constant_on_circles (C := Bool)
    (PlatPoint.across (w := w) (horizontal w s)) PlatPoint.flip
  rw [numCircles_across_flip, card_invariant_eq_card_isChain, card_isChain,
    ← two_pow_platLoops, Nat.card_eq_fintype_card, Fintype.card_bool] at h1
  exact Nat.pow_right_injective (le_refl 2) h1.symm

end Braid.PlatModel

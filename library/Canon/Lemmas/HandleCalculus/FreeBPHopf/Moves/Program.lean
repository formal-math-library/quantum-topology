/-
Programs of operations on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Band

/-!
# Programs of operations on layered states

A program is a list of operations and bands with relative positions.  Programs on disjoint rows of
ends commute, and they leave the chords outside their row in place.

## Main definitions

* `HandleCalculus.FreeBP.Piece`, `HandleCalculus.FreeBP.Prog.Fits`: programs between rows.
* `HandleCalculus.FreeBP.LayeredOps.run`: the operation of a program at an offset.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.runProg_comm`: disjoint programs commute.
-/

namespace HandleCalculus.FreeBP

/-- An operation or a band. -/
inductive Piece : Type
  | gen (g : Gen)
  | band (k : ℕ)

namespace Piece

/-- The number of ends that a piece takes. -/
def arity : Piece → ℕ
  | gen g => g.arity
  | band _ => 0

/-- The number of ends that a piece gives. -/
def coarity : Piece → ℕ
  | gen g => g.coarity
  | band k => 2 * k

end Piece

/-- A list of pieces at relative positions. -/
abbrev Prog : Type := List (ℕ × Piece)

namespace Prog

/-- A program takes a row of `a` ends to a row of `b` ends. -/
inductive Fits : ℕ → Prog → ℕ → Prop
  | nil (a : ℕ) : Fits a [] a
  | cons {a b i : ℕ} {P : Piece} {T : Prog} (h : i + P.arity ≤ a)
      (hT : Fits (a + P.coarity - P.arity) T b) : Fits a ((i, P) :: T) b

/-- A program moved to the right. -/
def shift (n : ℕ) (T : Prog) : Prog :=
  T.map fun x => (n + x.1, x.2)

@[simp] theorem shift_nil (n : ℕ) : shift n [] = [] := rfl

@[simp] theorem shift_cons (n i : ℕ) (P : Piece) (T : Prog) :
    shift n ((i, P) :: T) = (n + i, P) :: shift n T := rfl

theorem shift_zero (T : Prog) : shift 0 T = T := by
  simp [shift]

theorem Fits.append {a b c : ℕ} {T U : Prog} (hT : Fits a T b) (hU : Fits b U c) :
    Fits a (T ++ U) c := by
  induction hT with
  | nil => exact hU
  | cons h _ ih => exact .cons h (ih hU)

theorem Fits.shift {a b : ℕ} {T : Prog} (hT : Fits a T b) (n m : ℕ) :
    Fits (n + a + m) (T.shift n) (n + b + m) := by
  induction hT with
  | nil a => exact .nil _
  | @cons a b i P T h hT ih =>
    rw [shift_cons]
    refine .cons (show n + i + P.arity ≤ n + a + m by omega) ?_
    rwa [show n + a + m + P.coarity - P.arity = n + (a + P.coarity - P.arity) + m by omega]

theorem Fits.single {a : ℕ} {i : ℕ} {P : Piece} (h : i + P.arity ≤ a) :
    Fits a [(i, P)] (a + P.coarity - P.arity) :=
  .cons h (.nil _)

end Prog

namespace LayeredOps

variable (O : LayeredOps)

/-- The operation of a piece at a position. -/
def piece : Piece → ℕ → O.St → O.St
  | .gen g => O.act g
  | .band k => O.band k

/-- The operation of a program at an offset. -/
def run : Prog → ℕ → O.St → O.St
  | [], _, s => s
  | (i, P) :: T, l, s => run T l (O.piece P (l + i) s)

@[simp] theorem runProg_nil (l : ℕ) (s : O.St) : O.run [] l s = s := rfl

theorem runProg_cons (i : ℕ) (P : Piece) (T : Prog) (l : ℕ) (s : O.St) :
    O.run ((i, P) :: T) l s = O.run T l (O.piece P (l + i) s) := rfl

theorem runProg_append : ∀ (T U : Prog) (l : ℕ) (s : O.St),
    O.run (T ++ U) l s = O.run U l (O.run T l s)
  | [], _, _, _ => rfl
  | (i, P) :: T, U, l, s => runProg_append T U l (O.piece P (l + i) s)

theorem runProg_shift (n : ℕ) : ∀ (T : Prog) (l : ℕ) (s : O.St),
    O.run (T.shift n) l s = O.run T (l + n) s
  | [], _, _ => rfl
  | (i, P) :: T, l, s => by
    rw [Prog.shift_cons, runProg_cons, runProg_cons, runProg_shift n T, Nat.add_assoc]

end LayeredOps

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

theorem size_piece (P : Piece) {i : ℕ} {s : O.St} (h : i + P.arity ≤ O.size s) :
    O.size (O.piece P i s) = O.size s + P.coarity - P.arity := by
  cases P with
  | gen g => exact L.size_act g i s h
  | band k => exact L.size_band h

theorem size_run {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) (l m : ℕ) :
    ∀ s : O.St, O.size s = l + a + m → O.size (O.run T l s) = l + b + m := by
  induction hT with
  | nil a => exact fun s hs => hs
  | cons h _ ih =>
    intro s hs
    refine ih _ ?_
    rw [L.size_piece _ (by omega), hs]
    omega

/-- The size after a program in a row. -/
theorem size_run' {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) {l : ℕ} {s : O.St}
    (hs : l + a ≤ O.size s) : O.size (O.run T l s) = O.size s + b - a := by
  rw [L.size_run hT l (O.size s - l - a) s (by omega)]
  omega

/-- Two pieces on disjoint rows commute. -/
theorem piece_piece (P Q : Piece) (i j : ℕ) (s : O.St) (hij : i + P.arity ≤ j)
    (hj : j + Q.arity ≤ O.size s) :
    O.piece Q (j + P.coarity - P.arity) (O.piece P i s) = O.piece P i (O.piece Q j s) := by
  cases P with
  | gen g =>
    cases Q with
    | gen g' => exact L.act_act g g' i j s hij hj
    | band k' => exact L.act_band_left g k' i j s hij hj
  | band k =>
    cases Q with
    | gen g' =>
      simp only [Piece.arity, Piece.coarity, Nat.sub_zero]
      exact (L.act_band_right g' k i j s hij hj).symm
    | band k' =>
      simp only [Piece.arity, Piece.coarity, Nat.sub_zero]
      exact L.band_band k' k i j s hij hj

/-- A piece left of a program commutes with it. -/
theorem piece_run {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) (P : Piece) :
    ∀ (i l : ℕ) (s : O.St), i + P.arity ≤ l → l + a ≤ O.size s →
      O.run T (l + P.coarity - P.arity) (O.piece P i s) = O.piece P i (O.run T l s) := by
  induction hT with
  | nil a => exact fun _ _ _ _ _ => rfl
  | @cons a b j Q T h hT ih =>
    intro i l s hi hl
    rw [O.runProg_cons, O.runProg_cons,
      show l + P.coarity - P.arity + j = (l + j) + P.coarity - P.arity by omega,
      L.piece_piece P Q i (l + j) s (by omega) (by omega)]
    exact ih i l _ hi (by rw [L.size_piece Q (by omega)]; omega)

/-- Programs on disjoint rows commute. -/
theorem runProg_comm {a b a' b' : ℕ} {T U : Prog} (hT : Prog.Fits a T b) (hU : Prog.Fits a' U b') :
    ∀ (l m : ℕ) (s : O.St), l + a + m + a' ≤ O.size s →
      O.run U (l + b + m) (O.run T l s) = O.run T l (O.run U (l + a + m) s) := by
  induction hT with
  | nil a => exact fun _ _ _ _ => rfl
  | @cons a b j P T h hT ih =>
    intro l m s hl
    rw [O.runProg_cons, O.runProg_cons, ih l m _ (by rw [L.size_piece P (by omega)]; omega),
      show l + (a + P.coarity - P.arity) + m = (l + a + m) + P.coarity - P.arity by omega,
      L.piece_run hU P (l + j) (l + a + m) s (by omega) (by omega)]

theorem mate_piece_outside (P : Piece) {i x : ℕ} {s : O.St} (hi : i + P.arity ≤ O.size s)
    (hx : x < O.size s) (h₁ : x < i ∨ i + P.arity ≤ x)
    (h₂ : O.mate s x < i ∨ i + P.arity ≤ O.mate s x) :
    O.mate (O.piece P i s) (if x < i then x else x + P.coarity - P.arity) =
      if O.mate s x < i then O.mate s x else O.mate s x + P.coarity - P.arity := by
  cases P with
  | gen g => exact L.mate_act_apart g i s x hi hx ⟨h₁, h₂⟩
  | band k =>
    exact L.mate_band_outside (k := k) hi hx

/-- A chord outside the row of a program stays in place. -/
theorem mate_run_outside {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) :
    ∀ (l x : ℕ) (s : O.St), l + a ≤ O.size s → x < O.size s → (x < l ∨ l + a ≤ x) →
      (O.mate s x < l ∨ l + a ≤ O.mate s x) →
      O.mate (O.run T l s) (if x < l then x else x + b - a) =
        if O.mate s x < l then O.mate s x else O.mate s x + b - a := by
  induction hT with
  | nil a =>
    intro l x s _ _ _ _
    simp
  | @cons a b j P T h hT ih =>
    intro l x s hl hx h₁ h₂
    have hsz := L.size_piece P (i := l + j) (s := s) (by omega)
    have hm := L.mate_piece_outside P (i := l + j) (s := s) (by omega) hx (by omega) (by omega)
    have e := ih l (if x < l + j then x else x + P.coarity - P.arity) (O.piece P (l + j) s)
      (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by rw [hm]; split_ifs <;> omega)
    rw [hm] at e
    have key : ∀ y, y < l ∨ l + a ≤ y →
        (if (if y < l + j then y else y + P.coarity - P.arity) < l then
            (if y < l + j then y else y + P.coarity - P.arity)
          else (if y < l + j then y else y + P.coarity - P.arity) + b -
            (a + P.coarity - P.arity)) =
          if y < l then y else y + b - a := by
      rintro y (hy | hy)
      · simp [hy, show y < l + j by omega]
      · rw [if_neg (show ¬ y < l + j by omega),
          if_neg (show ¬ y + P.coarity - P.arity < l by omega), if_neg (show ¬ y < l by omega)]
        omega
    rw [key x h₁, key _ h₂] at e
    exact e

/-- Doubling a chord outside the row of a program commutes with it. -/
theorem dbl_run {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) :
    ∀ (l p : ℕ) (s : O.St), l + a ≤ O.size s → O.IsLeftEnd s p → (p < l ∨ l + a ≤ p) →
      (O.mate s p < l ∨ l + a ≤ O.mate s p) →
      O.dbl (if p < l then p else p + b - a) (O.run T l s) =
        O.run T (dblGap p (O.mate s p) l) (O.dbl p s) := by
  induction hT with
  | nil a =>
    intro l p s _ _ _ _
    simp
  | @cons a b j P T h hT ih =>
    intro l p s hl hp h₁ h₂
    obtain ⟨hp₁, hp₂⟩ := hp
    have hsz := L.size_piece P (i := l + j) (s := s) (by omega)
    have hm := L.mate_piece_outside P (i := l + j) (x := p) (s := s) (by omega) (by omega)
      (by omega) (by omega)
    have e := ih l (if p < l + j then p else p + P.coarity - P.arity) (O.piece P (l + j) s)
      (by omega)
      ⟨by rw [hm]; split_ifs <;> omega, by rw [hm, hsz]; split_ifs <;> omega⟩
      (by split_ifs <;> omega) (by rw [hm]; split_ifs <;> omega)
    rw [hm] at e
    have e' : O.dbl (if p < l + j then p else p + P.coarity - P.arity) (O.piece P (l + j) s) =
        O.piece P (dblGap p (O.mate s p) l + j) (O.dbl p s) := by
      cases P with
      | gen g =>
        simp only [Piece.arity] at h
        have e₀ := L.dbl_act g (l + j) p s ⟨hp₁, hp₂⟩ (by omega)
          (by simp only [Apart]; omega)
        refine e₀.trans (congrArg (fun i => O.act g i (O.dbl p s)) ?_)
        unfold dblGap
        split_ifs <;> omega
      | band k =>
        simp only [Piece.arity] at h
        have e₀ := L.dbl_band k (l + j) p s (by omega) ⟨hp₁, hp₂⟩
        refine Eq.trans ?_ (e₀.trans (congrArg (fun i => O.band k i (O.dbl p s)) ?_))
        · rfl
        · unfold dblGap
          split_ifs <;> omega
    rw [e'] at e
    rw [O.runProg_cons, O.runProg_cons]
    have key : (if (if p < l + j then p else p + P.coarity - P.arity) < l then
            (if p < l + j then p else p + P.coarity - P.arity)
          else (if p < l + j then p else p + P.coarity - P.arity) + b -
            (a + P.coarity - P.arity)) =
          if p < l then p else p + b - a := by
      rcases h₁ with hy | hy
      · simp [hy, show p < l + j by omega]
      · rw [if_neg (show ¬ p < l + j by omega),
          if_neg (show ¬ p + P.coarity - P.arity < l by omega), if_neg (show ¬ p < l by omega)]
        omega
    rw [key] at e
    refine e.trans ?_
    refine congrArg (fun i => O.run T i _) ?_
    unfold dblGap
    (repeat' split) <;> omega

/-- Erasing a chord outside the row of a program commutes with it. -/
theorem erase_run {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) :
    ∀ (l p : ℕ) (s : O.St), l + a ≤ O.size s → O.IsLeftEnd s p → (p < l ∨ l + a ≤ p) →
      (O.mate s p < l ∨ l + a ≤ O.mate s p) →
      O.erase (if p < l then p else p + b - a) (O.run T l s) =
        O.run T (eraseShift p (O.mate s p) l) (O.erase p s) := by
  induction hT with
  | nil a =>
    intro l p s _ _ _ _
    simp
  | @cons a b j P T h hT ih =>
    intro l p s hl hp h₁ h₂
    obtain ⟨hp₁, hp₂⟩ := hp
    have hsz := L.size_piece P (i := l + j) (s := s) (by omega)
    have hm := L.mate_piece_outside P (i := l + j) (x := p) (s := s) (by omega) (by omega)
      (by omega) (by omega)
    have e := ih l (if p < l + j then p else p + P.coarity - P.arity) (O.piece P (l + j) s)
      (by omega)
      ⟨by rw [hm]; split_ifs <;> omega, by rw [hm, hsz]; split_ifs <;> omega⟩
      (by split_ifs <;> omega) (by rw [hm]; split_ifs <;> omega)
    rw [hm] at e
    have e' : O.erase (if p < l + j then p else p + P.coarity - P.arity) (O.piece P (l + j) s) =
        O.piece P (eraseShift p (O.mate s p) l + j) (O.erase p s) := by
      cases P with
      | gen g =>
        simp only [Piece.arity] at h
        have e₀ := L.erase_act g (l + j) p s ⟨hp₁, hp₂⟩ (by omega)
          (by simp only [Apart]; omega)
        refine e₀.trans (congrArg (fun i => O.act g i (O.erase p s)) ?_)
        unfold eraseShift
        split_ifs <;> omega
      | band k =>
        simp only [Piece.arity] at h
        have e₀ := L.erase_band k (l + j) p s (by omega) ⟨hp₁, hp₂⟩
        refine Eq.trans ?_ (e₀.trans (congrArg (fun i => O.band k i (O.erase p s)) ?_))
        · rfl
        · unfold eraseShift
          split_ifs <;> omega
    rw [e'] at e
    rw [O.runProg_cons, O.runProg_cons]
    have key : (if (if p < l + j then p else p + P.coarity - P.arity) < l then
            (if p < l + j then p else p + P.coarity - P.arity)
          else (if p < l + j then p else p + P.coarity - P.arity) + b -
            (a + P.coarity - P.arity)) =
          if p < l then p else p + b - a := by
      rcases h₁ with hy | hy
      · simp [hy, show p < l + j by omega]
      · rw [if_neg (show ¬ p < l + j by omega),
          if_neg (show ¬ p + P.coarity - P.arity < l by omega), if_neg (show ¬ p < l by omega)]
        omega
    rw [key] at e
    refine e.trans ?_
    refine congrArg (fun i => O.run T i _) ?_
    unfold eraseShift
    (repeat' split) <;> omega

end LayeredLaws

end HandleCalculus.FreeBP

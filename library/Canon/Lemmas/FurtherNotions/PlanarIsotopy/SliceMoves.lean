/-
Moves of lists of slices.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Runs

/-!
# Moves of lists of slices

Isotopies of lists of slices that do not depend on their colourings: a list is led once around
itself, blocks that lie side by side exchange their heights, and marks on closed strings are erased.

## Main definitions

* `FurtherNotions.PlanarIsotopy.turnBy`: the first strands are led around.
* `FurtherNotions.PlanarIsotopy.Swap`: lists of slices that differ by exchanges of heights.
* `FurtherNotions.PlanarIsotopy.erase`: the marks of a list of slices are erased.

## Main results

* `FurtherNotions.PlanarIsotopy.isoIn_turnBy`: the full turn.
* `FurtherNotions.PlanarIsotopy.Swap.block`: blocks that lie side by side may exchange heights.
* `FurtherNotions.PlanarIsotopy.isoIn_erase`: marks may be erased from an isotopy.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

/-! ### Leading strands around a tangle

The first `n` strands of a list of slices `w`, which starts from no strand, are led down on its
left, pass below it and come up again on its right. When all strands are led around in this way,
the result is isotopic to `w`: the full turns of the single discs give a full turn of the whole. -/

section FullTurn

variable {ι : Type} {X : ι → Colour} {a b c n p : ℕ} {w w' u v : List (Slice ι)}

/-- The list of no nested minima is empty. -/
theorem mins_zero (p : ℕ) : (mins p 0 : List (Slice ι)) = [] := rfl

/-- The list of no nested maxima is empty. -/
theorem maxes_zero (p : ℕ) : (maxes p 0 : List (Slice ι)) = [] := rfl

/-- The list of one nested minimum consists of this minimum. -/
theorem mins_one (p : ℕ) : (mins p 1 : List (Slice ι)) = [Slice.min p] := rfl

/-- The list of one nested maximum consists of this maximum. -/
theorem maxes_one (p : ℕ) : (maxes p 1 : List (Slice ι)) = [Slice.max p] := rfl

/-- Nested minima are the outer ones followed by the inner ones. -/
theorem mins_add (p m n : ℕ) :
    (mins p (m + n) : List (Slice ι)) = mins p m ++ mins (p + m) n := by
  simp [mins, List.range_add, Function.comp_def, Nat.add_assoc]

/-- Nested maxima are the inner ones followed by the outer ones. -/
theorem maxes_add (p m n : ℕ) :
    (maxes p (m + n) : List (Slice ι)) = maxes (p + m) n ++ maxes p m := by
  simp [maxes, List.range_add, Function.comp_def, Nat.add_assoc]

/-- Each of the nested minima adds two strands. -/
theorem runs_mins (hp : p ≤ a) (n : ℕ) : Runs X a (mins p n) (a + 2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mins_add, mins_one]
    refine ih.append ⟨?_, ?_⟩
    · show p + n + 0 ≤ a + 2 * n
      omega
    · show a + 2 * n - 0 + 2 = a + 2 * (n + 1)
      omega

/-- Each of the nested maxima takes away two strands. -/
theorem runs_maxes (hp : p ≤ a) (n : ℕ) : Runs X (a + 2 * n) (maxes p n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maxes_add, maxes_one]
    refine Runs.append (b := a + 2 * n) ⟨?_, ?_⟩ ih
    · show p + n + 2 ≤ a + 2 * (n + 1)
      omega
    · show a + 2 * (n + 1) - 2 + 0 = a + 2 * n
      omega

/-- The first `n` strands of `w` are led down on the left of `w`, below it and up on its right. -/
def turnBy (n : ℕ) (w : List (Slice ι)) : List (Slice ι) :=
  mins 0 n ++ sh n w ++ maxes 0 n

/-- If no strand is led around a list, then the list stays the same. -/
@[simp]
theorem turnBy_zero (w : List (Slice ι)) : turnBy 0 w = w := by
  simp [turnBy, mins_zero, maxes_zero]

/-- To lead `m + n` strands around a list is to lead around it first `n` strands and then `m`
strands. -/
theorem turnBy_add (m n : ℕ) (w : List (Slice ι)) :
    turnBy (m + n) w = turnBy m (turnBy n w) := by
  simp [turnBy, mins_add, maxes_add, sh_mins, sh_maxes]

/-- A list with some strands led around it ends with the same number of strands. -/
theorem Runs.led (h : Runs X 0 w b) (n : ℕ) : Runs X 0 (turnBy n w) b := by
  have h₁ : Runs X 0 (mins 0 n) (2 * n) := by simpa using runs_mins (X := X) (Nat.le_refl 0) n
  exact (h₁.append (h.sh_of (by omega) (by omega))).append (runs_maxes (Nat.zero_le b) n)

/-- Reductions may be used under strands which are led around. -/
theorem Red.led (h : Red X w w') (n : ℕ) : Red X (turnBy n w) (turnBy n w') :=
  (h.shift n).mid _ _

/-- Isotopic lists stay isotopic when some strands are led around them. -/
theorem IsoIn.led (h : IsoIn X 0 b w w') (n : ℕ) : IsoIn X 0 b (turnBy n w) (turnBy n w') := by
  have h₁ : Runs X 0 (mins 0 n) (2 * n) := by simpa using runs_mins (X := X) (Nat.le_refl 0) n
  have h₂ := h.shift n n
  rw [show n + 0 + n = 2 * n by omega, show n + b + n = b + 2 * n by omega] at h₂
  exact h₂.context h₁ (runs_maxes (Nat.zero_le b) n)

/-- Nested maxima close off all strands, two by each maximum. -/
theorem maxes_runs_zero (X : ι → Colour) (n : ℕ) : Runs X (2 * n) (maxes 0 n) 0 := by
  simpa using runs_maxes (X := X) (Nat.le_refl 0) n

/-- Slices which do not meet the strands led around are drawn later. -/
theorem Red.turnBy_append (X : ι → Colour) (n s : ℕ) (u v : List (Slice ι)) :
    Red X (turnBy n (u ++ sh (n + s) v))
      (turnBy n u ++ sh s v) := by
  refine Red.at (Red.up_list (maxes_runs_zero X n) (p := 0) (q := n + (n + s)) (q' := s)
    (by omega) (by omega) v) (mins 0 n ++ sh n u) [] ?_ ?_ <;>
  simp [turnBy]

/-- Slices drawn after leading strands around are drawn before it. -/
theorem Red.append_turnBy (X : ι → Colour) (n s : ℕ) (u v : List (Slice ι)) :
    Red X (turnBy n u ++ sh s v)
      (turnBy n (u ++ sh (n + s) v)) := by
  refine Red.at (Red.down_list (maxes_runs_zero X n) (p := 0) (q := s) (q' := n + (n + s))
    (by omega) (by omega) v) (mins 0 n ++ sh n u) [] ?_ ?_ <;>
  simp [turnBy]

/-! #### Single slices -/

/-- A minimum led around from the left end to the right end. -/
theorem Red.turnBy_two_min (h : Runs X 0 v c) :
    Red X (turnBy 2 (v ++ [Slice.min 0])) (v ++ [Slice.min c]) := by
  refine (Red.at (Red.zigzag' X 1) (mins 0 2 ++ sh 2 v) [Slice.max 0] ?_ rfl).trans <|
    (Red.at (Red.up_list (maxes_runs_zero X 1) (p := 0) (q := 2) (q' := 0) (by omega) (by omega) v)
      (mins 0 2) [] ?_ rfl).trans <|
    (Red.at (Red.zigzag' X 0) [Slice.min 0] v ?_ rfl).trans
      (Red.at (Red.up_list h (p := 0) (q := 0) (q' := c) (by omega) (by omega) [Slice.min 0])
        [] [] ?_ ?_) <;>
  simp [turnBy, mins, maxes, List.range_succ]

/-- Two strands led around and then joined were joined before. -/
theorem Red.turnBy_two_max (h : Runs X 0 v (b + 2)) :
    Red X (turnBy 2 v ++ [Slice.max b]) (v ++ [Slice.max 0]) := by
  refine (Red.at (Red.down_list (maxes_runs_zero X 2) (p := 0) (q := b) (q' := b + 4)
      (by omega) (by omega) [Slice.max 0]) (mins 0 2 ++ sh 2 v) [] ?_ rfl).trans <|
    (Red.at (Red.down_list h (p := 2) (q := b + 4) (q' := 2) (by omega) (by omega) [Slice.max 0])
      (mins 0 2) (maxes 0 2) ?_ rfl).trans <|
    (Red.at (Red.zigzag X 1) [Slice.min 0] (sh 2 v ++ maxes 0 2) ?_ rfl).trans <|
    (Red.at (Red.down_list (runs_mins (X := X) (Nat.le_refl 0) 1) (p := 0) (q := 2) (q' := 0)
      (by omega) (by omega) v) [] (maxes 0 2) ?_ rfl).trans <|
      Red.at (Red.zigzag X 0) v [Slice.max 0] ?_ ?_ <;>
  simp [turnBy, mins, maxes, List.range_succ]

/-- A disc with all its strands led around it. -/
theorem Red.turn_disc (X : ι → Colour) (p : ℕ) (i : ι) :
    Red X (mins p (2 * (X i).2) ++
      Slice.disc (p + 2 * (X i).2) i :: maxes p (2 * (X i).2)) [Slice.disc p i] := by
  refine Red.of_step_symm ⟨[], [], _, _, rfl, by simp, Or.inr (Or.inr ⟨p, i, rfl, Or.inr rfl⟩)⟩
    fun a b h => ?_
  have hp : p ≤ a := by
    cases hk : 2 * (X i).2 with
    | zero =>
      rw [hk] at h
      exact h.1
    | succ k =>
      rw [hk, Nat.add_comm k 1, mins_add] at h
      exact h.1
  have h' : Runs X a (mins p (2 * (X i).2) ++
      Slice.disc (p + 2 * (X i).2) i :: maxes p (2 * (X i).2)) (a + 2 * (X i).2) := by
    refine (runs_mins hp _).append ⟨?_, ?_⟩
    · show p + 2 * (X i).2 + 0 ≤ _
      omega
    · have := runs_maxes (X := X) (show p ≤ a + 2 * (X i).2 by omega) (2 * (X i).2)
      show Runs X (a + 2 * (2 * (X i).2) - 0 + 2 * (X i).2) _ _
      rwa [show a + 2 * (2 * (X i).2) - 0 + 2 * (X i).2 = a + 2 * (X i).2 + 2 * (2 * (X i).2)
        by omega]
  rw [h.eq h']
  exact ⟨hp, rfl⟩

/-- A disc led around from the left end to the right end. -/
theorem Red.turnBy_disc (h : Runs X 0 v c) (i : ι) :
    Red X (turnBy (2 * (X i).2) (v ++ [Slice.disc 0 i])) (v ++ [Slice.disc c i]) := by
  have hd : Runs X (2 * (X i).2) (Slice.disc (2 * (X i).2) i :: maxes 0 (2 * (X i).2)) 0 := by
    refine ⟨Nat.le_refl _, ?_⟩
    have := maxes_runs_zero X (2 * (X i).2)
    show Runs X (2 * (X i).2 - 0 + 2 * (X i).2) _ _
    rwa [show 2 * (X i).2 - 0 + 2 * (X i).2 = 2 * (2 * (X i).2) by omega]
  refine (Red.at (Red.up_list hd (p := 0) (q := 2 * (X i).2) (q' := 0) (by omega) (by omega) v)
      (mins 0 (2 * (X i).2)) [] ?_ rfl).trans <|
    (Red.at (Red.turn_disc X 0 i) [] v ?_ rfl).trans
      (Red.at (Red.up_list h (p := 0) (q := 0) (q' := c) (by omega) (by omega) [Slice.disc 0 i])
        [] [] ?_ ?_) <;>
  simp [turnBy]

/-! #### The full turn -/

/-- A slice without strands from below is led around with the strands: it is drawn later, further
to the right. -/
theorem Red.turnBy_concat {g : Slice ι} {d r : ℕ} (hw : Runs X 0 w (d + r))
    (hg : ∀ v, Runs X 0 v (d + r) → Red X (turnBy (g.out X) (v ++ [g.setPos 0]))
      (v ++ [g.setPos (d + r)])) :
    Red X (turnBy (d + (g.out X + g.pos)) (w ++ [g]))
      (turnBy (d + g.pos) w ++ [g.setPos r]) := by
  have e : ∀ q, [g.setPos q] = sh q [g.setPos 0] := fun q => by cases g <;> rfl
  have h₁ := Red.turnBy_append X g.pos 0 w [g.setPos 0]
  rw [Nat.add_zero, ← e, setPos_pos, sh_zero] at h₁
  have h₃ := Red.turnBy_append X d r (turnBy g.pos w) [g.setPos 0]
  rw [← e, ← e, ← turnBy_add] at h₃
  rw [turnBy_add, turnBy_add]
  exact (((h₁.led _).trans (hg _ (hw.led g.pos))).led _).trans h₃

/-- A maximum is led around with the strands: it is drawn earlier, further to the left. -/
theorem Red.turnBy_concat_max {d r : ℕ} (hw : Runs X 0 w (d + r + 2)) (p : ℕ) :
    Red X (turnBy (d + (2 + p)) w ++ [Slice.max r])
      (turnBy (d + p) (w ++ [Slice.max p])) := by
  have h₁ := Red.append_turnBy X d r (turnBy 2 (turnBy p w))
    [Slice.max 0]
  have h₂ : Red X (turnBy 2 (turnBy p w) ++ [Slice.max (d + r)])
      (turnBy p w ++ [Slice.max 0]) := Red.turnBy_two_max (hw.led p)
  have h₃ := Red.append_turnBy X p 0 w [Slice.max 0]
  simp only [sh_cons, sh_nil, shift_max, Nat.add_zero, ← turnBy_add] at h₁ h₂ h₃
  rw [turnBy_add d p]
  exact h₁.trans ((h₂.trans h₃).led d)

/-- **The full turn**: a tangle which starts from no strand is isotopic to itself with all its
strands led once around it. -/
theorem isoIn_turnBy (h : Runs X 0 w b) : IsoIn X 0 b (turnBy b w) w := by
  induction w using List.reverseRecOn generalizing b with
  | nil => cases h; exact IsoIn.refl ..
  | append_singleton w g ih =>
    obtain ⟨c, hw, hg⟩ := h.of_append
    have hb : c - g.inp + g.out X = b := hg.2
    have key : ∀ d, c = d + g.pos → (∀ v, Runs X 0 v c →
        Red X (turnBy (g.out X) (v ++ [g.setPos 0])) (v ++ [g.setPos c])) → g.inp = 0 →
        IsoIn X 0 b (turnBy b (w ++ [g])) (w ++ [g]) := by
      rintro d rfl h' h₀
      obtain rfl : d + (g.out X + g.pos) = b := by omega
      have h₁ := Red.turnBy_concat hw h'
      rw [setPos_pos] at h₁
      exact (h₁ 0 _ (h.led _)).2.trans ((ih hw).append_right hg)
    cases g with
    | min p =>
      exact key (c - p) (Nat.sub_add_cancel hg.1).symm (fun v hv => Red.turnBy_two_min hv) rfl
    | disc p i =>
      exact key (c - p) (Nat.sub_add_cancel hg.1).symm (fun v hv => Red.turnBy_disc hv i) rfl
    | max p =>
      have hp : p + 2 ≤ c := hg.1
      have hb : c - 2 = b := hb
      obtain ⟨d, rfl⟩ : ∃ d, c = d + p + 2 := ⟨c - 2 - p, by omega⟩
      obtain rfl : d + p = b := hb
      have h₁ := (Red.turnBy_concat_max hw p 0 _ ((hw.led _).append hg)).2
      rw [show d + (2 + p) = d + p + 2 by omega] at h₁
      exact h₁.symm.trans ((ih hw).append_right hg)

end FullTurn

/-! ### Exchanges of heights

Two lists of slices that differ by exchanges of heights have the same length and the same discs, and
they fit in the same places. -/

section Swap

variable {ι : Type} {X : ι → Colour}

attribute [local simp] pos_setPos inp_setPos out_setPos

/-! #### Lists of slices -/

/-- If a slice is put at two positions one after the other, the second one counts. -/
@[simp]
theorem setPos_setPos (g : Slice ι) (q r : ℕ) : (g.setPos q).setPos r = g.setPos r := by
  cases g <;> rfl

/-- A slice put at another position holds the same disc. -/
@[simp]
theorem name?_setPos (g : Slice ι) (q : ℕ) : (g.setPos q).name? = g.name? := by
  cases g <;> rfl

/-- A joined list fits exactly when its two parts fit one above the other. -/
theorem runs_append {a c : ℕ} {u v : List (Slice ι)} :
    Runs X a (u ++ v) c ↔ ∃ b, Runs X a u b ∧ Runs X b v c :=
  ⟨Runs.of_append, fun ⟨_, hu, hv⟩ => hu.append hv⟩

/-- A list of slices changes the number of strands by a fixed amount. -/
theorem Runs.add_eq {a b a' b' : ℕ} {w : List (Slice ι)} (h : Runs X a w b) (h' : Runs X a' w b') :
    a + b' = a' + b := by
  induction w generalizing a a' with
  | nil =>
    cases h
    cases h'
    exact Nat.add_comm _ _
  | cons g w ih =>
    have := ih h.2 h'.2
    have h₁ := h.1
    have h₂ := h'.1
    omega

/-- A list moved to the right has the same discs. -/
@[simp]
theorem discs_sh (p : ℕ) (w : List (Slice ι)) : discs (sh p w) = discs w := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [sh_cons, discs_cons, discs_cons, ih, name?_shift]

/-- A list of slices that starts from no strand is put into the gap `p` of `a` strands. -/
theorem Runs.insert {b : ℕ} {w : List (Slice ι)} (h : Runs X 0 w b) {p a : ℕ} (hp : p ≤ a) :
    Runs X a (sh p w) (a + b) :=
  h.sh_of hp (by omega)

/-- Nested minima end with the innermost one. -/
theorem mins_succ (p n : ℕ) : (mins p (n + 1) : List (Slice ι)) = mins p n ++ [.min (p + n)] := by
  rw [mins_add, mins_one]

/-- Nested minima begin with the outermost one. -/
theorem mins_succ' (p n : ℕ) : (mins p (n + 1) : List (Slice ι)) = .min p :: mins (p + 1) n := by
  rw [Nat.add_comm n, mins_add, mins_one]
  rfl

/-- Nested maxima begin with the innermost one. -/
theorem maxes_succ (p n : ℕ) : (maxes p (n + 1) : List (Slice ι)) = .max (p + n) :: maxes p n := by
  rw [maxes_add, maxes_one]
  rfl

/-- Nested minima contain no disc. -/
@[simp]
theorem discs_mins (p n : ℕ) : discs (mins p n : List (Slice ι)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mins_succ, discs_append, ih]; rfl

/-- Nested maxima contain no disc. -/
@[simp]
theorem discs_maxes (p n : ℕ) : discs (maxes p n : List (Slice ι)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [maxes_succ, discs_cons, ih]; rfl

/-! #### Exchanges -/

/-- Lists of slices that differ by exchanges of heights. -/
def Swap (X : ι → Colour) : List (Slice ι) → List (Slice ι) → Prop :=
  Relation.EqvGen fun w w' => ∃ u v l l' : List (Slice ι),
    w = u ++ l ++ v ∧ w' = u ++ l' ++ v ∧ Exchange X l l'

namespace Swap

/-- Every list differs from itself by exchanges of heights, namely by none. -/
theorem refl (w : List (Slice ι)) : Swap X w w :=
  Relation.EqvGen.refl _

/-- Exchanges of heights can be undone. -/
theorem symm {w w' : List (Slice ι)} (h : Swap X w w') : Swap X w' w :=
  Relation.EqvGen.symm _ _ h

/-- Exchanges of heights can be made one after the other. -/
theorem trans {w w' w'' : List (Slice ι)} (h : Swap X w w') (h' : Swap X w' w'') : Swap X w w'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A single exchange of heights is one of the moves. -/
theorem of_exchange {l l' : List (Slice ι)} (h : Exchange X l l') : Swap X l l' :=
  Relation.EqvGen.rel _ _ ⟨[], [], l, l', by simp, by simp, h⟩

/-- Exchanges of heights may take place inside a longer list. -/
theorem append {w w' : List (Slice ι)} (h : Swap X w w') (u v : List (Slice ι)) :
    Swap X (u ++ w ++ v) (u ++ w' ++ v) := by
  induction h with
  | rel x y h =>
    obtain ⟨u', v', l, l', rfl, rfl, h⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨u ++ u', v' ++ v, l, l', by simp, by simp, h⟩
  | refl x => exact refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Exchanges of heights can be made above a given list. -/
theorem append_left {w w' : List (Slice ι)} (h : Swap X w w') (u : List (Slice ι)) :
    Swap X (u ++ w) (u ++ w') := by
  simpa using h.append u []

/-- Exchanges of heights can be made below a given list. -/
theorem append_right {w w' : List (Slice ι)} (h : Swap X w w') (v : List (Slice ι)) :
    Swap X (w ++ v) (w' ++ v) := by
  simpa using h.append [] v

/-- Lists which differ by exchanges of heights fit between the same numbers of strands. -/
theorem runs_iff {w w' : List (Slice ι)} (h : Swap X w w') (a b : ℕ) :
    Runs X a w b ↔ Runs X a w' b := by
  induction h generalizing a b with
  | rel x y h =>
    obtain ⟨u, v, l, l', rfl, rfl, g, k, d, rfl, rfl⟩ := h
    have key : ∀ c c', Runs X c [g, k.setPos (g.pos + g.out X + d)] c' ↔
        Runs X c [k.setPos (g.pos + g.inp + d), g] c' := by
      intro c c'
      simp only [Runs, pos_setPos, inp_setPos, out_setPos]
      omega
    simp only [runs_append, key]
  | refl x => rfl
  | symm x y _ ih => exact (ih a b).symm
  | trans x y z _ _ ih₁ ih₂ => exact (ih₁ a b).trans (ih₂ a b)

/-- Exchanges of heights keep the length of a list. -/
theorem length_eq {w w' : List (Slice ι)} (h : Swap X w w') : w.length = w'.length := by
  induction h with
  | rel x y h =>
    obtain ⟨u, v, l, l', rfl, rfl, g, k, d, rfl, rfl⟩ := h
    simp
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Exchanges of heights only change the order of the discs. -/
theorem perm_discs {w w' : List (Slice ι)} (h : Swap X w w') : (discs w).Perm (discs w') := by
  induction h with
  | rel x y h =>
    obtain ⟨u, v, l, l', rfl, rfl, g, k, d, rfl, rfl⟩ := h
    simp only [discs_append, discs_cons, name?_setPos]
    exact ((List.perm_append_comm_assoc _ _ _).append_left _).append_right _
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A list of slices may be replaced by one that differs from it by exchanges of heights. -/
theorem red {w w' : List (Slice ι)} (h : Swap X w w') : Red X w w' := by
  intro a b hw
  refine ⟨(h.runs_iff a b).1 hw, ?_⟩
  induction h with
  | rel x y h =>
    have h' : Swap X x y := Relation.EqvGen.rel _ _ h
    obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨hw, (h'.runs_iff a b).1 hw, u, v, l, l', rfl, rfl,
      Or.inr (Or.inl h)⟩
  | refl x => exact IsoIn.refl _ _ _ _
  | symm x y h ih => exact (ih ((Swap.runs_iff h a b).2 hw)).symm
  | trans x y z h₁ _ ih₁ ih₂ => exact (ih₁ hw).trans (ih₂ ((Swap.runs_iff h₁ a b).1 hw))

/-- A block of slices and a slice on its right may exchange heights. -/
theorem slice {a b : ℕ} {x : List (Slice ι)} (hx : Runs X a x b) (k : Slice ι) (p d : ℕ) :
    Swap X (sh p x ++ [k.setPos (p + b + d)]) (k.setPos (p + a + d) :: sh p x) := by
  induction x generalizing a with
  | nil => cases hx; exact refl _
  | cons g x ih =>
    obtain ⟨h₁, h₂⟩ := hx
    have e : Exchange X [g.shift p, k.setPos (p + (a - g.inp + g.out X) + d)]
        [k.setPos (p + a + d), g.shift p] := by
      refine ⟨g.shift p, k, a - g.inp - g.pos + d, ?_, ?_⟩
      · simp only [pos_shift, out_shift]
        rw [show p + g.pos + g.out X + (a - g.inp - g.pos + d) =
          p + (a - g.inp + g.out X) + d by omega]
      · simp only [pos_shift, inp_shift]
        rw [show p + g.pos + g.inp + (a - g.inp - g.pos + d) = p + a + d by omega]
    have h₃ := (ih h₂).append_left [g.shift p]
    have h₄ := (of_exchange e).append_right (sh p x)
    simpa using h₃.trans h₄

/-- Two blocks of slices that lie side by side may exchange heights. -/
theorem block {a b : ℕ} {x : List (Slice ι)} (hx : Runs X a x b) (y : List (Slice ι)) (p d : ℕ) :
    Swap X (sh p x ++ sh (p + b + d) y) (sh (p + a + d) y ++ sh p x) := by
  induction y with
  | nil => simpa using refl _
  | cons k y ih =>
    have h₁ := (slice hx k p (d + k.pos)).append_right (sh (p + b + d) y)
    have h₂ := ih.append_left [k.shift (p + a + d)]
    have e : ∀ c, k.setPos (p + c + (d + k.pos)) = k.shift (p + c + d) := fun c => by
      rw [Slice.shift, Nat.add_assoc (p + c)]
    rw [e, e] at h₁
    simpa using h₁.trans (by simpa using h₂)

end Swap

/-- Isotopic lists of slices have the same discs. -/
theorem IsoIn.perm_discs {a b : ℕ} {w w' : List (Slice ι)} (h : IsoIn X a b w w') :
    (discs w).Perm (discs w') := by
  induction h with
  | rel w w' h =>
    obtain ⟨-, -, u, v, l, l', rfl, rfl, h⟩ := h
    have key : (discs l).Perm (discs l') := by
      obtain ⟨⟨p, rfl | rfl⟩, rfl⟩ | h | ⟨p, i, rfl, rfl | rfl⟩ := h
      · exact List.Perm.refl _
      · exact List.Perm.refl _
      · exact (Swap.of_exchange h).perm_discs
      all_goals
        simp only [discs_append, discs_cons, discs_mins, discs_maxes]
        exact List.Perm.refl _
    simp only [discs_append]
    exact (key.append_left _).append_right _
  | refl _ => exact List.Perm.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Swap

/-! ### Marked strings

Closed strings have no ends. To tell them apart they are marked: a minimum on such a string is
replaced by a disc with two points, a *mark*, with a name in a further type `κ`. An isotopy of
marked lists of slices stays an isotopy when the marks are erased, that is, replaced by minima. -/

section Erase

variable {ι κ : Type} {X : ι → Colour} {Z : ι ⊕ κ → Colour} {a b : ℕ}
  {w w' : List (Slice (ι ⊕ κ))}

/-- A slice with a mark becomes a minimum. -/
def eraseSlice : Slice (ι ⊕ κ) → Slice ι
  | .min p => .min p
  | .max p => .max p
  | .disc p (.inl i) => .disc p i
  | .disc p (.inr _) => .min p

/-- The marks of a list of slices are erased. -/
def erase (w : List (Slice (ι ⊕ κ))) : List (Slice ι) :=
  w.map eraseSlice

/-- A slice without its mark has the same number of strands on its left. -/
theorem pos_eraseSlice (g : Slice (ι ⊕ κ)) : (eraseSlice g).pos = g.pos := by
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i => cases i <;> rfl

/-- A slice without its mark takes the same number of strands from below. -/
theorem inp_eraseSlice (g : Slice (ι ⊕ κ)) : (eraseSlice g).inp = g.inp := by
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i => cases i <;> rfl

/-- The mark of a slice can be erased before or after the slice is moved. -/
theorem setPos_eraseSlice (g : Slice (ι ⊕ κ)) (q : ℕ) :
    eraseSlice (g.setPos q) = (eraseSlice g).setPos q := by
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i => cases i <;> rfl

/-- Nested minima have no marks to erase. -/
theorem erase_mins (p n : ℕ) : erase (mins p n : List (Slice (ι ⊕ κ))) = mins p n := by
  simp [erase, mins, Function.comp_def, eraseSlice]

/-- Nested maxima have no marks to erase. -/
theorem erase_maxes (p n : ℕ) : erase (maxes p n : List (Slice (ι ⊕ κ))) = maxes p n := by
  simp [erase, maxes, Function.comp_def, eraseSlice]

section

variable (hX : ∀ i, (Z (.inl i)).2 = (X i).2) (hZ : ∀ k, (Z (.inr k)).2 = 1)

include hX hZ

/-- A slice without its mark sends the same number of strands upwards. -/
theorem out_eraseSlice (g : Slice (ι ⊕ κ)) : (eraseSlice g).out X = g.out Z := by
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i =>
    cases i with
    | inl i => exact congrArg (2 * ·) (hX i).symm
    | inr k => exact congrArg (2 * ·) (hZ k).symm

/-- A list without its marks fits between the same numbers of strands. -/
theorem runs_erase (h : Runs Z a w b) : Runs X a (erase w) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    refine ⟨by rw [pos_eraseSlice, inp_eraseSlice]; exact h.1, ?_⟩
    rw [inp_eraseSlice, out_eraseSlice hX hZ]
    exact ih h.2

/-- Marks may be erased from an isotopy. -/
theorem isoIn_erase (h : IsoIn Z a b w w') : IsoIn X a b (erase w) (erase w') := by
  induction h with
  | refl _ => exact IsoIn.refl ..
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel w w' h =>
    obtain ⟨h₁, h₂, u, v, l, l', rfl, rfl, h⟩ := h
    replace h₁ := runs_erase hX hZ h₁
    replace h₂ := runs_erase hX hZ h₂
    have e : ∀ x y z : List (Slice (ι ⊕ κ)), erase (x ++ y ++ z) = erase x ++ erase y ++ erase z :=
      fun x y z => by simp [erase]
    rw [e] at h₁ h₂ ⊢
    rw [e]
    have key : Step X (erase l) (erase l') ∨ Red X (erase l') (erase l) := by
      obtain ⟨⟨q, rfl | rfl⟩, rfl⟩ | ⟨g, h, d, rfl, rfl⟩ | ⟨q, i | k, rfl, h⟩ := h
      · exact Or.inl ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨q, Or.inl rfl⟩, rfl⟩⟩
      · exact Or.inl ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨q, Or.inr rfl⟩, rfl⟩⟩
      · refine Or.inl ⟨[], [], _, _, (List.append_nil _).symm, (List.append_nil _).symm,
          Or.inr (Or.inl ⟨eraseSlice g, eraseSlice h, d, ?_, ?_⟩)⟩ <;>
        simp [pos_eraseSlice, inp_eraseSlice, out_eraseSlice hX hZ, setPos_eraseSlice]
      · refine Or.inl ⟨[], [], _, _, (List.append_nil _).symm, (List.append_nil _).symm,
          Or.inr (Or.inr ⟨q, i, rfl, ?_⟩)⟩
        rw [← hX i]
        refine h.imp ?_ ?_ <;> rintro rfl <;>
        simp [← erase_mins (κ := κ) (ι := ι), ← erase_maxes (κ := κ) (ι := ι), erase,
          eraseSlice]
      · refine Or.inr ?_
        rw [hZ k] at h
        rcases h with rfl | rfl
        · refine (Red.at (Red.zigzag X (q + 2)) [Slice.min q, Slice.min (q + 1)]
            [Slice.max (q + 2)] ?_ rfl).trans
            (Red.at (Red.zigzag X (q + 1)) [Slice.min q] [] ?_ ?_) <;>
          simp [erase, mins, maxes, List.range_succ, eraseSlice]
        · refine (Red.at (Red.zigzag' X (q + 1)) [Slice.min q, Slice.min (q + 1)]
            [Slice.max q] ?_ rfl).trans
            (Red.at (Red.zigzag' X q) [Slice.min q] [] ?_ ?_) <;>
          simp [erase, mins, maxes, List.range_succ, eraseSlice]
    rcases key with ⟨u', v', l₁, l₁', h, h', hs⟩ | h
    · exact Relation.EqvGen.rel _ _ ⟨h₁, h₂, erase u ++ u', v' ++ erase v, l₁, l₁',
        by rw [h]; simp, by rw [h']; simp, hs⟩
    · exact ((h.mid _ _) _ _ h₂).2.symm

end

end Erase

end FurtherNotions.PlanarIsotopy

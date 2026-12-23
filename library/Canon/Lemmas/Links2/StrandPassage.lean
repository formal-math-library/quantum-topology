/-
Strands of a sliced tangle diagram on their way through its rows.
-/
import Canon.Lemmas.Diagram.SlicedCycle
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Passages of strands through the rows of a sliced diagram

A strand on its way through a sliced diagram is recorded by the line that it has reached, by whether
it runs upwards there, and by the number of the point of the line. From there it passes through the
row above or below that line.

## Main definition

* `Published2.OneManifold.Passes w x y`: one passage.

## Main results

* `Published2.OneManifold.passes_unique`: a strand goes on in one way.
* `Published2.OneManifold.Passes.turn`: a strand may be run through backwards.
* `Published2.OneManifold.exists_reflTransGen_passes`: a strand that comes in leaves the diagram.
* `Published2.OneManifold.Passes.append_right`, `Published2.OneManifold.Passes.append_left`: the
  passages in the upper and in the lower part of a diagram.
-/

namespace Published2.OneManifold

open Diagram Diagram.Sliced Relation

/-- A strand that has reached the line `x.1`, where it runs upwards if `x.2.1` and downwards if not,
at the point `x.2.2` passes through one row of the diagram `w` and then reaches `y`.  It enters that
row, the row `i`, at the end `e`. -/
def Passes (w : List (List Elementary)) (x y : ℕ × Bool × ℕ) : Prop :=
  ∃ i s e, w[i]? = some s ∧ x = (if e.1 then i else i + 1, !e.1, e.2) ∧
    y = (if (simpleThrough s e).1 then i else i + 1, simpleThrough s e)

variable {w v : List (List Elementary)} {b t : ℕ} {x y y' : ℕ × Bool × ℕ}

/-- A strand goes on in one way. -/
theorem passes_unique (h : Passes w x y) (h' : Passes w x y') : y = y' := by
  obtain ⟨i, s, ⟨c, a⟩, hs, rfl, rfl⟩ := h
  obtain ⟨i', s', ⟨c', a'⟩, hs', hx, rfl⟩ := h'
  simp only [Prod.mk.injEq] at hx
  obtain ⟨hi, hc, rfl⟩ := hx
  obtain rfl := Bool.not_inj hc
  obtain rfl : i = i' := by cases c <;> simpa using hi
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  rfl

/-- The number of points of the line `j` of a diagram with `t` points at the top. -/
def lineLength (w : List (List Elementary)) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | j + 1 => simpleEnds (layer w j) false

theorem layer_of_getElem? {i : ℕ} {s : List Elementary} (h : w[i]? = some s) : layer w i = s := by
  simp [layer, h]

/-- The ends of a row are the points of the two lines next to it. -/
theorem simpleEnds_eq_lineLength (hw : IsSliced w b t) {i : ℕ} {s : List Elementary}
    (h : w[i]? = some s) (c : Bool) : simpleEnds s c = lineLength w t (if c then i else i + 1) := by
  cases c
  · simp [lineLength, layer_of_getElem? h]
  · cases i with
    | zero =>
      cases w with
      | nil => simp at h
      | cons s' w =>
        obtain rfl : s' = s := by simpa using h
        exact hw.1
    | succ i =>
      have h' := simpleEnds_layer_succ hw (j := i) (List.getElem?_eq_some_iff.1 h).1
      rw [layer_of_getElem? h] at h'
      exact h'.symm

/-- The last line has the points of the bottom. -/
theorem lineLength_length : ∀ {w : List (List Elementary)} {t : ℕ}, IsSliced w b t →
    lineLength w t w.length = b
  | [], _, h => h.symm
  | [_], _, h => h.2.symm
  | _ :: s' :: w, _, h => lineLength_length (w := s' :: w) h.2

/-- The strand run through backwards. -/
def turn (x : ℕ × Bool × ℕ) : ℕ × Bool × ℕ := (x.1, !x.2.1, x.2.2)

theorem turn_turn (x : ℕ × Bool × ℕ) : turn (turn x) = x := by simp [turn]

/-- A strand at a point of a line passes to a point of a line, and may be run through backwards. -/
theorem Passes.turn (hw : IsSliced w b t) (hx : x.2.2 < lineLength w t x.1) (h : Passes w x y) :
    y.2.2 < lineLength w t y.1 ∧ Passes w (OneManifold.turn y) (OneManifold.turn x) := by
  obtain ⟨i, s, e, hs, rfl, rfl⟩ := h
  have he : e.2 < simpleEnds s e.1 := by rwa [simpleEnds_eq_lineLength hw hs]
  refine ⟨?_, i, s, simpleThrough s e, hs, rfl, ?_⟩
  · have := simpleThrough_snd_lt he
    rwa [simpleEnds_eq_lineLength hw hs] at this
  · simp [OneManifold.turn, simpleThrough_simpleThrough_of_lt he]

/-- A strand followed through several rows may be followed back. -/
theorem reflTransGen_turn (hw : IsSliced w b t) (hx : x.2.2 < lineLength w t x.1)
    (h : ReflTransGen (Passes w) x y) : y.2.2 < lineLength w t y.1 ∧
      ReflTransGen (Passes w) (turn y) (turn x) := by
  induction h with
  | refl => exact ⟨hx, .refl⟩
  | tail _ h ih => exact ⟨(h.turn hw ih.1).1, .head (h.turn hw ih.1).2 ih.2⟩

/-- A strand goes on unless it has reached the top running upwards or the bottom running
downwards. -/
theorem exists_passes_iff (hx : x.1 ≤ w.length) :
    (∃ y, Passes w x y) ↔ x.1 ≠ if x.2.1 then 0 else w.length := by
  obtain ⟨j, c, a⟩ := x
  constructor
  · rintro ⟨y, i, s, ⟨c', a'⟩, hs, h, -⟩
    have := (List.getElem?_eq_some_iff.1 hs).1
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    cases c'
    · simp
    · simpa using this.ne
  · intro h
    cases c
    · have hj : j < w.length := lt_of_le_of_ne hx (by simpa using h)
      exact ⟨_, j, w[j], (true, a), List.getElem?_eq_getElem hj, rfl, rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using h : j ≠ 0)
      exact ⟨_, i, w[i], (false, a), List.getElem?_eq_getElem hx, rfl, rfl⟩

/-- **A strand that comes in leaves the diagram.**  A strand which does not come from a row goes on
until it reaches the top running upwards or the bottom running downwards. -/
theorem exists_reflTransGen_passes (hw : IsSliced w b t) (hx : x.1 ≤ w.length)
    (hx' : x.2.2 < lineLength w t x.1) (h : ∀ z, ¬ Passes w z x) :
    ∃ y, ReflTransGen (Passes w) x y ∧ y.1 = if y.2.1 then 0 else w.length := by
  have hle : ∀ {z}, ReflTransGen (Passes w) x z → z.1 ≤ w.length := fun hz => by
    rcases hz.cases_tail with rfl | ⟨u, -, i, s, e, hs, -, rfl⟩
    · exact hx
    · have := (List.getElem?_eq_some_iff.1 hs).1
      dsimp only
      split_ifs <;> omega
  by_contra! hne
  let S := {z // ReflTransGen (Passes w) x z}
  have hfin : Finite S := by
    refine Set.Finite.subset (s := Set.Iic w.length ×ˢ Set.univ ×ˢ
      Set.Iio ((Finset.range (w.length + 1)).sup (lineLength w t) + 1))
      ((Set.finite_Iic _).prod (Set.finite_univ.prod (Set.finite_Iio _))) fun z hz =>
        ⟨hle hz, trivial, Set.mem_Iio.2 (Nat.lt_succ_of_lt ((reflTransGen_turn hw hx' hz).1.trans_le
          (Finset.le_sup (f := lineLength w t) (Finset.mem_range.2 (Nat.lt_succ_of_le (hle hz))))))⟩
  choose σ hσ using fun z : S => (exists_passes_iff (hle z.2)).2 (hne z.1 z.2)
  let f : S → S := fun z => ⟨σ z, z.2.tail (hσ z)⟩
  have hf : Function.Injective f := fun z z' hz => by
    have h1 := ((hσ z).turn hw (reflTransGen_turn hw hx' z.2).1).2
    have h2 := ((hσ z').turn hw (reflTransGen_turn hw hx' z'.2).1).2
    rw [show σ z = σ z' from congrArg Subtype.val hz] at h1
    exact Subtype.ext (by simpa [turn_turn] using congrArg turn (passes_unique h1 h2))
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hf ⟨x, .refl⟩
  have h1 := hσ z
  rw [show σ z = x from congrArg Subtype.val hz] at h1
  exact h _ h1

/-- A passage through a row of the upper part of a diagram. -/
theorem Passes.append_right (h : Passes v x y) (w : List (List Elementary)) : Passes (v ++ w) x y := by
  obtain ⟨i, s, e, hs, hx, hy⟩ := h
  exact ⟨i, s, e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hs).1, hs], hx, hy⟩

/-- A passage through a row of the lower part of a diagram, whose lines have larger numbers
there. -/
theorem Passes.append_left (h : Passes w x y) (v : List (List Elementary)) :
    Passes (v ++ w) (v.length + x.1, x.2) (v.length + y.1, y.2) := by
  obtain ⟨i, s, e, hs, rfl, rfl⟩ := h
  refine ⟨v.length + i, s, e, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hs]
  all_goals dsimp only; split_ifs <;> rfl

end Published2.OneManifold

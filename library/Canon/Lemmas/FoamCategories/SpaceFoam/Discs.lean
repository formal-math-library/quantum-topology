/-
Crossings, dots and marks as discs of lists of slices.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Pictures

/-!
# Nodes of pictures of seams in discs

A crossing of two seams fills a disc with four marked points, a dot one without marked points, and a
minimum one with two marked points.  These discs may be turned once around.

## Main definitions

* `FoamCat.SpaceFoam.cups`, `FoamCat.SpaceFoam.caps`: nested minima and maxima.
* `FoamCat.SpaceFoam.crossing`: the picture of a crossing in a disc.
* `FoamCat.SpaceFoam.IsTurnable`: a picture that may be turned once around.

## Main results

* `FoamCat.SpaceFoam.IsTurnable.isRound`: a disc may be turned with its picture.
* `FoamCat.SpaceFoam.isTurnable_crossing`, `FoamCat.SpaceFoam.isTurnable_nil`,
  `FoamCat.SpaceFoam.isTurnable_cup`: crossings, dots and marks may be turned.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy

namespace FoamCat.SpaceFoam

attribute [local simp] Node.dom Node.cod

variable {ι : Type} {X : ι → Colour} {P : ι → List Layer × List ℕ} {O : Finset ℕ}
  {x y : List ℕ} {D : List Layer} {k p n : ℕ}

/-! ### Nested minima and maxima -/

/-- Nested minima of the colours `c`, the outermost one first. -/
def cups : List ℕ → List Layer
  | [] => []
  | k :: c => ([], .cup k, []) :: beside [k] (cups c) [k]

/-- Nested maxima of the colours `c`, the innermost one first. -/
def caps : List ℕ → List Layer
  | [] => []
  | k :: c => (c.reverse, .cap k, c) :: caps c

theorem isPath_cups (c : List ℕ) : IsPath [] (cups c) (c ++ c.reverse) := by
  induction c with
  | nil => rfl
  | cons k c ih => exact ⟨rfl, by simpa using ih.beside [k] [k]⟩

theorem isPath_caps (c : List ℕ) : IsPath (c.reverse ++ c) (caps c) [] := by
  induction c with
  | nil => rfl
  | cons k c ih => exact ⟨by simp, by simpa using ih⟩

/-- Nested minima in a list of slices. -/
theorem draws_mins {u v : List ℕ} : Draws P (u ++ v) (mins u.length n) D y ↔ ∃ c, c.length = n ∧
    y = u ++ (c ++ (c.reverse ++ v)) ∧ D = beside u (cups c) v := by
  induction n generalizing u v D with
  | zero =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hc
      exact ⟨rfl, by simp⟩
  | succ n ih =>
    rw [mins_succ', draws_min]
    constructor
    · rintro ⟨u', k, v', D, hu, h₁, rfl, h⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj h₁ hu.symm
      obtain ⟨c, rfl, rfl, rfl⟩ := (ih (u := u ++ [k]) (v := k :: v)).1 (by simpa using h)
      exact ⟨k :: c, rfl, by simp, by simp [cups, beside_beside]⟩
    · rintro ⟨_ | ⟨k, c⟩, hc, rfl, rfl⟩
      · cases hc
      · refine ⟨u, k, v, _, rfl, rfl, by simp [cups, beside_beside]; rfl, ?_⟩
        have h := (ih (u := u ++ [k]) (v := k :: v)).2 ⟨c, by simpa using hc, by simp, rfl⟩
        simpa using h

/-- Nested maxima in a list of slices. -/
theorem draws_maxes {u : List ℕ} : Draws P (u ++ x) (maxes u.length n) D y ↔ ∃ c v,
    c.length = n ∧ x = c.reverse ++ (c ++ v) ∧ y = u ++ v ∧ D = beside u (caps c) v := by
  induction n generalizing x D with
  | zero =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], x, rfl, rfl, rfl, rfl⟩
    · rintro ⟨c, v, hc, rfl, rfl, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hc
      exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [maxes_succ, draws_max]
    constructor
    · rintro ⟨u', k, v', D, hu, h₁, rfl, h⟩
      obtain ⟨q, rfl, rfl⟩ := exists_eq_append h₁ (by omega)
      obtain ⟨c, v, rfl, h₂, rfl, rfl⟩ := ih.1 (by simpa using h)
      obtain ⟨rfl, rfl⟩ := List.append_inj h₂ (by simpa using hu)
      exact ⟨k :: c, v, rfl, by simp, rfl, by simp [caps]⟩
    · rintro ⟨_ | ⟨k, c⟩, v, hc, rfl, rfl, rfl⟩
      · cases hc
      · obtain rfl : c.length = n := by simpa using hc
        refine ⟨u ++ c.reverse, k, c ++ v, _, by simp, by simp, by simp [caps]; rfl, ?_⟩
        simpa using ih.2 ⟨c, v, rfl, rfl, rfl, rfl⟩

/-! ### Discs that may be turned -/

/-- The picture `(p.1, p.2)` in a disc is led once around itself, to the left. -/
def turnLeft (p : List Layer × List ℕ) : List Layer :=
  cups p.2.reverse ++ (beside p.2.reverse p.1 p.2 ++ beside [] (caps p.2) p.2)

/-- The picture `(p.1, p.2)` in a disc is led once around itself, to the right. -/
def turnRight (p : List Layer × List ℕ) : List Layer :=
  cups p.2 ++ (beside p.2 p.1 p.2.reverse ++ beside p.2 (caps p.2.reverse) [])

/-- The picture `p` in a disc is equivalent to the ones in which it is led once around itself. -/
def IsTurnable (O : Finset ℕ) (p : List Layer × List ℕ) : Prop :=
  ∀ u v, Equivalent O (u ++ v) (u ++ (p.2 ++ v)) (beside u (turnLeft p) v) (beside u p.1 v) ∧
    Equivalent O (u ++ v) (u ++ (p.2 ++ v)) (beside u (turnRight p) v) (beside u p.1 v)

/-- A disc may be turned with its picture when it is enough to turn the picture alone. -/
theorem IsTurnable.isRound {i : ι} (h : IsTurnable O (P i)) (hn : (P i).2.length = 2 * (X i).2) :
    IsRound X P O i := by
  have key₁ : ∀ u v D y, Draws P (u ++ v) (mins u.length (2 * (X i).2) ++
      .disc (u.length + 2 * (X i).2) i :: maxes u.length (2 * (X i).2)) D y ↔
      y = u ++ ((P i).2 ++ v) ∧ D = beside u (turnLeft (P i)) v := by
    intro u v D y
    rw [draws_append, ← hn]
    constructor
    · rintro ⟨_, _, D, rfl, h, h'⟩
      obtain ⟨c, hc, rfl, rfl⟩ := draws_mins.1 h
      obtain ⟨u', v', D, hu, h₁, rfl, h₂⟩ := draws_disc.1 h'
      obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := u ++ c) (by simpa using h₁) (by simp [hu, hc])
      rw [List.append_assoc] at h₂
      obtain ⟨e, v', he, h₃, rfl, rfl⟩ := draws_maxes.1 h₂
      obtain ⟨rfl, h₃⟩ := List.append_inj h₃ (by simp [hc, he])
      obtain ⟨h₄, h₅⟩ := List.append_inj h₃ he.symm
      subst h₄ h₅
      simp [turnLeft, beside_beside]
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, _, beside (u ++ (P i).2.reverse) (P i).1 ((P i).2 ++ v) ++
        beside u (caps (P i).2) ((P i).2 ++ v), ?_,
        draws_mins.2 ⟨(P i).2.reverse, by simp, rfl, rfl⟩,
        draws_disc.2 ⟨u ++ (P i).2.reverse, (P i).2 ++ v, _, by simp, by simp, rfl, ?_⟩⟩
      · simp [turnLeft, beside_beside]
      · rw [List.append_assoc]
        exact draws_maxes.2 ⟨(P i).2, _, rfl, rfl, rfl, rfl⟩
  have key₂ : ∀ u v D y, Draws P (u ++ v) (mins u.length (2 * (X i).2) ++
      .disc (u.length + 2 * (X i).2) i :: maxes (u.length + 2 * (X i).2) (2 * (X i).2)) D y ↔
      y = u ++ ((P i).2 ++ v) ∧ D = beside u (turnRight (P i)) v := by
    intro u v D y
    rw [draws_append, ← hn]
    constructor
    · rintro ⟨_, _, D, rfl, h, h'⟩
      obtain ⟨c, hc, rfl, rfl⟩ := draws_mins.1 h
      obtain ⟨u', v', D, hu, h₁, rfl, h₂⟩ := draws_disc.1 h'
      obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := u ++ c) (by simpa using h₁) (by simp [hu, hc])
      rw [← hu] at h₂
      obtain ⟨e, v', he, h₃, rfl, rfl⟩ := draws_maxes.1 h₂
      obtain ⟨h₄, h₃⟩ := List.append_inj h₃ (by simp [he])
      obtain ⟨rfl, rfl⟩ := List.append_inj h₃ (by simp [hc, he])
      obtain rfl : c = (P i).2 := by simpa using h₄.symm
      simp [turnRight, beside_beside]
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, _, beside (u ++ (P i).2) (P i).1 ((P i).2.reverse ++ v) ++
        beside (u ++ (P i).2) (caps (P i).2.reverse) v, ?_, draws_mins.2 ⟨(P i).2, rfl, rfl, rfl⟩,
        draws_disc.2 ⟨u ++ (P i).2, (P i).2.reverse ++ v, _, by simp, by simp, rfl, ?_⟩⟩
      · simp [turnRight, beside_beside]
      · have h := draws_maxes (P := P) (u := u ++ (P i).2) (n := (P i).2.length)
          (x := (P i).2 ++ ((P i).2.reverse ++ v)) (y := u ++ ((P i).2 ++ v)).2
          ⟨(P i).2.reverse, v, by simp, by simp, by simp, rfl⟩
        simpa using h
  rintro u v l ⟨p, j, hl, hl'⟩
  obtain ⟨rfl, rfl⟩ : u.length = p ∧ i = j := by simpa using hl
  obtain rfl | rfl := hl'
  · exact ⟨⟨_, (key₂ u v _ _).2 ⟨rfl, rfl⟩⟩, fun D y hD => by
      obtain ⟨rfl, rfl⟩ := (key₂ u v D y).1 hD
      exact ⟨rfl, (h u v).2⟩⟩
  · exact ⟨⟨_, (key₁ u v _ _).2 ⟨rfl, rfl⟩⟩, fun D y hD => by
      obtain ⟨rfl, rfl⟩ := (key₁ u v D y).1 hD
      exact ⟨rfl, (h u v).1⟩⟩

/-- The picture of a crossing in a disc with the upward strands `a, b, a, b`. -/
def crossing (a b : ℕ) : List Layer × List ℕ :=
  ([([], .cup a, []), ([a, a], .cup b, []), ([a], .cross a b, [b])], [a, b, a, b])

theorem isPath_crossing (a b : ℕ) : IsPath [] (crossing a b).1 (crossing a b).2 := by
  simp [crossing]

/-- A crossing is turned, its first strand being led around below it. -/
theorem equivalent_crossing_left {a b : ℕ} (h : a ≠ b) (u v : List ℕ) :
    Equivalent O (u ++ v) (u ++ (b :: a :: b :: a :: v))
      [(u, .cup a, v), (u ++ [a], .cup a, a :: v), (u ++ [a, a, a], .cup b, a :: v),
        (u ++ [a, a], .cross a b, b :: a :: v), (u, .cap a, b :: a :: b :: a :: v)]
      [(u, .cup b, v), (u ++ [b, b], .cup a, v), (u ++ [b], .cross b a, a :: v)] := by
  have h₁ := (Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.exchange u [] (b :: a :: v) (.cap a) (.cross a b))
    [(u, .cup a, v), (u ++ [a], .cup a, a :: v), (u ++ [a, a, a], .cup b, a :: v)] []
    (by simp) (by simp)).symm
  have h₂ := (Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.exchange u [a] (a :: v) (.cap a) (.cup b))
    [(u, .cup a, v), (u ++ [a], .cup a, a :: v)] [(u, .cross a b, b :: a :: v)]
    (by simp) (by simp)).symm
  have h₃ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.zigzagRight u (a :: v) a) [(u, .cup a, v)]
    [(u ++ [a], .cup b, a :: v), (u, .cross a b, b :: a :: v)] (by simp) (by simp)
  have h₄ := (Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.turnCup u (a :: v) h.symm) [(u, .cup a, v)] [] (by simp) (by simp)).symm
  have h₅ := (Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.exchange u [] v (.cup b) (.cup a)) [] [(u ++ [b], .cross b a, a :: v)]
    (by simp) (by simp)).symm
  simp only [Node.dom, Node.cod, List.nil_append, List.cons_append, List.append_assoc,
    List.append_nil] at h₁ h₂ h₃ h₄ h₅
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- A crossing is turned, its last strand being led around below it. -/
theorem equivalent_crossing_right {a b : ℕ} (h : a ≠ b) (u v : List ℕ) :
    Equivalent O (u ++ v) (u ++ (b :: a :: b :: a :: v))
      [(u, .cup b, v), (u ++ [b], .cup a, b :: v), (u ++ [b, a, a], .cup b, b :: v),
        (u ++ [b, a], .cross a b, b :: b :: v), (u ++ [b, a, b, a], .cap b, v)]
      [(u, .cup b, v), (u ++ [b, b], .cup a, v), (u ++ [b], .cross b a, a :: v)] := by
  have h₁ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.exchange (u ++ [b, a]) [] v (.cross a b) (.cap b))
    [(u, .cup b, v), (u ++ [b], .cup a, b :: v), (u ++ [b, a, a], .cup b, b :: v)] []
    (by simp) (by simp)
  have h₂ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.zigzagLeft (u ++ [b, a, a]) v b)
    [(u, .cup b, v), (u ++ [b], .cup a, b :: v)] [(u ++ [b, a], .cross a b, v)]
    (by simp) (by simp)
  have h₃ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (b :: a :: b :: a :: v))
    (.turnCup (u ++ [b]) v h) [(u, .cup b, v)] [] (by simp) (by simp)
  simp only [Node.dom, Node.cod, List.nil_append, List.cons_append, List.append_assoc,
    List.append_nil] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

/-- A crossing in a disc may be turned once around. -/
theorem isTurnable_crossing {a b : ℕ} (h : a ≠ b) : IsTurnable O (crossing a b) := by
  refine fun u v => ⟨?_, ?_⟩
  · have h₁ := (equivalent_crossing_left (O := O) h (u ++ [b, a, b]) ([b, a, b] ++ v)).within
      (x := u ++ v) (y := u ++ (a :: b :: a :: b :: v)) [(u, .cup b, v), (u ++ [b], .cup a, b :: v),
        (u ++ [b, a], .cup b, a :: b :: v)]
      [(u ++ [b, a], .cap b, a :: b :: a :: b :: a :: b :: v),
        (u ++ [b], .cap a, b :: a :: b :: a :: b :: v), (u, .cap b, a :: b :: a :: b :: v)]
      (by simp) (by simp)
    have h₂ := (equivalent_crossing_left (O := O) h.symm (u ++ [b, a]) ([a, b] ++ v)).within
      (x := u ++ v) (y := u ++ (a :: b :: a :: b :: v)) [(u, .cup b, v), (u ++ [b], .cup a, b :: v)]
      [(u ++ [b], .cap a, b :: a :: b :: a :: b :: v), (u, .cap b, a :: b :: a :: b :: v)]
      (by simp) (by simp)
    have h₃ := (equivalent_crossing_left (O := O) h (u ++ [b]) ([b] ++ v)).within
      (x := u ++ v) (y := u ++ (a :: b :: a :: b :: v)) [(u, .cup b, v)]
      [(u, .cap b, a :: b :: a :: b :: v)] (by simp) (by simp)
    have h₄ := equivalent_crossing_left (O := O) h.symm u v
    simp only [crossing, turnLeft, cups, caps, List.cons_append, List.nil_append, List.append_nil,
      List.reverse_cons, List.reverse_nil, beside_nil_right, beside_cons]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans (h₃.trans h₄))
  · have h₁ := (equivalent_crossing_right (O := O) h (u ++ [a, b, a]) ([a, b, a] ++ v)).within
      (x := u ++ v) (y := u ++ (a :: b :: a :: b :: v)) [(u, .cup a, v), (u ++ [a], .cup b, a :: v),
        (u ++ [a, b], .cup a, b :: a :: v)]
      [(u ++ [a, b, a, b, a, b], .cap a, b :: a :: v),
        (u ++ [a, b, a, b, a], .cap b, a :: v), (u ++ [a, b, a, b], .cap a, v)]
      (by simp) (by simp)
    have h₂ := (equivalent_crossing_right (O := O) h.symm (u ++ [a, b]) ([b, a] ++ v)).within
      (x := u ++ v) (y := u ++ (a :: b :: a :: b :: v)) [(u, .cup a, v), (u ++ [a], .cup b, a :: v)]
      [(u ++ [a, b, a, b, a], .cap b, a :: v), (u ++ [a, b, a, b], .cap a, v)]
      (by simp) (by simp)
    have h₃ := (equivalent_crossing_right (O := O) h (u ++ [a]) ([a] ++ v)).within
      (x := u ++ v) (y := u ++ (a :: b :: a :: b :: v)) [(u, .cup a, v)]
      [(u ++ [a, b, a, b], .cap a, v)] (by simp) (by simp)
    have h₄ := equivalent_crossing_right (O := O) h.symm u v
    simp only [crossing, turnRight, cups, caps, List.cons_append, List.nil_append, List.append_nil,
      List.reverse_cons, List.reverse_nil, beside_nil_right, beside_cons]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- A disc without marked points may be turned once around. -/
theorem isTurnable_nil (D : List Layer) : IsTurnable O (D, []) := fun u v => by
  simpa [turnLeft, turnRight, cups, caps] using .refl _

/-- A mark on a seam may be turned once around. -/
theorem isTurnable_cup (k : ℕ) : IsTurnable O ([([], .cup k, [])], [k, k]) := by
  refine fun u v => ⟨?_, ?_⟩
  · have h₁ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (k :: k :: v))
      (.zigzagRight (u ++ [k]) (k :: k :: v) k) [(u, .cup k, v), (u ++ [k], .cup k, k :: v)]
      [(u, .cap k, k :: k :: v)] (by simp) (by simp)
    have h₂ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (k :: k :: v))
      (.zigzagRight u (k :: v) k) [(u, .cup k, v)] [] (by simp) (by simp)
    simp only [turnLeft, cups, caps, List.cons_append, List.nil_append, List.append_nil,
      List.reverse_cons, List.reverse_nil, beside_nil_right, beside_cons]
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.append_nil] at h₁ h₂
    exact h₁.trans h₂
  · have h₁ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (k :: k :: v))
      (.zigzagLeft (u ++ [k, k]) (k :: v) k) [(u, .cup k, v), (u ++ [k], .cup k, k :: v)]
      [(u ++ [k, k], .cap k, v)] (by simp) (by simp)
    have h₂ := Equivalent.of_move_between (O := O) (x := u ++ v) (y := u ++ (k :: k :: v))
      (.zigzagLeft (u ++ [k]) v k) [(u, .cup k, v)] [] (by simp) (by simp)
    simp only [turnRight, cups, caps, List.cons_append, List.nil_append, List.append_nil,
      List.reverse_cons, List.reverse_nil, beside_nil_right, beside_cons]
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.append_nil] at h₁ h₂
    exact h₁.trans h₂

end FoamCat.SpaceFoam

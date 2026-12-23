/-
Lists of slices without their shading, and moves which need no new zigzags.
-/
import Canon.PlanarAlgebra.Shaded.Tangle

/-!
# Lists of slices without their shading

The moves of planar isotopy change the number of strands on the left of a disc by an even number,
so they keep the shading, and a list of slices may be moved about without looking at it.

A list of slices reduces to another when, wherever it fits, it is carried to the other by exchanges
of heights, full turns and the removal of zigzags. Reductions may be used inside every list.

## Main definitions

* `FurtherNotions.PlanarIsotopy.Runs`: a list of slices fits between two numbers of strands.
* `FurtherNotions.PlanarIsotopy.IsoIn`: isotopy of such lists.
* `FurtherNotions.PlanarIsotopy.Red`: a list of slices reduces to another.

## Main results

* `FurtherNotions.PlanarIsotopy.Red.down_list`, `FurtherNotions.PlanarIsotopy.Red.up_list`: two lists
  side by side exchange heights.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour}

/-- The slices of `w`, read upwards, fit one above the other, starting from `a` strands and ending
with `b`, whatever their shading. -/
def Runs (X : ι → Colour) : ℕ → List (Slice ι) → ℕ → Prop
  | a, [], b => a = b
  | a, g :: w, b => g.pos + g.inp ≤ a ∧ Runs X (a - g.inp + g.out X) w b

/-- Isotopy of lists of slices from `a` strands to `b`. -/
def IsoIn (X : ι → Colour) (a b : ℕ) : List (Slice ι) → List (Slice ι) → Prop :=
  Relation.EqvGen fun w w' => Runs X a w b ∧ Runs X a w' b ∧ Step X w w'

/-- Wherever `w` fits, `w'` fits too and is isotopic to `w`. -/
def Red (X : ι → Colour) (w w' : List (Slice ι)) : Prop :=
  ∀ a b, Runs X a w b → Runs X a w' b ∧ IsoIn X a b w w'

/-- The slices of `w` with `p` further strands on their left. -/
def sh (p : ℕ) (w : List (Slice ι)) : List (Slice ι) :=
  w.map (Slice.shift p)

section Shift

/-- The empty list, moved to the right, is empty. -/
@[simp]
theorem sh_nil (p : ℕ) : sh p ([] : List (Slice ι)) = [] := rfl

/-- A list is moved to the right slice by slice. -/
@[simp]
theorem sh_cons (p : ℕ) (g : Slice ι) (w : List (Slice ι)) :
    sh p (g :: w) = g.shift p :: sh p w := rfl

/-- Two joined lists are moved to the right one by one. -/
@[simp]
theorem sh_append (p : ℕ) (w w' : List (Slice ι)) : sh p (w ++ w') = sh p w ++ sh p w' :=
  List.map_append

/-- A list moved to the right has the same length. -/
@[simp]
theorem length_sh (p : ℕ) (w : List (Slice ι)) : (sh p w).length = w.length :=
  List.length_map _

/-- A minimum moved to the right is a minimum at the new position. -/
@[simp]
theorem shift_min (p q : ℕ) : (Slice.min q : Slice ι).shift p = Slice.min (p + q) := rfl

/-- A maximum moved to the right is a maximum at the new position. -/
@[simp]
theorem shift_max (p q : ℕ) : (Slice.max q : Slice ι).shift p = Slice.max (p + q) := rfl

/-- A disc moved to the right is the same disc at the new position. -/
@[simp]
theorem shift_disc (p q : ℕ) (i : ι) : (Slice.disc q i).shift p = Slice.disc (p + q) i := rfl

/-- If a slice is moved to the right twice, the numbers of strands add up. -/
theorem shift_shift (p q : ℕ) (g : Slice ι) : (g.shift q).shift p = g.shift (p + q) := by
  cases g <;> simp [Nat.add_assoc]

/-- If a list is moved to the right twice, the numbers of strands add up. -/
@[simp]
theorem sh_sh (p q : ℕ) (w : List (Slice ι)) : sh p (sh q w) = sh (p + q) w := by
  simp [sh, Function.comp_def, shift_shift]

/-- A list moved by no strand stays the same. -/
@[simp]
theorem sh_zero (w : List (Slice ι)) : sh 0 w = w := by
  have h : (Slice.shift 0 : Slice ι → Slice ι) = id := by
    funext g
    cases g <;> simp
  simp [sh, h]

/-- A slice moved by `p` strands has `p` more strands on its left. -/
@[simp]
theorem pos_shift (p : ℕ) (g : Slice ι) : (g.shift p).pos = p + g.pos := by cases g <;> rfl

/-- A moved slice takes the same number of strands from below. -/
@[simp]
theorem inp_shift (p : ℕ) (g : Slice ι) : (g.shift p).inp = g.inp := by cases g <;> rfl

/-- A moved slice sends the same number of strands upwards. -/
@[simp]
theorem out_shift (p : ℕ) (g : Slice ι) : (g.shift p).out X = g.out X := by cases g <;> rfl

/-- A moved slice holds the same disc. -/
@[simp]
theorem name?_shift (p : ℕ) (g : Slice ι) : (g.shift p).name? = g.name? := by cases g <;> rfl

/-- A slice put at its own position stays the same. -/
theorem setPos_pos (g : Slice ι) : g.setPos g.pos = g := by cases g <;> rfl

/-- A slice put at a position further to the right is the slice moved by the difference. -/
theorem setPos_eq_shift (g : Slice ι) (p q : ℕ) (h : q = p + g.pos) : g.setPos q = g.shift p := by
  subst h; rfl

end Shift

section Runs

variable {a b c : ℕ} {w w' : List (Slice ι)}

/-- Two lists which fit one above the other can be joined. -/
theorem Runs.append (h : Runs X a w b) (h' : Runs X b w' c) : Runs X a (w ++ w') c := by
  induction w generalizing a with
  | nil => cases h; exact h'
  | cons g w ih => exact ⟨h.1, ih h.2⟩

/-- If a joined list fits, its two parts fit one above the other. -/
theorem Runs.of_append (h : Runs X a (w ++ w') c) : ∃ b, Runs X a w b ∧ Runs X b w' c := by
  induction w generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons g w ih =>
    obtain ⟨b, h₁, h₂⟩ := ih h.2
    exact ⟨b, ⟨h.1, h₁⟩, h₂⟩

/-- The number of strands below a list determines the number of strands above it. -/
theorem Runs.eq (h : Runs X a w b) (h' : Runs X a w c) : b = c := by
  induction w generalizing a with
  | nil => exact h.symm.trans h'
  | cons g w ih => exact ih h.2 h'.2

/-- A list of slices moved to the right, with further strands on both sides. -/
theorem Runs.shift (h : Runs X a w b) (p r : ℕ) : Runs X (p + a + r) (sh p w) (p + b + r) := by
  induction w generalizing a with
  | nil => cases h; rfl
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨by simp; omega, ?_⟩
    have h := ih h₂
    simp only [inp_shift, out_shift]
    rwa [show p + a + r - g.inp + g.out X = p + (a - g.inp + g.out X) + r by omega]

/-- The same with the numbers of strands computed by the caller. -/
theorem Runs.sh_of (h : Runs X a w b) {p a' b' : ℕ} (ha : p + a ≤ a') (hb : b' + a = b + a') :
    Runs X a' (sh p w) b' := by
  have h' := h.shift p (a' - (p + a))
  rwa [show p + a + (a' - (p + a)) = a' by omega,
    show p + b + (a' - (p + a)) = b' by omega] at h'

/-- A nonempty list of slices moved to the right starts from the strands on its left. -/
theorem Runs.of_shift {p : ℕ} (h : Runs X a (sh p w) b) (hp : p ≤ a) :
    ∃ b', b = p + b' ∧ Runs X (a - p) w b' := by
  induction w generalizing a with
  | nil => exact ⟨a - p, by have : a = b := h; omega, rfl⟩
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := h
    simp only [pos_shift, inp_shift, out_shift] at h₁ h₂
    obtain ⟨b', rfl, h⟩ := ih h₂ (by omega)
    refine ⟨b', rfl, by omega, ?_⟩
    rwa [show a - p - g.inp + g.out X = a - g.inp + g.out X - p by omega]

end Runs

section IsoIn

variable {a b c : ℕ} {w w' w'' u v : List (Slice ι)}

/-- Every list is isotopic to itself. -/
theorem IsoIn.refl (X : ι → Colour) (a b : ℕ) (w : List (Slice ι)) : IsoIn X a b w w :=
  Relation.EqvGen.refl _

/-- Isotopy of lists is symmetric. -/
theorem IsoIn.symm (h : IsoIn X a b w w') : IsoIn X a b w' w :=
  Relation.EqvGen.symm _ _ h

/-- Isotopy of lists is transitive. -/
theorem IsoIn.trans (h : IsoIn X a b w w') (h' : IsoIn X a b w' w'') : IsoIn X a b w w'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Of two isotopic lists one fits exactly when the other one does. -/
theorem IsoIn.runs_iff (h : IsoIn X a b w w') : Runs X a w b ↔ Runs X a w' b := by
  induction h with
  | rel _ _ h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Isotopic lists of slices are isotopic above and below others. -/
theorem IsoIn.context (h : IsoIn X a b w w') {a' b' : ℕ} (hu : Runs X a' u a)
    (hv : Runs X b v b') : IsoIn X a' b' (u ++ w ++ v) (u ++ w' ++ v) := by
  induction h with
  | rel w w' h =>
    refine Relation.EqvGen.rel _ _ ⟨(hu.append h.1).append hv, (hu.append h.2.1).append hv, ?_⟩
    obtain ⟨u', v', l, l', rfl, rfl, hs⟩ := h.2.2
    exact ⟨u ++ u', v' ++ v, l, l', by simp, by simp, hs⟩
  | refl _ => exact IsoIn.refl ..
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two isotopic lists stay isotopic when the same list is put above them. -/
theorem IsoIn.append_right (h : IsoIn X a b w w') {b' : ℕ} (hv : Runs X b v b') :
    IsoIn X a b' (w ++ v) (w' ++ v) := by
  simpa using h.context (u := []) rfl hv

/-- Two isotopic lists stay isotopic when the same list is put below them. -/
theorem IsoIn.append_left (h : IsoIn X a b w w') {a' : ℕ} (hu : Runs X a' u a) :
    IsoIn X a' b (u ++ w) (u ++ w') := by
  simpa using h.context (v := []) hu rfl

end IsoIn

section Red

variable {w w' w'' u u' v v' l l' : List (Slice ι)}

/-- Every list reduces to itself. -/
theorem Red.refl (X : ι → Colour) (w : List (Slice ι)) : Red X w w :=
  fun a b h => ⟨h, IsoIn.refl X a b w⟩

/-- Reductions can be made one after the other. -/
theorem Red.trans (h : Red X w w') (h' : Red X w' w'') : Red X w w'' := fun a b hw =>
  have h₁ := h a b hw
  have h₂ := h' a b h₁.1
  ⟨h₂.1, h₁.2.trans h₂.2⟩

/-- Joined lists can be reduced part by part. -/
theorem Red.append (h : Red X u u') (h' : Red X v v') : Red X (u ++ v) (u' ++ v') := by
  intro a b hw
  obtain ⟨c, hu, hv⟩ := hw.of_append
  have h₁ := h a c hu
  have h₂ := h' c b hv
  exact ⟨h₁.1.append h₂.1, (h₁.2.append_right hv).trans (h₂.2.append_left h₁.1)⟩

/-- A reduction inside a list. -/
theorem Red.mid (h : Red X l l') (u v : List (Slice ι)) : Red X (u ++ l ++ v) (u ++ l' ++ v) :=
  ((Red.refl X u).append h).append (Red.refl X v)

/-- A single move that keeps every fitting list fitting is a reduction. -/
theorem Red.of_step (hs : Step X l l') (h : ∀ a b, Runs X a l b → Runs X a l' b) : Red X l l' :=
  fun a b hl => ⟨h a b hl, Relation.EqvGen.rel _ _ ⟨hl, h a b hl, hs⟩⟩

/-- A move read backwards is a reduction if the new list fits wherever the old one does. -/
theorem Red.of_step_symm (hs : Step X l' l) (h : ∀ a b, Runs X a l b → Runs X a l' b) :
    Red X l l' :=
  fun a b hl => ⟨h a b hl, (Relation.EqvGen.rel _ _ ⟨h a b hl, hl, hs⟩ : IsoIn X a b l' l).symm⟩

/-- Removal of a zigzag. -/
theorem Red.zigzag (X : ι → Colour) (p : ℕ) : Red X [Slice.min p, Slice.max (p + 1)] [] := by
  refine Red.of_step ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨p, Or.inl rfl⟩, rfl⟩⟩ fun a b h => ?_
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [Slice.inp, Slice.out, Slice.pos] at h₁ h₂ h₃
  show a = b
  have : a - 0 + 2 - 2 + 0 = b := h₃
  omega

/-- Removal of the other zigzag. -/
theorem Red.zigzag' (X : ι → Colour) (p : ℕ) : Red X [Slice.min (p + 1), Slice.max p] [] := by
  refine Red.of_step ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨p, Or.inr rfl⟩, rfl⟩⟩ fun a b h => ?_
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [Slice.inp, Slice.out, Slice.pos] at h₁ h₂ h₃
  show a = b
  have : a - 0 + 2 - 2 + 0 = b := h₃
  omega

/-- A slice put at the position `p` has `p` strands on its left. -/
theorem pos_setPos (g : Slice ι) (p : ℕ) : (g.setPos p).pos = p := by cases g <;> rfl

/-- The number of strands that enter a slice does not depend on its position. -/
theorem inp_setPos (g : Slice ι) (p : ℕ) : (g.setPos p).inp = g.inp := by cases g <;> rfl

/-- The number of strands that leave a slice does not depend on its position. -/
theorem out_setPos (g : Slice ι) (p : ℕ) : (g.setPos p).out X = g.out X := by cases g <;> rfl

/-- A slice moves below a slice on its left. -/
theorem Red.down (g h : Slice ι) (d : ℕ) :
    Red X [g, h.setPos (g.pos + g.out X + d)] [h.setPos (g.pos + g.inp + d), g] := by
  refine Red.of_step ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inl ⟨g, h, d, rfl, rfl⟩)⟩
    fun a b hr => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hr
  rw [pos_setPos, inp_setPos] at h₂
  rw [inp_setPos, out_setPos] at h₃
  have h₃ : a - g.inp + g.out X - h.inp + h.out X = b := h₃
  refine ⟨by rw [pos_setPos, inp_setPos]; omega, ?_, ?_⟩
  · rw [inp_setPos, out_setPos]; omega
  · rw [inp_setPos, out_setPos]
    show a - h.inp + h.out X - g.inp + g.out X = b
    omega

/-- A slice moves above a slice on its left. -/
theorem Red.up (g h : Slice ι) (d : ℕ) :
    Red X [h.setPos (g.pos + g.inp + d), g] [g, h.setPos (g.pos + g.out X + d)] := by
  refine Red.of_step_symm ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inl ⟨g, h, d, rfl, rfl⟩)⟩
    fun a b hr => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hr
  rw [pos_setPos, inp_setPos] at h₁
  rw [inp_setPos, out_setPos] at h₂ h₃
  have h₃ : a - h.inp + h.out X - g.inp + g.out X = b := h₃
  refine ⟨by omega, by rw [pos_setPos, inp_setPos]; omega, ?_⟩
  rw [inp_setPos, out_setPos]
  show a - g.inp + g.out X - h.inp + h.out X = b
  omega

end Red

section Shift

variable {a b : ℕ} {w w' u v : List (Slice ι)}

/-- Nested minima moved to the right are nested minima. -/
theorem sh_mins (p q n : ℕ) : sh p (mins q n : List (Slice ι)) = mins (p + q) n := by
  simp [sh, mins, Function.comp_def, Nat.add_assoc]

/-- Nested maxima moved to the right are nested maxima. -/
theorem sh_maxes (p q n : ℕ) : sh p (maxes q n : List (Slice ι)) = maxes (p + q) n := by
  simp [sh, maxes, Function.comp_def, Nat.add_assoc]

/-- A move remains a move when further strands are added on the left. -/
theorem step_sh {w w' : List (Slice ι)} (h : Step X w w') (p : ℕ) :
    Step X (sh p w) (sh p w') := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine ⟨sh p u, sh p v, sh p l, sh p l',
    by simp, by simp, ?_⟩
  obtain ⟨⟨q, rfl | rfl⟩, rfl⟩ | ⟨g, h, d, rfl, rfl⟩ | ⟨q, i, rfl, h⟩ := h
  · exact Or.inl ⟨⟨p + q, Or.inl rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨p + q, Or.inr rfl⟩, rfl⟩
  · refine Or.inr (Or.inl ⟨g.shift p, h, d, ?_, ?_⟩) <;>
      cases g <;> cases h <;>
      simp [Slice.setPos, Slice.pos, Slice.out, Slice.inp, Nat.add_assoc]
  · refine Or.inr (Or.inr ⟨p + q, i, rfl, ?_⟩)
    rcases h with rfl | rfl
    · left; simp [sh_mins, sh_maxes, Nat.add_assoc]
    · right; simp [sh_mins, sh_maxes, Nat.add_assoc]

/-- Two isotopic lists stay isotopic when further strands are added on both sides. -/
theorem IsoIn.shift (h : IsoIn X a b w w') (p r : ℕ) :
    IsoIn X (p + a + r) (p + b + r) (sh p w) (sh p w') := by
  induction h with
  | rel w w' h =>
    exact Relation.EqvGen.rel _ _ ⟨h.1.shift p r, h.2.1.shift p r, step_sh h.2.2 p⟩
  | refl _ => exact IsoIn.refl ..
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Over no strand, the empty list is isotopic to itself only. -/
theorem IsoIn.eq_nil_iff (h : IsoIn X 0 0 w w') : w = [] ↔ w' = [] := by
  induction h with
  | rel w w' h =>
    obtain ⟨h₁, -, u, v, l, l', rfl, rfl, h⟩ := h
    obtain ⟨⟨q, rfl | rfl⟩, rfl⟩ | ⟨g, h, d, rfl, rfl⟩ | ⟨q, i, rfl, rfl | rfl⟩ := h
    · refine ⟨fun h => by simp at h, fun h => ?_⟩
      simp only [List.append_nil, List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h₂, h₃, -⟩ := h₁
      simp only [Slice.inp, Slice.out, Slice.pos] at h₂ h₃
      omega
    · refine ⟨fun h => by simp at h, fun h => ?_⟩
      simp only [List.append_nil, List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h₂, h₃, -⟩ := h₁
      simp only [Slice.inp, Slice.out, Slice.pos] at h₂ h₃
      omega
    all_goals simp
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A reduction with further strands on the left. -/
theorem Red.shift (h : Red X w w') (p : ℕ) : Red X (sh p w) (sh p w') := by
  intro a b hw
  by_cases hp : p ≤ a
  · obtain ⟨b', rfl, h'⟩ := hw.of_shift hp
    obtain ⟨h₁, h₂⟩ := h _ _ h'
    have h₃ := h₁.shift p 0
    have h₄ := h₂.shift p 0
    rw [Nat.add_zero, Nat.add_zero, Nat.add_sub_cancel' hp] at h₃ h₄
    exact ⟨h₃, h₄⟩
  · cases w with
    | nil =>
      rw [(h 0 0 rfl).2.eq_nil_iff.1 rfl]
      exact ⟨hw, IsoIn.refl ..⟩
    | cons g w =>
      have := hw.1
      simp only [pos_shift] at this
      omega

end Shift

section Exchange

variable {a b : ℕ} {u v : List (Slice ι)}

/-- A reduction inside a list, between lists given in any form. -/
theorem Red.at {l l' w w' : List (Slice ι)} (h : Red X l l') (u v : List (Slice ι))
    (hw : w = u ++ l ++ v) (hw' : u ++ l' ++ v = w') : Red X w w' := by
  subst hw hw'
  exact h.mid u v

/-- A slice moves below a list of slices on its left. -/
theorem Red.down_block (hu : Runs X a u b) (p d : ℕ) (h : Slice ι) :
    Red X (sh p u ++ [h.setPos (p + b + d)])
      (h.setPos (p + a + d) :: sh p u) := by
  induction u generalizing a with
  | nil => cases hu; exact Red.refl X _
  | cons g u ih =>
    obtain ⟨h₁, h₂⟩ := hu
    refine (Red.at (ih h₂) [g.shift p] [] (by simp) rfl).trans
      (Red.at (Red.down (g.shift p) h (a - g.inp - g.pos + d)) [] (sh p u) ?_ ?_)
    · rw [pos_shift, out_shift, show p + g.pos + g.out X + (a - g.inp - g.pos + d) =
        p + (a - g.inp + g.out X) + d by omega]
      simp
    · rw [pos_shift, inp_shift, show p + g.pos + g.inp + (a - g.inp - g.pos + d) =
        p + a + d by omega]
      simp

/-- A slice moves above a list of slices on its left. -/
theorem Red.up_block (hu : Runs X a u b) (p d : ℕ) (h : Slice ι) :
    Red X (h.setPos (p + a + d) :: sh p u)
      (sh p u ++ [h.setPos (p + b + d)]) := by
  induction u generalizing a with
  | nil => cases hu; exact Red.refl X _
  | cons g u ih =>
    obtain ⟨h₁, h₂⟩ := hu
    refine (Red.at (Red.up (g.shift p) h (a - g.inp - g.pos + d)) [] (sh p u)
      ?_ ?_).trans (Red.at (ih h₂) [g.shift p] [] rfl (by simp))
    · rw [pos_shift, inp_shift, show p + g.pos + g.inp + (a - g.inp - g.pos + d) =
        p + a + d by omega]
      simp
    · rw [pos_shift, out_shift, show p + g.pos + g.out X + (a - g.inp - g.pos + d) =
        p + (a - g.inp + g.out X) + d by omega]
      simp

/-- The list `v` moves below the list `u`, which stands on its left. -/
theorem Red.down_list (hu : Runs X a u b) {p q q' : ℕ} (hq : p + b ≤ q) (hq' : q' + b = q + a)
    (v : List (Slice ι)) :
    Red X (sh p u ++ sh q v)
      (sh q' v ++ sh p u) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain rfl : q' = p + a + d := by omega
  clear hq hq'
  induction v with
  | nil => simpa using Red.refl X _
  | cons h v ih =>
    refine (Red.at (Red.down_block hu p (d + h.pos) h) [] (sh (p + b + d) v)
      ?_ rfl).trans (Red.at ih [h.setPos (p + a + (d + h.pos))] [] (by simp) ?_)
    · rw [setPos_eq_shift h (p + b + d) _ (by omega)]; simp
    · rw [setPos_eq_shift h (p + a + d) _ (by omega)]; simp

/-- The list `v` moves above the list `u`, which stands on its left. -/
theorem Red.up_list (hu : Runs X a u b) {p q q' : ℕ} (hq : p + a ≤ q) (hq' : q' + a = q + b)
    (v : List (Slice ι)) :
    Red X (sh q v ++ sh p u)
      (sh p u ++ sh q' v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain rfl : q' = p + b + d := by omega
  clear hq hq'
  induction v with
  | nil => simpa using Red.refl X _
  | cons h v ih =>
    refine (Red.at ih [h.setPos (p + a + (d + h.pos))] [] ?_ rfl).trans
      (Red.at (Red.up_block hu p (d + h.pos) h) [] (sh (p + b + d) v)
      (by simp) ?_)
    · rw [setPos_eq_shift h (p + a + d) _ (by omega)]; simp
    · rw [setPos_eq_shift h (p + b + d) _ (by omega)]; simp

end Exchange

end FurtherNotions.PlanarIsotopy

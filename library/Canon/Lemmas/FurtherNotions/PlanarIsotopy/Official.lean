/-
Isotopy of pictures and isotopy of their lists of slices.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SliceMoves

/-!
# Isotopy of pictures

The moves of planar isotopy keep the shading and the discs. So two pictures are isotopic when their
lists of slices are isotopic without regard to the shading.

## Main results

* `FurtherNotions.PlanarIsotopy.isotopic_iff`: isotopy of pictures and of lists of slices agree.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {Y : Colour} {a b : ℕ} {s : Bool} {w w' u v : List (Slice ι)}

/-- The region around every disc of `w` has the shading which the colour of the disc asks for. -/
def IsShaded (X : ι → Colour) (s : Bool) (w : List (Slice ι)) : Prop :=
  ∀ g ∈ w, ∀ i, g.name? = some i → shade s g.pos = (X i).1

/-- A list of slices is valid exactly when it leads from `a` to `b` strands and all its discs have
the shading that they ask for. -/
theorem valid_iff : Valid X s a w b ↔ Runs X a w b ∧ IsShaded X s w := by
  induction w generalizing a with
  | nil => simp [Valid, Runs, IsShaded]
  | cons g w ih =>
    have h : g.Fits X s a ↔
        g.pos + g.inp ≤ a ∧ ∀ i, g.name? = some i → shade s g.pos = (X i).1 := by
      cases g <;> simp [Slice.Fits, Slice.pos, Slice.inp, Slice.name?]
    simp only [Valid, Runs, IsShaded, List.forall_mem_cons, ih, h]
    tauto

/-- The discs of a composite list have their shading exactly when those of both parts do. -/
theorem isShaded_append : IsShaded X s (u ++ v) ↔ IsShaded X s u ∧ IsShaded X s v := by
  simp only [IsShaded, List.forall_mem_append]

/-- The discs of a list have their shading exactly when the disc of the first slice, if any, and the
discs of the rest do. -/
theorem isShaded_cons {g : Slice ι} : IsShaded X s (g :: w) ↔
    (∀ i, g.name? = some i → shade s g.pos = (X i).1) ∧ IsShaded X s w :=
  List.forall_mem_cons

/-- In the empty list there is no disc to be shaded. -/
theorem isShaded_nil (X : ι → Colour) (s : Bool) : IsShaded X s [] := nofun

/-- Minima contain no disc to be shaded. -/
theorem isShaded_mins (X : ι → Colour) (s : Bool) (p n : ℕ) : IsShaded X s (mins p n) := by
  intro g hg i hi
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
  exact absurd hi nofun

/-- Maxima contain no disc to be shaded. -/
theorem isShaded_maxes (X : ι → Colour) (s : Bool) (p n : ℕ) : IsShaded X s (maxes p n) := by
  intro g hg i hi
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
  exact absurd hi nofun

/-- A move keeps the shading. -/
theorem isShaded_iff_of_step (h : Step X w w') : IsShaded X s w ↔ IsShaded X s w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  suffices h : IsShaded X s l ↔ IsShaded X s l' by simp only [isShaded_append, h]
  have hout : ∀ g : Slice ι, (g.out X).bodd = false := fun g => by cases g <;> simp [Slice.out]
  have hinp : ∀ g : Slice ι, g.inp.bodd = false := fun g => by cases g <;> simp [Slice.inp]
  obtain ⟨⟨q, rfl | rfl⟩, rfl⟩ | ⟨g, h, d, rfl, rfl⟩ | ⟨q, i, rfl, rfl | rfl⟩ := h
  · simp [IsShaded, Slice.name?]
  · simp [IsShaded, Slice.name?]
  · simp [IsShaded, name?_setPos, pos_setPos, shade, Nat.bodd_add, hout, hinp, and_comm]
  all_goals simp [isShaded_append, isShaded_cons, isShaded_mins, isShaded_maxes, isShaded_nil,
    Slice.name?, Slice.pos, shade, Nat.bodd_add]

/-- Two pictures are isotopic when their lists of slices are isotopic without regard to the
shading. -/
theorem isotopic_iff {T T' : Picture X Y} :
    Isotopic T T' ↔ IsoIn X 0 (2 * Y.2) T.word T'.word := by
  have hr : ∀ T : Picture X Y, Runs X 0 T.word (2 * Y.2) := fun T => (valid_iff.1 T.valid).1
  constructor
  · intro h
    induction h with
    | rel T T' h => exact Relation.EqvGen.rel _ _ ⟨hr T, hr T', h⟩
    | refl _ => exact IsoIn.refl ..
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · have key : ∀ w w', IsoIn X 0 (2 * Y.2) w w' →
        (∀ T : Picture X Y, T.word = w → ∃ T' : Picture X Y, T'.word = w' ∧ Isotopic T T') ∧
        ∀ T : Picture X Y, T.word = w' → ∃ T' : Picture X Y, T'.word = w ∧ Isotopic T T' := by
      intro w w' h
      induction h with
      | rel w w' h =>
        obtain ⟨h₁, h₂, h⟩ := h
        have hp := IsoIn.perm_discs (Relation.EqvGen.rel _ _ ⟨h₁, h₂, h⟩ : IsoIn X _ _ w w')
        constructor
        · rintro T rfl
          exact ⟨⟨w', valid_iff.2 ⟨h₂, (isShaded_iff_of_step h).1 (valid_iff.1 T.valid).2⟩,
            hp.nodup_iff.1 T.nodup, fun i => hp.mem_iff.1 (T.mem i)⟩, rfl,
            Relation.EqvGen.rel _ _ h⟩
        · rintro T rfl
          exact ⟨⟨w, valid_iff.2 ⟨h₁, (isShaded_iff_of_step h).2 (valid_iff.1 T.valid).2⟩,
            hp.nodup_iff.2 T.nodup, fun i => hp.mem_iff.2 (T.mem i)⟩, rfl,
            Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)⟩
      | refl w => exact ⟨fun T h => ⟨T, h, Relation.EqvGen.refl _⟩,
          fun T h => ⟨T, h, Relation.EqvGen.refl _⟩⟩
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ =>
        constructor
        · intro T hT
          obtain ⟨T₁, h₁, h₂⟩ := ih₁.1 T hT
          obtain ⟨T₂, h₃, h₄⟩ := ih₂.1 T₁ h₁
          exact ⟨T₂, h₃, h₂.trans _ _ _ h₄⟩
        · intro T hT
          obtain ⟨T₁, h₁, h₂⟩ := ih₂.2 T hT
          obtain ⟨T₂, h₃, h₄⟩ := ih₁.2 T₁ h₁
          exact ⟨T₂, h₃, h₂.trans _ _ _ h₄⟩
    intro h
    obtain ⟨T₁, h₁, h₂⟩ := (key _ _ h).1 T rfl
    obtain rfl : T₁ = T' := by
      cases T₁; cases T'
      cases h₁
      rfl
    exact h₂

end FurtherNotions.PlanarIsotopy

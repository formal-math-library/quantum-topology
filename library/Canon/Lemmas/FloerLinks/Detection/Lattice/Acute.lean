/-
Lemmas only: acute sets of lattice squares.
-/
import Canon.Lemmas.Grid.CubicalTiles.Cube
import Mathlib.Logic.Relation

/-!
# Acute sheets

At a vertex of the lattice the eight cubes fall into sectors, two neighbours being in one sector
when the square between them is not a sheet.  The sheets are acute at the vertex if no sector
reaches sheets from both sides of an axis.  Then a sector has a direction on each axis from which
it reaches sheets, it is closed under steps against its directions, and each of its steps that
stays in it crosses no sheet.

## Main results

* `FloerLinks.Lattice.IsAcuteAt.sameSector_flip_iff`: a step stays in the sector exactly when
  it crosses no sheet.
* `FloerLinks.Lattice.IsAcuteAt.exists_direction`: the direction of a sector.
* `FloerLinks.Lattice.isAcuteAt_split`: new sheets between octants of different colours keep
  the sheets acute when each colour of a sector has a direction.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

/-- An octant at a vertex of the lattice, by its sides: `Grid.Cubical.Octant`. -/
abbrev Octant : Type := Grid.Cubical.Octant

/-- The side of the octant on the axis normal to the plane. -/
def Octant.side (o : Octant) : Plane → Bool
  | .xy => o.2.2
  | .xz => o.2.1
  | .yz => o.1

/-- The neighbouring octant across the plane. -/
def Octant.flip (o : Octant) : Plane → Octant
  | .xy => (o.1, o.2.1, !o.2.2)
  | .xz => (o.1, !o.2.1, o.2.2)
  | .yz => (!o.1, o.2.1, o.2.2)

/-- Flipping changes the side on its axis. -/
@[simp] theorem Octant.side_flip_self (o : Octant) (p : Plane) :
    (o.flip p).side p = !o.side p := by
  cases p <;> rfl

/-- Flipping keeps the other sides. -/
theorem Octant.side_flip_of_ne (o : Octant) {p q : Plane} (h : q ≠ p) :
    (o.flip p).side q = o.side q := by
  cases p <;> cases q <;> first | rfl | exact absurd rfl h

/-- Flipping twice does nothing. -/
@[simp] theorem Octant.flip_flip (o : Octant) (p : Plane) : (o.flip p).flip p = o := by
  cases p <;> simp [Octant.flip]

/-- The cube in the octant at a vertex, by its lowest vertex. -/
def octantCube (v : Vertex) (o : Octant) : Vertex :=
  ⟨v.x - if o.1 then 0 else 1, v.y - if o.2.1 then 0 else 1, v.z - if o.2.2 then 0 else 1⟩

/-- The square at a vertex between an octant and its neighbour across the plane. -/
def octantFace (v : Vertex) (o : Octant) : Plane → Square
  | .xy => ⟨⟨v.x - if o.1 then 0 else 1, v.y - if o.2.1 then 0 else 1, v.z⟩, .xy⟩
  | .xz => ⟨⟨v.x - if o.1 then 0 else 1, v.y, v.z - if o.2.2 then 0 else 1⟩, .xz⟩
  | .yz => ⟨⟨v.x, v.y - if o.2.1 then 0 else 1, v.z - if o.2.2 then 0 else 1⟩, .yz⟩

/-- The square between two octants is the same from either of them. -/
@[simp] theorem octantFace_flip (v : Vertex) (o : Octant) (p : Plane) :
    octantFace v (o.flip p) p = octantFace v o p := by
  cases p <;> rfl

/-- The octant lies on its own side of its faces. -/
theorem cubeOn_octantFace (v : Vertex) (o : Octant) (p : Plane) :
    (octantFace v o p).cubeOn (o.side p) = octantCube v o := by
  obtain ⟨a, b, c⟩ := o
  cases p <;> cases a <;> cases b <;> cases c <;>
    simp [octantFace, octantCube, Square.cubeOn, Octant.side, Plane.normal]

variable (sheets : Set Square) (v : Vertex)

/-- The octant reaches a sheet on the axis normal to the plane. -/
def IsExposed (o : Octant) (p : Plane) : Prop :=
  octantFace v o p ∈ sheets

/-- Two octants at the vertex are neighbours with no sheet between them. -/
def IsOctantStep (o o' : Octant) : Prop :=
  ∃ p, ¬IsExposed sheets v o p ∧ o' = o.flip p

/-- Two octants at the vertex are in one sector. -/
def SameSector : Octant → Octant → Prop :=
  Relation.ReflTransGen (IsOctantStep sheets v)

/-- No sector at the vertex reaches sheets from both sides of an axis. -/
def IsAcuteAt : Prop :=
  ∀ o o' p, SameSector sheets v o o' → IsExposed sheets v o p → IsExposed sheets v o' p →
    o.side p = o'.side p

variable {sheets v} {o o' : Octant} {p : Plane}

/-- Exposure is seen from both sides. -/
theorem isExposed_flip_iff : IsExposed sheets v (o.flip p) p ↔ IsExposed sheets v o p := by
  simp only [IsExposed, octantFace_flip]

/-- Being in one sector is symmetric. -/
theorem SameSector.symm (h : SameSector sheets v o o') : SameSector sheets v o' o := by
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h.swap
  obtain ⟨q, hq, rfl⟩ := hab
  exact ⟨q, fun he => hq (isExposed_flip_iff.1 he), by simp⟩

/-- A step across no sheet stays in the sector. -/
theorem SameSector.flip (h : ¬IsExposed sheets v o p) : SameSector sheets v o (o.flip p) :=
  .single ⟨p, h, rfl⟩

/-- **A step stays in the sector exactly when it crosses no sheet.** -/
theorem IsAcuteAt.sameSector_flip_iff (h : IsAcuteAt sheets v) :
    SameSector sheets v o (o.flip p) ↔ ¬IsExposed sheets v o p := by
  refine ⟨fun hs he => ?_, SameSector.flip⟩
  have := h o (o.flip p) p hs he (isExposed_flip_iff.2 he)
  simp at this

/-- The direction of the sector of an octant on each axis: outward on the sheets it reaches. -/
def IsDirection (sheets : Set Square) (v : Vertex) (o : Octant) (d : Plane → ℤ) : Prop :=
  (∀ p, d p = 0 ↔ ∀ o', SameSector sheets v o o' → ¬IsExposed sheets v o' p) ∧
    ∀ o' p, SameSector sheets v o o' → IsExposed sheets v o' p →
      d p = if o'.side p then -1 else 1

/-- **An acute sector has a direction.** -/
theorem IsAcuteAt.exists_direction (h : IsAcuteAt sheets v) (o : Octant) :
    ∃ d : Plane → ℤ, IsDirection sheets v o d := by
  classical
  let d : Plane → ℤ := fun p =>
    if hp : ∃ o', SameSector sheets v o o' ∧ IsExposed sheets v o' p then
      if hp.choose.side p then -1 else 1
    else 0
  refine ⟨d, fun p => ?_, fun o' p hs he => ?_⟩
  · by_cases hp : ∃ o', SameSector sheets v o o' ∧ IsExposed sheets v o' p
    · refine iff_of_false ?_ fun hn => hn _ hp.choose_spec.1 hp.choose_spec.2
      simp only [d, dif_pos hp]
      split_ifs <;> decide
    · refine iff_of_true (by simp only [d, dif_neg hp]) fun o' hs he => hp ⟨o', hs, he⟩
  · have hp : ∃ o', SameSector sheets v o o' ∧ IsExposed sheets v o' p := ⟨o', hs, he⟩
    simp only [d, dif_pos hp,
      h _ _ p (hp.choose_spec.1.symm.trans hs) hp.choose_spec.2 he]

/-- A step against the direction of a sector stays in it and crosses no sheet. -/
theorem IsDirection.sameSector_flip {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    (hs : SameSector sheets v o o') (hp : d p ≠ if o'.side p then -1 else 1) :
    ¬IsExposed sheets v o' p ∧ SameSector sheets v o (o'.flip p) :=
  have he : ¬IsExposed sheets v o' p := fun he => hp (hd.2 o' p hs he)
  ⟨he, hs.trans (SameSector.flip he)⟩

/-- Acuteness depends only on which squares at the vertex are sheets. -/
theorem IsAcuteAt.congr {sheets' : Set Square} {w : Vertex} (h : IsAcuteAt sheets v)
    (hw : ∀ o p, IsExposed sheets' w o p ↔ IsExposed sheets v o p) : IsAcuteAt sheets' w := by
  intro o o' p hs he he'
  refine h o o' p (Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hs) ((hw o p).1 he)
    ((hw o' p).1 he')
  obtain ⟨q, hq, rfl⟩ := hab
  exact ⟨q, fun he => hq ((hw a q).2 he), rfl⟩

/-- A vertex with no sheet is acute. -/
theorem isAcuteAt_of_forall_not (h : ∀ o p, ¬IsExposed sheets v o p) : IsAcuteAt sheets v :=
  fun o _ p _ he => absurd he (h o p)

/-- The sheets at the vertex are the old ones and the squares between neighbouring octants of
different colours. -/
def IsSplitAt {α : Type*} (sheets sheets' : Set Square) (v : Vertex) (colour : Octant → α) :
    Prop :=
  ∀ o p, IsExposed sheets' v o p ↔ IsExposed sheets v o p ∨ colour (o.flip p) ≠ colour o

/-- A sector after a split is inside an old sector and has one colour. -/
theorem IsSplitAt.sameSector {α : Type*} {sheets' : Set Square} {colour : Octant → α}
    (h : IsSplitAt sheets sheets' v colour) (hs : SameSector sheets' v o o') :
    SameSector sheets v o o' ∧ colour o' = colour o := by
  induction hs with
  | refl => exact ⟨.refl, rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨q, hq, rfl⟩ := hab
    rw [h] at hq
    push Not at hq
    exact ⟨ih.1.trans (SameSector.flip hq.1), hq.2.trans ih.2⟩

/-- **Splitting along colours keeps acuteness**, if in each sector every colour reaches old sheets
and other colours from one side of each axis only. -/
theorem isAcuteAt_split {α : Type*} {sheets' : Set Square} {colour : Octant → α}
    (hsplit : IsSplitAt sheets sheets' v colour)
    (hd : ∀ o, ∃ d : Plane → Bool, ∀ o' p, SameSector sheets v o o' → colour o' = colour o →
      IsExposed sheets v o' p ∨ colour (o'.flip p) ≠ colour o' → o'.side p = d p) :
    IsAcuteAt sheets' v := fun o o' p hs he he' => by
  obtain ⟨d, hd⟩ := hd o
  obtain ⟨hs₁, hc⟩ := hsplit.sameSector hs
  rw [hd o p .refl rfl ((hsplit o p).1 he), hd o' p hs₁ hc ((hsplit o' p).1 he')]

end FloerLinks.Lattice

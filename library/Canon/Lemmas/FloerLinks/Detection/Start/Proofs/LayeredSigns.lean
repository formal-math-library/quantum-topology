/-
Lemmas only: two-sided interfaces of lattice cubes with layered signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CubeMove
import Canon.Lemmas.FloerLinks.Detection.Lattice.Layout

/-!
# Layered signs on an interface

A finite set of cubes is two-sided when round each vertex its cubes are one sector of its boundary
squares and the other cubes one more.  Signs on the boundary squares are layered when at each
vertex they are equal, or the squares there come in two layers along one axis and the signs grow
from one layer to the other.  This is what sampling a function with a monotone tangential axis on
a subdivided interface gives, and it makes the squares of the two signs the levels `0` and `1` of
a layout with a curve between them.

## Main definitions

* `FloerLinks.Lattice.IsTwoSided`, `FloerLinks.Lattice.IsLayeredSign`
* `FloerLinks.Lattice.signedLayout`
-/

open Grid.Cubical
open FloerLinks.Detection (outerFaces)

namespace FloerLinks.Lattice

/-- Round each vertex the boundary squares are acute and the cubes of the set and the others are
one sector each. -/
structure IsTwoSided (P : Finset Vertex) : Prop where
  /-- The boundary squares are acute. -/
  acute : ∀ v, IsAcuteAt (↑(outerFaces P) : Set Square) v
  /-- Octants are in one sector just when they are on one side. -/
  sameSector : ∀ v o o', SameSector (↑(outerFaces P) : Set Square) v o o' ↔
    (octantCube v o ∈ P ↔ octantCube v o' ∈ P)

/-- At each vertex the boundary squares have one sign, or come in two layers along an axis with
signs growing from one layer to the other. -/
def IsLayeredSign (P : Finset Vertex) (σ : Square → Bool) : Prop :=
  ∀ v, (∀ o o' p p', IsExposed (↑(outerFaces P) : Set Square) v o p →
      IsExposed (↑(outerFaces P) : Set Square) v o' p' →
        σ (octantFace v o p) = σ (octantFace v o' p')) ∨
    ∃ r t, ∀ o p, IsExposed (↑(outerFaces P) : Set Square) v o p →
      p ≠ r ∧ IsExposed (↑(outerFaces P) : Set Square) v (o.flip r) p ∧
        (o.side r = t → σ (octantFace v (o.flip r) p) = true → σ (octantFace v o p) = true)

/-- The boundary squares with their signs: the positive ones form level `0` and show their
negative sides to the set, the others form level `1` and show theirs to the other cubes. -/
def signedLayout (P : Finset Vertex) (σ : Square → Bool) : Layout where
  squares := outerFaces P
  neg s := σ s == decide (s.cubeOn true ∈ P)
  level s := if σ s then 0 else 1

variable {P : Finset Vertex} {σ : Square → Bool}

/-- The squares of the signed layout. -/
@[simp] theorem sheets_signedLayout : (signedLayout P σ).sheets = ↑(outerFaces P) := rfl

/-- Across an exposed face of an octant the side changes. -/
theorem mem_iff_of_isExposed {v : Vertex} {o : Octant} {p : Plane}
    (h : IsExposed (↑(outerFaces P) : Set Square) v o p) :
    octantCube v (o.flip p) ∈ P ↔ octantCube v o ∉ P := by
  have h' := FloerLinks.Detection.mem_outerFaces.1 (Finset.mem_coe.1 h)
  have e₁ := cubeOn_octantFace v o p
  have e₂ := cubeOn_octantFace_not v o p
  cases hs : o.side p <;> rw [hs] at e₁ e₂ <;> simp only [Bool.not_false, Bool.not_true] at e₂ <;>
    rw [e₁, e₂] at h' <;> tauto

/-- Steps between regions keep the side. -/
theorem mem_iff_of_sameRegion {c c' : Vertex}
    (h : SameRegion (↑(outerFaces P) : Set Square) c c') : c ∈ P ↔ c' ∈ P := by
  induction h with
  | refl => rfl
  | tail _ hab ih =>
    obtain ⟨s, hs, up, rfl, rfl⟩ := hab
    rw [Finset.mem_coe, FloerLinks.Detection.mem_outerFaces, not_not] at hs
    cases up <;> simp only [Bool.not_false, Bool.not_true] <;> tauto

/-- An exposed face of an octant is seen negative just when its sign is that of the side. -/
theorem isNegFace_signedLayout_iff {v : Vertex} {o : Octant} {p : Plane}
    (h : IsExposed (↑(outerFaces P) : Set Square) v o p) :
    IsNegFace (signedLayout P σ).sheets (signedLayout P σ).neg v o p ↔
      (σ (octantFace v o p) = true ↔ octantCube v o ∈ P) := by
  rw [IsNegFace, sheets_signedLayout, and_iff_right h]
  have e₁ := cubeOn_octantFace v o p
  have e₂ := cubeOn_octantFace_not v o p
  have hm := mem_iff_of_isExposed h
  simp only [signedLayout]
  cases hs : o.side p <;> rw [hs] at e₁ e₂ <;> simp only [Bool.not_false, Bool.not_true] at e₂ <;>
    cases hσ : σ (octantFace v o p) <;>
    simp only [e₁, e₂, Bool.beq_eq_decide_eq] <;> simp [hm]

end FloerLinks.Lattice

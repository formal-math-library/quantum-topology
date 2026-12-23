import Canon.Lemmas.SurfaceKnot.Colouring
import Canon.Published2.KnotQuandle.Leg
import Mathlib.Analysis.Convex.Contractible

/-!
# Legs of surfaces in four-space

In the proof of the invariance of the quandle cocycle state sum the legs of a surface in four-space
end above a given height.  They are the official legs that end in the half-space above this height,
which is contractible.

## Main definitions

* `Published2.Links.SurfaceKnot.legHomeomorph`: the spaces of legs agree.

## Main results

* `Published2.Links.SurfaceKnot.isLeg_iff`: the legs agree.
* `Published2.Links.SurfaceKnot.contractibleSpace_above`: the half-space is contractible.
-/

open unitInterval

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (E4 lastCoord Leg up)

/-- **The legs agree**: a path that starts on `S`, does not return to it and ends above the height
`R` is an official leg of `S` with end in the half-space above `R`. -/
theorem isLeg_iff {S : Set E4} {R : ℝ} {γ : C(I, E4)} :
    _root_.SurfaceKnot.IsLeg S R γ ↔ KnotQuandle.IsLeg S {x | R < lastCoord x} γ :=
  ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.3, h.2⟩⟩

/-- **The spaces of legs agree.** -/
def legHomeomorph (S : Set E4) (R : ℝ) :
    Leg S R ≃ₜ {γ : C(I, E4) // KnotQuandle.IsLeg S {x | R < lastCoord x} γ} :=
  (Homeomorph.refl C(I, E4)).subtype fun _ => isLeg_iff

/-- The half-space above a height is contractible. -/
theorem contractibleSpace_above (R : ℝ) : ContractibleSpace {x : E4 | R < lastCoord x} :=
  (convex_halfSpace_gt lastCoord.isLinear R).contractibleSpace
    ⟨(R + 1) • up, by simp [up]⟩

end Published2.Links.SurfaceKnot

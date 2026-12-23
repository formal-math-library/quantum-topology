/-
The standard form of a diagram inside a disc.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Basic
import Canon.Lemmas.FloerLinks.SameLink.CrossParam
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Shrunk tangles

The tangle that a diagram has in a disc is shrunk when it is replaced by a small copy of itself
about a point inside, each end on the rim joined to its copy by a straight stub towards that
point.  Two diagrams that are the same outside the disc then are the same outside a small disc, and
a homeomorphism that carries one tangle onto the other carries one copy onto the other after
rescaling.

## Main definitions

* `FloerLinks.InnerMoves.rescale`: the homothety as a homeomorphism.
* `FloerLinks.InnerMoves.IsShrunk`: the diagram with the shrunk tangle.
* `FloerLinks.InnerMoves.CarriesForwards`: segments are carried forwards along segments.

## Main results

* `FloerLinks.InnerMoves.IsShrunk.corners_eq`: the crossings of the copy.
* `FloerLinks.InnerMoves.rescale_conj_eq`: a rescaled map still fixes the points outside.
-/

open Set Topology GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

/-- The homothety about `o` with the ratio `r`, as a homeomorphism of the plane. -/
def rescale (o : ℝ × ℝ) {r : ℝ} (hr : r ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (AffineEquiv.homothetyUnitsMulHom o (Units.mk0 r hr)).toContinuousAffineEquiv.toHomeomorph

/-- The rescaling is the homothety. -/
@[simp]
theorem rescale_apply (o : ℝ × ℝ) {r : ℝ} (hr : r ≠ 0) (x : ℝ × ℝ) :
    rescale o hr x = AffineMap.homothety o r x := by
  change (AffineEquiv.homothetyUnitsMulHom o (Units.mk0 r hr)) x = _
  simp

/-- The inverse of a rescaling undoes the homothety. -/
@[simp]
theorem rescale_symm_apply_homothety (o : ℝ × ℝ) {r : ℝ} (hr : r ≠ 0) (x : ℝ × ℝ) :
    (rescale o hr).symm (AffineMap.homothety o r x) = x := by
  rw [← rescale_apply o hr, Homeomorph.symm_apply_apply]

/-- The copy of a set about one of its points is no larger, if it is convex. -/
theorem mapsTo_homothety {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) {o : ℝ × ℝ} (ho : o ∈ U) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : MapsTo (AffineMap.homothety o r) U U := fun x hx => by
  rw [AffineMap.homothety_eq_lineMap]
  exact hU.lineMap_mem ho hx hr

/-- What fixes the points outside a set fixes, rescaled, those outside the copy of the set. -/
theorem rescale_conj_eq {U : Set (ℝ × ℝ)} {o : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0)
    {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hG : ∀ x ∉ U, G x = x) {x : ℝ × ℝ}
    (hx : x ∉ AffineMap.homothety o r '' U) :
    (((rescale o hr).symm.trans G).trans (rescale o hr)) x = x := by
  have h : (rescale o hr).symm x ∉ U := fun h =>
    hx ⟨_, h, by rw [← rescale_apply o hr, Homeomorph.apply_symm_apply]⟩
  simp only [Homeomorph.trans_apply, hG _ h, Homeomorph.apply_symm_apply]

/-- `D'` is `D` with the tangle in `U` shrunk: outside it is `D`, and inside its segments are
those of the copy of ratio `r` about `o` and the stubs from the rim towards `o`; its crossings
inside are those of the copy, with the same numbers. -/
structure IsShrunk (U : Set (ℝ × ℝ)) (m : ℕ) (o : ℝ × ℝ) (r : ℝ) (D D' : DrawnDiagram) :
    Prop where
  /-- Outside nothing changes. -/
  agree : AgreeOutside D D' U m
  /-- Crossings stay apart. -/
  apart : CrossingsApart D'
  /-- The rim is reached only where the diagram leaves the disc. -/
  rim : TouchesRimAtEnds D' U
  /-- No crossing is lost. -/
  numCrossings_eq : D'.numCrossings = D.numCrossings
  /-- The segments inside. -/
  inside : {x | ∃ e, InDisc D' U e ∧ x = (D'.tail e, D'.head e)} =
    {x | ∃ e, InDisc D U e ∧
        x = (AffineMap.homothety o r (D.tail e), AffineMap.homothety o r (D.head e))} ∪
      {x | ∃ e, InDisc D U e ∧ D.tail e ∉ interior U ∧
        x = (D.tail e, AffineMap.homothety o r (D.tail e))} ∪
      {x | ∃ e, InDisc D U e ∧ D.head e ∉ interior U ∧
        x = (AffineMap.homothety o r (D.head e), D.head e)}
  /-- The crossings inside are those of the copy. -/
  crossing : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' → m ≤ (c : ℕ) →
    D'.tail (D'.overEdge c') = AffineMap.homothety o r (D.tail (D.overEdge c)) ∧
    D'.head (D'.overEdge c') = AffineMap.homothety o r (D.head (D.overEdge c)) ∧
    D'.tail (D'.underEdge c') = AffineMap.homothety o r (D.tail (D.underEdge c)) ∧
    D'.head (D'.underEdge c') = AffineMap.homothety o r (D.head (D.underEdge c))

/-- The homeomorphism carries every segment of `D` forwards: where it takes a point of a segment
to a point that is no crossing of `D'`, later points go to later points of one segment of `D'`. -/
def CarriesForwards (D D' : DrawnDiagram) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  ∀ (a : Fin D.numEdges), ∀ t ∈ Ioo (0 : ℝ) 1, g (point D a t) ∈ freeSupport D' →
    ∃ e s, s ∈ Ico (0 : ℝ) 1 ∧ g (point D a t) = point D' e s ∧
      ∀ᶠ t' in 𝓝[>] t, ∃ s' ∈ Ioc s 1, g (point D a t') = point D' e s'

namespace IsShrunk

variable {U : Set (ℝ × ℝ)} {m : ℕ} {o : ℝ × ℝ} {r : ℝ} {D D' : DrawnDiagram}

/-- The corners of an inner crossing of the shrunk tangle are the copies of those of the
crossing. -/
theorem corners_eq (h : IsShrunk U m o r D D') {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (hc : (c : ℕ) = c') (hm : m ≤ (c : ℕ)) :
    corners D' c' = AffineMap.homothety o r '' corners D c := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.crossing c c' hc hm
  simp only [corners, image_insert_eq, image_singleton, h₁, h₂, h₃, h₄]

end IsShrunk

end FloerLinks.InnerMoves

end

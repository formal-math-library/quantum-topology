/-
Flat bands in a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredFraming
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation

/-!
# Flat bands in a planar handlebody

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsFlatFraming`: horizontal bands, which run along the collar near the
  banded points.
* `FurtherTheorems.GraphLikeBasis.IsCollaredState`: such bands over a state of the graph.
-/

open scoped Manifold ContDiff
open BordismB Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} {S E : ExtendedSurface} {ι : Type*}

/-- The bands `T` of the handlebody `H`, presented by `κ`, are **flat** with the middle lines `K`:
they run along the collar near the banded points `P` and are horizontal, with the curves `C` at
level zero and the curves `Z q` at the levels `l q`. -/
structure IsFlatFraming (P : BandedPoints S) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) (s : Finset ι) (Z : ι → Set F) (l : ι → ℝ) (C : Set F)
    (T K : Set H.toBordismB.carrier) : Prop where
  /-- The bands run along the collar near the banded points. -/
  framing : IsCollaredFraming P H.toBordismB.outCollar T K
  /-- The middle lines. -/
  curves : κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q}
  /-- The bands are horizontal. -/
  levels : κ '' T ⊆ univ ×ˢ insert 0 (l '' s)

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}

/-- The tangle `T` consists of flat bands over a state of the coloured graph `G` with the diagrams
`D`, and circles round the holes of the loops `f q` above it, at different levels. -/
def IsCollaredState (G : StripGraph F nV nE) (P : BandedPoints S) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) (f : ι → Fin nE) (s : Finset ι) (colour : Fin nE → ℕ)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) (T : Set H.toBordismB.carrier) : Prop :=
  ∃ (C : Set F) (Z : ι → Set F) (l : ι → ℝ) (K : Set H.toBordismB.carrier),
    G.IsTangleState colour D C ∧
    (∀ q ∈ s, 0 < l q ∧ ∃ D', G.IsTangleState (Pi.single (f q) 1) D' (Z q)) ∧ InjOn l s ∧
    IsFlatFraming P H κ s Z l C T K

end FurtherTheorems.GraphLikeBasis

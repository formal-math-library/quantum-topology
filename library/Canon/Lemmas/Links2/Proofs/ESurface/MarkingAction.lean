/-
The action of homeomorphisms on the markings of an extended surface, in the proofs and officially.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Published2.ESurface

/-!
# The action on markings

In the proofs about the moves between the markings of an extended surface, only the homeomorphisms
that fix the boundary pointwise act on the markings, up to isotopies that fix the boundary.  They
are automorphisms of the extended surface, and the image of a marking is the official one.

## Main results

* `Published2.Links.ESurface.markingClassImage_eq`
-/

open scoped Manifold ContDiff
open BordismPresentation Published2.ESurface Set Surface

namespace Published2.Links.ESurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- The orientation-preserving homeomorphisms that fix the boundary are automorphisms. -/
theorem homeoGroup_le_automorphismGroup :
    homeoGroup X.orientation (∅ : Set S) ≤ automorphismGroup X := fun h hh => by
  have hfix (A : Set S) (hA : A ⊆ I.boundary S) : h '' A = A :=
    (image_congr fun x hx => hh.2.1 x (hA hx)).trans (image_id' A)
  exact ⟨hh.1, hfix _ subset_rfl, hfix _ X.markedPoints_subset⟩

/-- **The action on markings.**  The map that a homeomorphism fixing the boundary induces on the
markings, up to isotopies that fix the boundary, takes the class of every marking to the class of
its official image. -/
theorem markingClassImage_eq (h : homeoGroup X.orientation (∅ : Set S)) (M : Marking X) :
    markingClassImage h M.toClass =
      (mapMarking ⟨h, homeoGroup_le_automorphismGroup h.2⟩ M).toClass :=
  congrArg Marking.toClass (eq_of_isImage (isImage_imageMarking h M) (isImage_mapMarking _ M))

end Published2.Links.ESurface

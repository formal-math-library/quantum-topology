import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape
import Canon.Published.PlanarAlgebra.AnnularAction

/-!
# The standard inclusion of the box spaces in a calculus

The standard inclusion `Published.PlanarAlgebra.inclusion` of the `n`-box space of a planar algebra
in its `(n + 1)`-box space adds one through strand on the right. In a calculus of cups, caps and
insertions `PlanarEmbedding.SubfactorCalculus.EndBox.addStrand` does the same to a box.

Every calculus gives a subfactor planar algebra and every subfactor planar algebra gives a calculus,
with isomorphic `n`-box spaces. In both directions the isomorphisms identify the two inclusions.

## Main results

* `Published.Links.AddStrand.addStrand_boxesEquiv`: from a calculus to a subfactor planar algebra.
* `Published.Links.AddStrand.addStrand_boxEquiv`: from a subfactor planar algebra to a calculus.
-/

universe u

namespace Published.Links.AddStrand

open SharedLemmas.PresentedBoxes PlanarEmbedding PlanarEmbedding.SubfactorCalculus ShadedPlanar
open Published.PlanarAlgebra

/-- Let `K` be a calculus. The map `PlanarEmbedding.SubfactorCalculus.EndBox.addStrand` of its boxes
on `n` strings is the inclusion `Published.PlanarAlgebra.inclusion` in the planar algebra of the
boxes of `K`. -/
theorem addStrand_boxesEquiv {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    (K : SubfactorCalculus W) {n : ℕ} (x : K.gr false (2 * n)) :
    EndBox.addStrand (boxesEquiv K n x) =
      boxesEquiv K (n + 1) (inclusion (isSubfactor_operations K).toIsPlanarAlgebra false n x) :=
  (boxesEquiv_incl K x).symm

/-- In the calculus of a subfactor planar algebra the map
`PlanarEmbedding.SubfactorCalculus.EndBox.addStrand` of the boxes on `n` strings is the inclusion
`Published.PlanarAlgebra.inclusion` of the planar algebra. -/
theorem addStrand_boxEquiv {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {n : ℕ} (x : P (false, n)) :
    EndBox.addStrand (boxEquiv h n x) =
      boxEquiv h (n + 1) (inclusion h.toIsPlanarAlgebra false n x) :=
  (boxEquiv_incl x).symm

end Published.Links.AddStrand

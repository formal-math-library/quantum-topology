/-
The variation of the integral of a family of cut-off link pictures: definitions.
-/
import Canon.Lemmas.Kontsevich.Link.Family
import Canon.Lemmas.Kontsevich.Invariance.Variation

/-!
# The variation of the integral along a family of link pictures

Regular families, the order of the end levels and the boundary terms of the derivative of the
integral of a word are notions of the underlying family of pictures
(`Kontsevich.Invariance.PictureFamily.IsRegularOn`, `HasConstantOrderOn`, `wordVariation`).  This
file adds what depends on the components: the boundary terms of the part of degree `m` of the
integral, which lie in the space of chord diagrams on the circles of the components, and the
cut-offs.

## Main definitions

* `LinkPictureFamily.termVariation`: the boundary terms of the derivative of the part of degree
  `m` of the integral of a family of link pictures.
* `LinkPictureFamily.trunc`, `LinkPicture.truncFamily`: the cut-off of a family, and the family
  of the cut-offs of a link picture.
-/

open scoped ContDiff
open ChordDiagram

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPictureFamily

variable (Q : LinkPictureFamily k)

/-- The boundary terms of the derivative in the parameter of the part of degree `m` of the
integral of the link pictures of a family. -/
def termVariation (m : ℕ) (ξ : ℝ) : ReducedSpace ℂ k :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
    ∑ w : Fin m → Fin Q.c × Fin Q.c,
      if ∀ j, (w j).1 < (w j).2 then
        (((wordSign Q.up w : ℤ) : ℂ) * Q.wordVariation w ξ) •
          ReducedSpace.of ℂ (wordDiagram Q.up Q.comp Q.rank w)
      else 0

/-- The family cut off near its critical points: every edge loses the heights at distance at
most `η` from its two ends. -/
def trunc (η : ℝ) : LinkPictureFamily k :=
  { Q with
    lo := fun e u => Q.lo e u + η
    hi := fun e u => Q.hi e u - η }

end LinkPictureFamily

/-- The family of the cut-offs of a link picture, the parameter being the size `η` of the
cut. -/
def LinkPicture.truncFamily (M : LinkPicture k) : LinkPictureFamily k :=
  { M.toPicture.truncFamily with comp := M.comp, order := M.order }

end LinkInvariance

end Kontsevich

end

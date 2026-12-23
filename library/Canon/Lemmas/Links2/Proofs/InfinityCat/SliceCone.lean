import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Extension
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Transport
import Canon.Lemmas.Links2.Proofs.Quasicategory.OverVertex
import Canon.Published2.InfinityCat.SliceOverVertexCone

/-!
# The tautological cone on a slice

The proofs restrict the tautological cone of the slice over a vertex `x` to the full part of the
slice on the morphisms that begin at a vertex with a given property.  In the identification of the
two slices over `x` it is the official cone `Published2.InfinityCat.sliceOverVertexCone`.

## Main results

* `Published2.Links.InfinityCat.sliceCylinder_eq`: the cone on the part is the official cone.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace Published2.Links.InfinityCat

open Published2.InfinityCat

variable {X : SSet.{u}}

/-- **The tautological cone on a part of the slice** over a vertex is the restriction of the official
cone on the slice. -/
theorem sliceCylinder_eq (P : X _⦋0⦌ → Prop) (x : X _⦋0⦌) :
    _root_.InfinityCat.KanExtensions.sliceCylinder P x =
      ((Canon.RelativeExtension.slice P x).ι ≫ (Quasicategory.overVertexIso x).hom) ▷ Δ[1] ≫
        sliceOverVertexCone x := by
  rw [show sliceOverVertexCone x = _ from _root_.InfinityCat.KanExtensions.sliceOverCone_eq x,
    ← comp_whiskerRight_assoc, Category.assoc]
  refine congrArg (fun f => f ▷ Δ[1] ≫ (SSet.overVertex.toConst x).h) ?_
  exact ((congrArg _ (Quasicategory.overVertexIso x).hom_inv_id).trans (Category.comp_id _)).symm

end Published2.Links.InfinityCat

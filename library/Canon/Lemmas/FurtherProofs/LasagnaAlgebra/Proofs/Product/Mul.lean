/-
The product of separated links that is read as the product of diagrams side by side.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.LinkProduct
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.SplitPicturesExist
import Canon.Lemmas.FurtherProofs.SplitProduct.HomologyProduct

/-!
# The product of foam homology on separated links

The product of diagrams side by side, read in split pictures.

* `FurtherProofs.LasagnaAlgebra.sideMul`: the product of separated links.
* `FurtherProofs.LasagnaAlgebra.sideMul_mem_part`: bidegrees add.
-/

open Knot FoamCat GlFoam Lasagna.GlTwo FloerLinks
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The product of homology classes of diagrams side by side. -/
abbrev diagramMul (N : ℕ) (k : Type) [CommRing k] : DiagramProduct N k :=
  fun hs => SplitProduct.splitMul N k hs

variable {N : ℕ} {k : Type} [Field k]

/-- Separated links have split pictures. -/
theorem hasSplitPictures : HasSplitPictures :=
  fun h _ _ hab hA hB => exists_splitPictures h hab hA hB

variable (hone : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k) {L K : SpaceLink}

/-- **The product of classes of separated links**, read as that of diagrams side by side. -/
def sideMul (h : IsSeparated L K) :
    LinkKhR N k L.2 →ₗ[k] LinkKhR N k K.2 →ₗ[k] LinkKhR N k (L.join K h).2 :=
  linkMul (diagramMul N k) hone hD hasSplitPictures h

/-- Where evaluation is injective the value at one picture fixes the bidegree of a class. -/
theorem mem_part_of_eval_mem (hone : Ball.HasOneMovieMap N k) {n : ℕ} {L : Link (𝓡 3) R3 n}
    (P : LinkPicture L) {x : LinkKhR N k L} {p : ℤ × ℤ}
    (hx : LinkKhR.eval P x ∈ KhR.part N k P.target.diagram p) : x ∈ LinkKhR.part L p := by
  classical
  refine ⟨DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x,
    Ball.eval_injective hone P ?_⟩
  obtain ⟨c, hc⟩ := hx
  rw [← hc]
  refine (LinkKhR.eval_lof _ P).trans (congrArg _ ?_)
  show (DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x).1 P = c
  rw [← LinkKhR.component_eval, ← hc, KhR.proj_of_self]

variable (hμ : IsMovieNatural (diagramMul N k)) (hM : Ball.HasLinkMaps N k) (h : IsSeparated L K)

include hμ hM in
/-- In split pictures it is the product of diagrams side by side. -/
theorem eval_sideMul {a b : ℝ} (hab : a ≤ b) (σ : SplitPictures h a b) (x : LinkKhR N k L.2)
    (y : LinkKhR N k K.2) :
    LinkKhR.eval σ.whole (sideMul hone hD h x y) =
      SplitProduct.splitMul N k σ.isBeside.sideBySide (LinkKhR.eval σ.left x)
        (LinkKhR.eval σ.right y) :=
  eval_linkMul hone hD hasSplitPictures hμ hM hab σ x y

include hμ hM in
/-- **Bidegrees add.** -/
theorem sideMul_mem_part {p q : ℤ × ℤ} {x : LinkKhR N k L.2} {y : LinkKhR N k K.2}
    (hx : x ∈ LinkKhR.part L.2 p) (hy : y ∈ LinkKhR.part K.2 q) :
    sideMul hone hD h x y ∈ LinkKhR.part (L.join K h).2 (p + q) := by
  obtain ⟨c, hl, hr⟩ := id h
  obtain ⟨σ⟩ := exists_splitPictures h le_rfl hl hr
  refine mem_part_of_eval_mem hone σ.whole ?_
  rw [eval_sideMul hone hD hμ hM h le_rfl σ]
  exact SplitProduct.splitMul_mem_part N k _ σ.left.target.uncoloured σ.right.target.uncoloured
    σ.whole.target.uncoloured (Ball.eval_mem_part hx _) (Ball.eval_mem_part hy _)

end FurtherProofs.LasagnaAlgebra

end

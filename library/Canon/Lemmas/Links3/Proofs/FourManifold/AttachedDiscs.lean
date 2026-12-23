import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Canon.Published3.FourManifold.AttachedSurfaces
import Canon.TopologicalFour.Immersion.ClosedDisc

/-!
# Attached discs

The discs of a family of plumbed discs are attached to a set, in the sense of the proof of the disc
embedding theorem, exactly when they are attached in the official sense.

## Main results

* `Published3.Links.AttachedDiscs.attachedTo_iff`
-/

open scoped Manifold

namespace Published3.Links.AttachedDiscs

open TopologicalFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

/-- **Plumbed discs attached to a set** are attached in the official sense, as maps of the closed
unit disc. -/
theorem attachedTo_iff (D : DiscEmbedding.PlumbedDiscs J M ι) (X : Set M) :
    D.AttachedTo X ↔ IsAttachedTo (𝓡∂ 2) (fun i (z : ClosedDisc) => D.toFun i (z.val, 0)) X :=
  forall_congr' fun _ =>
    ⟨fun h z => (h z.val (mem_closedBall_zero_iff.2 z.norm_val_le)).trans
        (ClosedDisc.isBoundaryPoint_iff z).symm,
      fun h x hx => (h (.mk x (mem_closedBall_zero_iff.1 hx))).trans
        (ClosedDisc.isBoundaryPoint_iff _)⟩

end Published3.Links.AttachedDiscs

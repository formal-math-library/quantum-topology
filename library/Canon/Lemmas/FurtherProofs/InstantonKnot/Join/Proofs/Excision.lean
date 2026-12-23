/-
The gluing of an excision is a crossing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CrossGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.Surface.TypeCompact

/-!
# Excisions as crossings

The surface of an excision is connected, so the sum of the two manifolds, cut along the two copies
of the surface and glued crosswise, is a crossing.

## Main results

* `FurtherProofs.InstantonKnot.Excision.exists_isCrossing`: the gluing is a crossing.
-/

open scoped Manifold
open Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

namespace Excision

variable {A P B : Marked}

/-- The surface is connected. -/
theorem connectedSpace (E : Excision A P B) : ConnectedSpace E.S := by
  have h1 : IsConnected {y | E.dualLeft y = 1} :=
    isConnected_iff_connectedSpace.2 E.isOddSurface_left.isOfType.connectedSpace
  have h2 : {y | E.dualLeft y = 1} = (fun s => E.left (s, 0)) '' univ := by
    rw [image_univ]
    exact ext E.isDual_left.eq_one_iff
  have h3 : IsInducing fun s => E.left (s, 0) :=
    E.isCrossGluing.isOpenEmbedding_left.isInducing.comp (isEmbedding_prodMkLeft (0 : ℝ)).isInducing
  rw [h2] at h1
  rw [connectedSpace_iff_univ]
  exact ⟨h1.nonempty.of_image, h3.isPreconnected_image.1 h1.isPreconnected⟩

/-- The gluing of an excision is a crossing. -/
theorem exists_isCrossing (E : Excision A P B) : ∃ oS : Manifold.Orientation (𝓡 2) E.S,
    IsCrossing oS (A.orientation.sum P.orientation) B.orientation
      (fun q => Sum.map (fun p => E.left (p, q.2)) (fun p => E.right (p, q.2)) q.1)
      (fun q => Sum.elim (fun p => E.fst (p, q.2)) (fun p => E.snd (p, q.2)) q.1) E.glue := by
  have := E.connectedSpace
  exact E.isCrossGluing.exists_isCrossing

end Excision

end FurtherProofs.InstantonKnot

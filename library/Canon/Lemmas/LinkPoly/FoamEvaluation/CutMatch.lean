/-
Cut drawn diagrams whose pieces correspond.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutPieces

/-!
# Corresponding cut diagrams

A diagram is compared with another one some of whose crossings are smoothed.  After cutting, the
bits of the first correspond to those bits of the second that are no rungs of smoothed crossings,
and their ends to all its spots, an end to an end and the pieces inside the ladders to those inside
the ladders of the crossings that are kept.

* `GlFoam.DrawnDiagram.KeepsBit`: the bit is no rung of a smoothed crossing.
* `GlFoam.DrawnDiagram.CutMatch`: the correspondence.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram) (cuts : Fin D.numEdges → ℕ)

/-- The bit is no rung of a crossing of `S`. -/
def KeepsBit (S : Set (Fin D.numCrossings)) (b : D.Bit cuts) : Prop :=
  ∀ c i, b = .inl (c, i) → c ∈ S → i ≠ 4 ∧ i ≠ 5

variable {D cuts}

/-- A correspondence of the bits of a cut diagram `D` with those of a cut diagram `D'` smoothed at
the crossings of `S`, together with their ends. -/
structure CutMatch (D D' : DrawnDiagram) (S : Set (Fin D'.numCrossings)) where
  /-- The cuts of the carriers of the first diagram. -/
  cuts : Fin D.numEdges → ℕ
  /-- The cuts of the carriers of the second diagram. -/
  cuts' : Fin D'.numEdges → ℕ
  /-- The corresponding crossing. -/
  crossing : Fin D.numCrossings ≃ {c // c ∉ S}
  /-- The corresponding bit. -/
  bit : D.Bit cuts → D'.Bit cuts'
  /-- The corresponding spot. -/
  spot : D.Spot cuts ≃ D'.Spot cuts'
  /-- Different bits have different images. -/
  bit_injective : Function.Injective bit
  /-- No image is a rung of a smoothed crossing. -/
  keeps_bit : ∀ b, D'.KeepsBit cuts' S (bit b)
  /-- Every bit that stays is an image. -/
  exists_bit : ∀ b', D'.KeepsBit cuts' S b' → ∃ b, bit b = b'
  /-- The pieces inside a ladder go to those inside the corresponding ladder. -/
  bit_inner : ∀ c i, bit (.inl (c, i)) = .inl ((crossing c).1, i)
  /-- The inner points of a ladder go to those of the corresponding ladder. -/
  spot_inner : ∀ c k, spot (.inl (c, k)) = .inl ((crossing c).1, k)
  /-- Bits begin at corresponding spots. -/
  spot_src : ∀ b, spot (D.srcSpot cuts b) = D'.srcSpot cuts' (bit b)
  /-- Bits stop at corresponding spots. -/
  spot_tgt : ∀ b, spot (D.tgtSpot cuts b) = D'.tgtSpot cuts' (bit b)

end DrawnDiagram

end GlFoam

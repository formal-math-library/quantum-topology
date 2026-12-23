/-
Diagrams with a doubled component as cables of sliced diagrams.
-/
import Canon.Lemmas.FoamCategories.Kirby.Proofs.BandSum.CabledSlices
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedBand
import Canon.Lemmas.Links2.Proofs.SlicedTangle.FramedTangle

/-!
# Doubled components in sliced diagrams

The layers of a framed tangle with a doubled component are the slices of the cable in which the
strands of this component become two strands each.

## Main results

* `FoamCat.pushOffLayers_map_layerEquiv`
-/

open Canon (TangleEnd)
open Canon.SlicedTangle
open Published2.Links.SlicedTangle (layerEquiv pieceEquiv noCouponEquiv layerEquiv_whisker)
open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {D : TangleStrand r → List (TangleStrand r)}

theorem laneBlock_layerEquiv (hD : IsDoubling D)
    (x : Slice (Option (Fin r)) (NoCoupon (Option (Fin r)))) :
    laneBlock D (layerEquiv (.refl _) (noCouponEquiv _) x) =
      (x.cable D).map (layerEquiv (.refl _) (noCouponEquiv _)) := by
  have key : laneBlock D ([], pieceEquiv (.refl _) (noCouponEquiv _) x.gen, []) =
      (x.gen.cable D).map (layerEquiv (.refl _) (noCouponEquiv _)) := by
    cases x.gen with
    | coupon box => exact nomatch box
    | cup a =>
      rcases (hD a).2 with ⟨b, hb⟩ | ⟨b, c, hb⟩ <;>
        simp [laneBlock, cableLayer, layerSegments, strand_ofUpward, pieceEquiv, Piece.cup,
          Generator.cable, hb, cupsWord, Slice.whisker, layerEquiv]
      rfl
    | cap a =>
      have h := (hD a).1
      change D a.flip = _ at h
      rcases (hD a).2 with ⟨b, hb⟩ | ⟨b, c, hb⟩ <;> rw [hb] at h <;>
        simp [laneBlock, cableLayer, layerSegments, strand_ofUpward, pieceEquiv, Piece.cap,
          Generator.cable, hb, h, capsWord, Slice.whisker, layerEquiv]
      exacts [rfl, ⟨⟨TangleEnd.flip_flip b, rfl, rfl⟩, rfl⟩]
    | crossing a b o =>
      rcases (hD a).2 with ⟨c, hc⟩ | ⟨c, d, hc⟩ <;> rcases (hD b).2 with ⟨e, he⟩ | ⟨e, f, he⟩ <;>
        simp [laneBlock, cableLayer, layerSegments, strand_ofUpward, pieceEquiv, Piece.cross,
          Generator.cable, hc, he, braidWord, passRight, Slice.whisker, layerEquiv, Layer.pass,
          Layer.whisker]
  have h : layerEquiv (.refl _) (noCouponEquiv _) x =
      (x.left, pieceEquiv (.refl _) (noCouponEquiv _) x.gen, x.right) := by
    simp [layerEquiv]
  rw [h, laneBlock_eq, key, Slice.cable, List.map_map, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  simp [layerEquiv_whisker]

/-- **A doubled component is a cable**: the layers of a diagram with a doubled component are the
slices of the cable. -/
theorem pushOffLayers_map_layerEquiv (i : Fin r) (c : Option (Fin r)) (side flip : Bool)
    (w : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r))))) :
    pushOffLayers i c side flip (w.map (layerEquiv (.refl _) (noCouponEquiv _))) =
      (w.flatMap (Slice.cable (pushOffStrands i c side flip))).map
        (layerEquiv (.refl _) (noCouponEquiv _)) := by
  rw [pushOffLayers, List.flatMap_map, List.map_flatMap]
  exact congrArg (w.flatMap ·)
    (funext fun x => laneBlock_layerEquiv (isDoubling_pushOffStrands i c side flip) x)

end FoamCat

/-
Frames along relabellings of codes with fixed slots.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Knot.Movie.DrawnCrossings
import Canon.Bridge.Proofs.Knot.Movie.StillCrossing
import Canon.Lemmas.Diagram.PresentsIso

/-!
# Frames along relabellings

A relabelling between the codes with fixed slots of two oriented codes is, crossing by crossing, a
relabelling of the codes.  So a frame of one of them is a frame of the other, on the same link and
with the same crossings.

## Main definitions

* `FurtherProofs.DiscPair.relabelledFrame`.

## Main results

* `FurtherProofs.DiscPair.exists_isIsoVia_crossing`.
* `FurtherProofs.DiscPair.exists_relabelledFrame`.
-/

noncomputable section

open Diagram
open scoped Manifold

namespace FurtherProofs.DiscPair

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- A relabelling of the codes with fixed slots is a relabelling of the codes, with the same
bijection of the crossings, that respects the directions. -/
theorem exists_isIsoVia_crossing (M : (P.toLinkDiagram o).Relabelling (P'.toLinkDiagram o')) :
    ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4) (hv : P.IsIsoVia P' e r),
      (∀ c : Fin P.numCrossings, e c = M.crossing c) ∧ ∀ d, o'.out (hv.dartEquiv d) = o.out d := by
  have hl : P.loops = P'.loops := Fin.equiv_iff_eq.1 ⟨M.circle⟩
  obtain ⟨e, hec⟩ : ∃ e : P.Crossing ≃ P'.Crossing, M.crossing = e := ⟨_, rfl⟩
  let r : P.Crossing → ZMod 4 := fun c => P'.underInPos o' (e c) - P.underInPos o c
  have hm : ∀ x, (e (P.slotDart o x).1, (P.slotDart o x).2 + r (P.slotDart o x).1) =
      P'.slotDart o' (Prod.map e id x) := fun x => by
    obtain ⟨c, s⟩ := x
    simp [PD.slotDart, r]
    ring
  have he : ∀ x : Fin P.numCrossings × Fin 4, Prod.map e id ((P.toLinkDiagram o).edge x) =
      (P'.toLinkDiagram o').edge (Prod.map e id x) := hec ▸ M.edge_eq
  have hpos : ∀ c, P'.isPositiveAt o' (e c) = P.isPositiveAt o c := hec ▸ M.isPositive_eq
  have hv : P.IsIsoVia P' e r := by
    refine ⟨hl, fun c i => ?_, fun c i => ?_⟩
    · obtain ⟨x, hx⟩ := (P.slotDart o).surjective (c, i)
      have h1 := hm x
      have h2 := hm ((P.toLinkDiagram o).edge x)
      rw [hx] at h1
      erw [PD.slotDart_toLinkDiagram_edge, hx] at h2
      change (e c, i + r c) = _ at h1
      erw [h1, h2, he, PD.slotDart_toLinkDiagram_edge]
      rfl
    · obtain ⟨x, hx⟩ := (P.slotDart o).surjective (c, i)
      have h1 := hm x
      rw [hx] at h1
      change (e c, i + r c) = _ at h1
      rw [h1, ← hx, PD.isOver_slotDart, PD.isOver_slotDart]
      rfl
  refine ⟨e, r, hv, fun c => (DFunLike.congr_fun hec c).symm, fun d => ?_⟩
  obtain ⟨x, rfl⟩ := (P.slotDart o).surjective d
  rw [PD.IsIsoVia.dartEquiv_apply, hm, PD.out_slotDart, PD.out_slotDart]
  simp [Prod.map, hpos x.1]

variable {Y : Σ P : PD, P.Orientation}

/-- The frame with the darts named by another code. -/
def relabelledFrame (F : Knot.Frame Y) {e : Y.1.Crossing ≃ P.Crossing} {r : Y.1.Crossing → ZMod 4}
    (hv : Y.1.IsIsoVia P e r) (ho : ∀ d, o.out (hv.dartEquiv d) = Y.2.out d) :
    Knot.Frame ⟨P, o⟩ where
  n := F.n
  link := F.link
  diagram := F.diagram
  isProjectionOf := F.isProjectionOf
  comp d := F.comp (hv.dartEquiv.symm d)
  par d := F.par (hv.dartEquiv.symm d)
  isMarking := by
    have hout : (hv.mapOrientation Y.2).out = o.out := funext fun d => by
      obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d
      exact (congrArg Y.2.out (hv.dartEquiv.symm_apply_apply d)).trans (ho d).symm
    have hm := hv.isMarking F.isMarking
    simp only [PD.IsMarking, hout] at hm
    exact hm
  loop := (finCongr hv.loops_eq.symm).trans F.loop

/-- The darts of a relabelled frame are at the places of the darts that they rename. -/
theorem relabelledFrame_dartPoint (F : Knot.Frame Y) {e : Y.1.Crossing ≃ P.Crossing}
    {r : Y.1.Crossing → ZMod 4} (hv : Y.1.IsIsoVia P e r)
    (ho : ∀ d, o.out (hv.dartEquiv d) = Y.2.out d) (d : P.Dart) :
    (relabelledFrame F hv ho).dartPoint d = F.dartPoint (hv.dartEquiv.symm d) :=
  rfl

/-- **A frame along a relabelling**: a frame of the relabelled code on the same link, with the
crossings at the same places. -/
theorem exists_relabelledFrame (F : Knot.Frame Y)
    (M : (P.toLinkDiagram o).Relabelling (Y.1.toLinkDiagram Y.2)) :
    ∃ (e : Y.1.Crossing ≃ P.Crossing) (r : Y.1.Crossing → ZMod 4) (hv : Y.1.IsIsoVia P e r)
      (ho : ∀ d, o.out (hv.dartEquiv d) = Y.2.out d), ∀ c : Fin P.numCrossings,
      (relabelledFrame F hv ho).toDrawing.crossingPoint c =
        F.toDrawing.crossingPoint (M.crossing c) := by
  obtain ⟨e, r, hv, hc, ho⟩ := exists_isIsoVia_crossing M
  have ho' : ∀ d, o.out (hv.symm.dartEquiv d) = Y.2.out d := fun d => by
    rw [← ho (hv.symm.dartEquiv d)]
    congr 1
    refine Prod.ext (e.apply_symm_apply _) ?_
    show d.2 + -r (e.symm d.1) + r (e.symm d.1) = d.2
    ring
  refine ⟨_, _, hv.symm, ho', fun c => ?_⟩
  have h₁ := (relabelledFrame F hv.symm ho').crossingPoint_toDrawing (c, 0)
  have h₂ := F.crossingPoint_toDrawing (hv.symm.dartEquiv.symm (c, 0))
  rw [relabelledFrame_dartPoint] at h₁
  refine h₁.trans (h₂.symm.trans (congrArg _ (Eq.trans ?_ (hc c))))
  rfl

end FurtherProofs.DiscPair

end

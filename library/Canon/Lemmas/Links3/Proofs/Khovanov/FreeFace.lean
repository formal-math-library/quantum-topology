import Canon.Bridge.Proofs.BarNatan.RecordColour
import Canon.Lemmas.BarNatan.SubtangleCut

/-!
# Clearing a face of a record

A record of a link diagram places its connected pieces in the regions of one another, but a code
does not. Whatever lies in the region of a face can be moved to the region on the other side of an
arc of that face: the code stays the same, and the face is then a region of its own.

## Main definitions and results

* `Published3.Links.MovieSteps.freeFace`: the record with the face cleared;
* `Published3.Links.MovieSteps.sameCycle_of_region_freeFace_eq`,
  `base_freeFace_ne`, `region_freeFace_notMem_sides`: nothing else is at the face.
-/

open BarNatan ArcDiagram OrientedTangleDiagram
open BarNatan.OrientedTangleDiagram.Subtangle (diagramStep)

namespace Published3.Links.MovieSteps

variable (U : OrientedTangleDiagram []) (x : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)

/-- The regions on the two sides of an arc are different. -/
theorem region_pair_ne : U.region (U.arcs.pair x) ≠ U.region x := fun h =>
  Bool.not_ne_self _ ((U.regionColour_pair x).symm.trans (congrArg U.regionColour h))

/-- The marked points of a face are at one region. -/
theorem region_eq_of_sameCycle {x y : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0}
    (h : (diagramStep U).SameCycle x y) : U.region x = U.region y := by
  classical
  obtain ⟨n, -, -, rfl⟩ := h.exists_pow_eq
  exact (Subtangle.region_pow n x).symm

/-- The region of the face at `x` goes to the region across the arc at `x`. -/
def acrossArc (r : Fin U.regions) : Fin U.regions :=
  if r = U.region x then U.region (U.arcs.pair x) else r

theorem acrossArc_ne (r : Fin U.regions) : acrossArc U x r ≠ U.region x := by
  unfold acrossArc
  split_ifs with h
  exacts [region_pair_ne U x, h]

open Classical in
/-- The region at a marked point once everything but the face at `x` has left the region of that
face. -/
noncomputable def freeRegion (y : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) : Fin U.regions :=
  if (diagramStep U).SameCycle x y then U.region x else acrossArc U x (U.region y)

/-- The record `U` with everything that lies in the region of the face at `x` moved across the arc
at `x`. -/
noncomputable def freeFace : OrientedTangleDiagram [] where
  numCrossings := U.numCrossings
  arcs := U.arcs
  oddOver := U.oddOver
  regions := U.regions
  region := freeRegion U x
  base c := c.elim (acrossArc U x (U.base none)) fun i => freeRegion U x (Sum.inr ⟨i, 0⟩)
  sides l := (U.sides l).map (acrossArc U x)
  isRegions := by
    obtain ⟨hG, hface, -, hconn, hcard⟩ := U.isRegions
    refine ⟨hG, fun y => ?_, ⟨fun q => q.elim0, fun i p hp => ?_⟩, fun f hf hl => ?_, hcard⟩
    · exact if_congr (Equiv.Perm.sameCycle_apply_right (f := diagramStep U)) rfl
        (congrArg (acrossArc U x) (hface y))
    · obtain rfl : p = 0 := Fin.ext hp
      rfl
    · have hx : f (U.region (U.arcs.pair x)) = f (U.region x) := by
        have h := hf x
        have hne : ¬(diagramStep U).SameCycle x (U.arcs.pair x) := fun h =>
          region_pair_ne U x (region_eq_of_sameCycle U h).symm
        rwa [freeRegion, freeRegion, if_neg hne, if_pos (.refl _ _), acrossArc,
          if_neg (region_pair_ne U x)] at h
      have hmove : ∀ r, f (acrossArc U x r) = f r := fun r => by
        unfold acrossArc
        split_ifs with h
        exacts [hx.trans (congrArg f h.symm), rfl]
      have hfree : ∀ y, f (freeRegion U x y) = f (U.region y) := fun y => by
        unfold freeRegion
        split_ifs with h
        exacts [congrArg f (region_eq_of_sameCycle U h), hmove _]
      refine hconn f (fun y => (hfree _).symm.trans ((hf y).trans (hfree y))) fun l => ?_
      have h := hl l
      rwa [Sym2.map_map, show f ∘ acrossArc U x = f from funext hmove] at h
  start := U.start
  start_pair := U.start_pair
  start_opp := U.start_opp
  start_outer := U.start_outer
  left l := acrossArc U x (U.left l)
  left_mem l := Sym2.mem_map.2 ⟨_, U.left_mem l, rfl⟩

/-- The code does not change. -/
theorem linkCode_freeFace : (freeFace U x).linkCode = U.linkCode := rfl

/-- Only the marked points of the face are at its region. -/
theorem sameCycle_of_region_freeFace_eq {y : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0}
    (h : (freeFace U x).region y = (freeFace U x).region x) :
    (diagramStep U).SameCycle x y := by
  by_contra hne
  have hx : freeRegion U x x = U.region x := if_pos (.refl _ _)
  exact acrossArc_ne U x (U.region y) ((if_neg hne).symm.trans (h.trans hx))

theorem base_freeFace_ne : (freeFace U x).base none ≠ (freeFace U x).region x := fun h =>
  acrossArc_ne U x (U.base none) (h.trans (if_pos (.refl _ _)))

theorem region_freeFace_notMem_sides (l : Fin U.arcs.loops) :
    (freeFace U x).region x ∉ (freeFace U x).sides l := fun h => by
  obtain ⟨r, -, hr⟩ := Sym2.mem_map.1 h
  exact acrossArc_ne U x r (hr.trans (if_pos (.refl _ _)))

end Published3.Links.MovieSteps

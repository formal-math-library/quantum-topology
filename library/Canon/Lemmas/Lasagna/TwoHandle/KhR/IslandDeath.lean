/-
The death of a circle alone in a disk, as a movie of one step.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.BirthDeathSign
import Canon.Lemmas.BarNatan.MovieOfRel

/-!
# The death of a circle alone in a disk

In the planar arc diagram without arcs and with one hole, placing a circle into the hole gives a
record of one circle, and placing nothing gives the record without curves.  The death of the
circle in the hole is a step from the first record to the second, whose entry is the disc bounded
by the circle.

## Main definitions and results

* `Lasagna.DeathMovie.circleRecord`, `Lasagna.DeathMovie.emptyRecord`,
  `Lasagna.DeathMovie.deathMovie`.
* `Lasagna.DeathMovie.exists_khovanovCoeff_ne_zero`: the entry of the death has a nonzero matrix entry.
-/

open BarNatan CategoryTheory
open BarNatan.OrientedTangleDiagram (circles)

namespace Lasagna.DeathMovie

/-- The signs of the ends of the only hole: there are none. -/
abbrev holeSigns : Fin (0 + 1) → List Bool := withActiveString [] fun i : Fin 0 => i.elim0

/-- The planar arc diagram without arcs with one hole, whose only region is the rest of the
disk. -/
def disk : OrientedPlanarArcCode (Fin (0 + 1)) holeSigns [] :=
  .mk (.mk { pair := fun x => x, loops := 0
             pair_pair := fun _ => rfl
             pair_ne := by decide } 1 (fun _ => 0) (fun _ => 0) Fin.elim0)
    Fin.elim0 fun l => l.elim0

/-- The diagram `L` in the hole. -/
abbrev inHole (L : OrientedTangleDiagram []) :
    ∀ j : Fin (0 + 1), OrientedTangleDiagram (holeSigns j) :=
  withActive L fun j : Fin 0 => j.elim0

/-- The diagram without curves. -/
abbrev noCircle : OrientedTangleDiagram [] := circles 0 Fin.elim0

/-- The circle that runs counterclockwise. -/
abbrev oneCircle : OrientedTangleDiagram [] := circles 1 fun _ => true

/-- Without curves the regions all get the number `0`. -/
def emptyRegion : disk.PieceRegion (inHole noCircle) → Fin 1 := fun _ => 0

/-- With the circle the regions get the numbers of the regions of the circle, the rest of the
disk that of the outside. -/
def circleRegion : disk.PieceRegion (inHole oneCircle) → Fin 2
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024

/-- No closed curve runs through the seams. -/
theorem card_seamLoop : Fintype.card (disk.SeamLoop (inHole noCircle)) = 0 ∧
    Fintype.card (disk.SeamLoop (inHole oneCircle)) = 0 := by
  decide +kernel

/-- An empty type has the empty numbering. -/
def emptyNumbering {S : Type} [Fintype S] (h : Fintype.card S = 0) : Fin (Fintype.card S) ≃ S where
  toFun q := (Fin.cast h q).elim0
  invFun c := ((Fintype.card_eq_zero_iff.1 h).false c).elim
  left_inv q := (Fin.cast h q).elim0
  right_inv c := ((Fintype.card_eq_zero_iff.1 h).false c).elim

theorem isRegionGluing_empty : disk.IsRegionGluing (inHole noCircle) emptyRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing
  decide +kernel

theorem isRegionGluing_circle : disk.IsRegionGluing (inHole oneCircle) circleRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing
  decide +kernel

/-- The record without curves. -/
abbrev emptyRecord : OrientedTangleDiagram [] :=
  disk.composite (inHole noCircle) emptyRegion (emptyNumbering card_seamLoop.1)
    isRegionGluing_empty

/-- The record of the circle. -/
abbrev circleRecord : OrientedTangleDiagram [] :=
  disk.composite (inHole oneCircle) circleRegion (emptyNumbering card_seamLoop.2)
    isRegionGluing_circle

/-- The step in which the circle dies. -/
def deathStep : MovieStep circleRecord emptyRecord :=
  .act disk (.death true) (fun j : Fin 0 => j.elim0) circleRegion (emptyNumbering card_seamLoop.2)
    isRegionGluing_circle emptyRegion (emptyNumbering card_seamLoop.1) isRegionGluing_empty

/-- The death of the circle as a movie. -/
abbrev deathMovie : BarNatan.Movie circleRecord emptyRecord :=
  BarNatan.Movie.snoc (BarNatan.Movie.nil _) deathStep

theorem counts_records :
    circleRecord.numCrossings = 0 ∧ circleRecord.arcs.loops = 1 ∧
      emptyRecord.numCrossings = 0 ∧ emptyRecord.arcs.loops = 0 := by
  decide +kernel

/-- The empty record has one region, that of the circle two, and the circle has the inside on
the left. -/
theorem regions_records :
    emptyRecord.regions = 1 ∧ circleRecord.regions = 2 ∧
      ∀ l, circleRecord.sides l = s(circleRecord.base none, circleRecord.left l) ∧
        circleRecord.left l ≠ circleRecord.base none := by
  decide +kernel

/-- The states of the two records and of the pieces. -/
abbrev circleState : circleRecord.State := crossinglessState counts_records.1

/-- The state of the record without curves. -/
abbrev emptyState : emptyRecord.State := crossinglessState counts_records.2.2.1

/-- The circle in the hole and the circle of the composite, without the curves of the disk. -/
abbrev circlePieces : Smoothing 0 :=
  disk.toPlanarArcCode.toArcDiagram.smoothing fun i =>
    (inHole oneCircle i).smoothing (pieceState (inHole oneCircle) circleState i)

/-- The smoothing without loops in the hole. -/
abbrev emptyPieces : Smoothing 0 :=
  disk.toPlanarArcCode.toArcDiagram.smoothing fun i =>
    (inHole noCircle i).smoothing (pieceState (inHole noCircle) emptyState i)

/-- The loop of the composite is the loop of the piece. -/
def circleRenaming : (circleRecord.smoothing circleState).Iso circlePieces where
  pair_eq q := q.elim0
  loop :=
    { toFun := fun _ => Sum.inr (Sum.inl ⟨0, Sum.inl (0 : Fin 1)⟩)
      invFun := fun _ => Sum.inl (0 : Fin 1)
      left_inv := fun _ => Fintype.card_le_one_iff.1 (by decide +kernel) _ _
      right_inv := fun _ => Fintype.card_le_one_iff.1 (by decide +kernel) _ _ }

theorem card_loops :
    Fintype.card emptyPieces.Loop = 0 ∧
      Fintype.card (emptyRecord.smoothing emptyState).Loop = 0 := by
  decide +kernel

/-- Two smoothings without loops. -/
def emptyRenaming : emptyPieces.Iso (emptyRecord.smoothing emptyState) where
  pair_eq q := q.elim0
  loop :=
    { toFun := fun c => ((Fintype.card_eq_zero_iff.1 card_loops.1).false c).elim
      invFun := fun c => ((Fintype.card_eq_zero_iff.1 card_loops.2).false c).elim
      left_inv := fun c => ((Fintype.card_eq_zero_iff.1 card_loops.1).false c).elim
      right_inv := fun c => ((Fintype.card_eq_zero_iff.1 card_loops.2).false c).elim }

/-- The disc bounded by the circle in the hole. -/
def holeCobordism : Cobordism circlePieces emptyPieces :=
  disk.toPlanarArcCode.toArcDiagram.map (Fin.cases
    (motive := fun j => Cobordism ((inHole oneCircle j).smoothing
        (pieceState (inHole oneCircle) circleState j))
      ((inHole noCircle j).smoothing (pieceState (inHole noCircle) emptyState j)))
    (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))
    (fun j => j.elim0))

/-- The disc takes a state of the circle to the state without curves. -/
theorem exists_khovanovEntry_ne_zero :
    ∃ (S : Finset (circleRecord.smoothing circleState).Loop)
      (S' : Finset (emptyRecord.smoothing emptyState).Loop),
      ((Cobordism.ofIso circleRenaming).comp
        (holeCobordism.comp (Cobordism.ofIso emptyRenaming))).khovanovEntry S S' ≠ 0 := by
  decide +kernel

/-- The two loops match. -/
theorem sameCurve_circle (l : (circleRecord.smoothing circleState).Loop) (l' : circlePieces.Loop) :
    disk.SameCurve (inHole oneCircle) circleRegion (emptyNumbering card_seamLoop.2)
        isRegionGluing_circle circleState l l' ↔ circleRenaming.loop l = l' := by
  obtain rfl : l = Sum.inl (0 : Fin 1) := Fintype.card_le_one_iff.1 (by decide +kernel) _ _
  obtain rfl : l' = Sum.inr (Sum.inl ⟨0, Sum.inl (0 : Fin 1)⟩) :=
    Fintype.card_le_one_iff.1 (by decide +kernel) _ _
  exact iff_of_true rfl rfl

/-- Two empty sets of loops match. -/
theorem sameCurve_empty (l : (emptyRecord.smoothing emptyState).Loop) (l' : emptyPieces.Loop) :
    disk.SameCurve (inHole noCircle) emptyRegion (emptyNumbering card_seamLoop.1)
        isRegionGluing_empty emptyState l l' ↔ emptyRenaming.symm.loop l = l' :=
  ((Fintype.card_eq_zero_iff.1 card_loops.2).false l).elim

/-- The entry of the death in the hole has a nonzero matrix entry. -/
theorem exists_khovanovCoeff_ne_zero :
    ∃ (S : Finset (circleRecord.smoothing circleState).Loop)
      (S' : Finset (emptyRecord.smoothing emptyState).Loop),
      Cob3l.khovanovCoeff (disk.actEntry (LocalStep.death true).entry (fun j : Fin 0 => j.elim0)
        circleRegion (emptyNumbering card_seamLoop.2) isRegionGluing_circle emptyRegion
        (emptyNumbering card_seamLoop.1) isRegionGluing_empty circleState emptyState) S S' ≠ 0 := by
  obtain ⟨S, S', h⟩ := exists_khovanovEntry_ne_zero
  refine ⟨S, S', ?_⟩
  suffices e : disk.actEntry (LocalStep.death true).entry (fun j : Fin 0 => j.elim0)
        circleRegion (emptyNumbering card_seamLoop.2) isRegionGluing_circle emptyRegion
        (emptyNumbering card_seamLoop.1) isRegionGluing_empty circleState emptyState =
      Cob3l.homMk ((Cobordism.ofIso circleRenaming).comp
        (holeCobordism.comp (Cobordism.ofIso emptyRenaming))) by
    rwa [e, Cob3l.khovanovCoeff_homMk]
  unfold OrientedPlanarArcCode.actEntry
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, one_smul]
  have hM := disk.toPlanarArcCode.toArcDiagram.coblOp_map disk.toPlanarArcCode.isRegions.1
    (Fin.cases
      (motive := fun j => Cobordism ((inHole oneCircle j).smoothing
          (pieceState (inHole oneCircle) circleState j))
        ((inHole noCircle j).smoothing (pieceState (inHole noCircle) emptyState j)))
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))
      (fun j => j.elim0))
  simp only [ArcDiagram.coblOp] at hM
  refine (congrArg (fun g => Cob3l.homMk _ ≫ g ≫ Cob3l.homMk _)
    ((congrArg (disk.toPlanarArcCode.toArcDiagram.coblMap disk.toPlanarArcCode.isRegions.1)
      (funext fun j => ?_)).trans hM)).trans ?_
  · exact Fin.cases rfl (fun j => j.elim0) j
  · exact ((congrArg (Cob3l.homMk _ ≫ ·) (Cob3l.homMk_comp _ _)).trans
      (Cob3l.homMk_comp _ _)).trans (congrArg Cob3l.homMk (congrArg₂ Cobordism.comp
        (Cobordism.ofRel_eq_ofIso circleRenaming sameCurve_circle)
        (congrArg (holeCobordism.comp ·)
          (Cobordism.ofRel_flip_eq_ofIso_symm emptyRenaming.symm sameCurve_empty))))

end Lasagna.DeathMovie

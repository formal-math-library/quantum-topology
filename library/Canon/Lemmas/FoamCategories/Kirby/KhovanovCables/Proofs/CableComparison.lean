/-
The towers of cables compared with their drawn cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableSetting
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableSigns
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableTowers
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerComparison

/-!
# The towers of cables and their drawn cables

For a framed link over its diagram the complexes of the towers of one cable, with any shifts of the
colours, are compared with the labelled states of the mirror image of the drawn cable.

## Main definitions

* `FoamCat.CableSetting.tower`: the complexes of the towers.
* `FoamCat.CableComparison`: comparisons of all towers of a cable.

## Main results

* `FoamCat.CableSetting.nonempty_comparison`: they exist.
-/

open BarNatan CategoryTheory Diagram.Layered
open Canon (LinkDiagram)
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo
open scoped Manifold

noncomputable section

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []}

namespace CableSetting

variable (S : CableSetting T) (t : Fin r → ℤ) (m : Fin r → ℕ)

/-- The stages of the cable, in the degrees of framed links. -/
abbrev stages : List TowerStage := S.marking.colourTower t m (some fun w => (0, w))

/-- The tower of a cable without ends has none. -/
theorem towerAfter_stages : towerAfter 0 (S.stages t m) = 0 :=
  ((wordAfter_stagesWord 0 _).symm.trans
    (congrArg (wordAfter 0) (S.marking.stagesWord_colourTower t m _))).trans (fits_cableWord T m).2

/-- The complex of the tower. -/
abbrev tower (k : Type) [CommRing k] : TangleKom k 0 :=
  castTop (S.towerAfter_stages t m) (towerComplex k 0 (S.stages t m))

variable {m} {x : Parallel m → ℝ}

/-- The diagram of the mirror image of a drawn cable. -/
abbrev code (hx : ArePlaces x) : LinkDiagram := (mirrorDrawn (S.cable hx)).diagram

end CableSetting

/-- **The towers of one cable compared with a drawn cable**: a reading of the word of the cable as
the diagram of the mirror image, by the plane points of the parallels, and comparisons of the
complexes of the towers under which the map of a dot from one of them to another is a dot of the
diagram. -/
structure CableComparison (k : Type) [Field k] (S : CableSetting T) {m : Fin r → ℕ}
    {x : Parallel m → ℝ} (hx : ArePlaces x) where
  /-- The reading of the word. -/
  reading : WordReading (cableWord T.layers (segmentBase T.layers m)) (S.code hx)
  /-- The labelled states of the chains of the towers. -/
  states : ∀ (t : Fin r → ℤ) (i : ℤ), EmptyChains (S.tower t m k) i →ₗ[k] Chains k (S.code hx)
  liesOn_iff : ∀ (j s : ℕ) (i : Fin r) (up : Bool) (a : Fin (m i)), j ≤ T.layers.length →
    (levelWord [] T.layers j)[s]? = some (some i, up) → ∀ q,
      (reading.LiesOn (cableLevel T.layers (segmentBase T.layers m) j,
          (((levelWord [] T.layers j).take s).map fun x => cableBase m x.1).sum +
            laneIndex (m i) up a) q ↔
        IsOver (mirrorDrawn (S.cable hx)) q
          (planePoint (S.tube i (S.strands.place (j, s), (x ⟨i, a⟩ : ℂ)))))
  piece_eq : ∀ (j : ℕ) (i i' : Fin r) (up up' : Bool) (a : Fin (m i)) (b : Fin (m i')) (θ θ' : ℝ)
    (c : Fin (S.code hx).numCrossings), IsTubeCrossing S.strands S.tube (mirrorDrawn (S.cable hx)) j
      i i' up up' (x ⟨i, a⟩) (x ⟨i', b⟩) θ θ' c →
        reading.piece c = cableLevel T.layers (segmentBase T.layers m) j +
            (m i - 1 - laneIndex (m i) up a) * m i' + laneIndex (m i') up' b ∧
          SlotsOver (mirrorDrawn (S.cable hx)) c (reading.slot c)
            (fun t => planePoint (S.tube i (θ + upSign up * t, (x ⟨i, a⟩ : ℂ))))
            fun t => planePoint (S.tube i' (θ' + upSign up' * t, (x ⟨i', b⟩ : ℂ)))
  isStateComparison : ∀ t, IsStateComparison (S.tower t m k) (S.code hx)
    ((S.code hx).numPositive - (S.code hx).numNegative + ∑ i, t i) (states t)
  isUnder : ∀ (t) (p : StagePlace (S.stages t m)), reading.IsUnder (states t)
    ((towerSpot k 0 (S.stages t m) p.1.1 p.1.2).castTop (S.towerAfter_stages t m))
    (p.1.2.up (stageOffset (S.stages t m) p.1.1))
  dot : ∀ {t t' y pos f}, IsDotMap y pos (S.stages t m) (S.stages t' m) (S.towerAfter_stages t m)
      (S.towerAfter_stages t' m) f → ∃ F : (S.tower t m k).1 ⟶ (S.tower t' m k).1,
    f = (tangleClass k 0).map F ∧ ∀ q, reading.LiesOn (stageOffset (S.stages t m) pos, y) q →
      ∀ i v, states t' i (emptyMap (F.f i) v) = pointDot k (S.code hx) q (states t i v)

/-- **The towers of every cable are compared with the drawn cable.** -/
theorem CableSetting.nonempty_comparison (k : Type) [Field k] [CharZero k] (S : CableSetting T)
    {m : Fin r → ℕ} {x : Parallel m → ℝ} (hx : ArePlaces x) :
    Nonempty (CableComparison k S hx) := by
  obtain ⟨R, h1, h2⟩ := S.strands.exists_wordReading_placedCable S.isProjectionOf S.isFamilyGrid
    S.isRibbon S.width_le hx (X := S.cable hx) rfl
  have hneg : (S.code hx).numNegative =
      crossingCount (-1) (cabledLayers T.layers (segmentBase T.layers m)).flatten :=
    S.strands.numNegative_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le
      hx (X := S.cable hx) (Fintype.equivFin (Parallel m)).symm fun _ _ => rfl
  have hfits := fits_cableWord T m
  have hsh : ∀ t, stagesHShift (S.stages t m) = -(S.code hx).numNegative ∧
      stagesQShift (S.stages t m) = -(S.code hx).numNegative - ∑ i, t i := fun t => by
    have h := S.marking.shifts_addShifts (fun i => -t i)
      (D := cabledLayers T.layers (segmentBase T.layers m)) (by simp) fun _ => []
    rw [← hneg, Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
    exact h
  have hne : ∀ t, S.stages t m ≠ [] := fun t h => by
    have e := congrArg (fun S => (S.map TowerStage.word).length) h
    simp [TangleMarking.map_word_colourTower] at e
  let W (t : Fin r → ℤ) : WordTower (cableWord T.layers (segmentBase T.layers m))
      (-(S.code hx).numNegative) :=
    ⟨S.stages t m, hne t, S.marking.stagesWord_colourTower t m _, (hsh t).1⟩
  obtain ⟨φ, hφ, hdot⟩ := R.exists_towerComparisons (k := k)
    (isPlanar_diagram (mirrorDrawn (S.cable hx))) hfits.1 hfits.2
  exact ⟨{
    reading := R
    states := fun t => φ (W t) (S.towerAfter_stages t m)
    liesOn_iff := h1
    piece_eq := h2
    isStateComparison := fun t => by
      have e : ((S.code hx).numPositive - (S.code hx).numNegative + ∑ i, t i : ℤ) =
          (S.code hx).numPositive - 2 * (S.code hx).numNegative - stagesQShift (S.stages t m) := by
        rw [(hsh t).2]
        ring
      rw [e]
      exact (hφ (W t) _).1
    isUnder := fun t => (hφ (W t) _).2
    dot := fun {t t' _ _ _} hf => hdot (S := W t) (S' := W t') hf }⟩

end FoamCat

end

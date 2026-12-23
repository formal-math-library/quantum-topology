/-
The tower of a cable with a turn compared with a drawn link.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableSetting
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnReadings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.OldPlaces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerComparison

/-!
# Cables with a turn and their towers

In the movie of an annulus two new parallels of a component turn back at the marked point.  The
complex of the tower of this cable is compared with the labelled states of a drawn link with such a
turn.

## Main definitions

* `FoamCat.CableSetting.turnedTower`: the complex.
* `FoamCat.TurnedComparison`: its comparisons with drawn links.

## Main results

* `FoamCat.CableSetting.nonempty_turnedComparison`: they exist.
-/

open BarNatan CategoryTheory Diagram.Layered
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo
open scoped Manifold

noncomputable section

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []}

/-- Two parallels more of one component. -/
theorem addPair_eq_update (m : Fin r → ℕ) (i : Fin r) :
    addPair m i = Function.update m i (m i + 2) := by
  ext l
  rcases eq_or_ne l i with rfl | h <;> simp [addPair, *]

namespace CableSetting

variable (S : CableSetting T) (t : Fin r → ℤ) {m : Fin r → ℕ} {i : Fin r} {a : ℕ} (ha : a ≤ m i)
  (δ : ℤ)

variable (m i a) in
/-- The stages of the cable whose new parallels `a` and `a + 1` of the component `i` turn back, in
the degrees of framed links. -/
abbrev turnedStages : List TowerStage :=
  S.marking.movieTower t m i a δ (S.marking.path i).length (some fun w => (0, w))

include ha in
/-- The tower has no ends. -/
theorem towerAfter_turnedStages : towerAfter 0 (S.turnedStages t m i a δ) = 0 :=
  S.marking.towerAfter_movieTower_normalised t _ ha δ _

/-- The complex of this tower. -/
abbrev turnedTower (k : Type) [CommRing k] : TangleKom k 0 :=
  castTop (S.towerAfter_turnedStages t ha δ) (towerComplex k 0 (S.turnedStages t m i a δ))

/-- The word of a cable whose parallels `a` and `a + 1` turn back at the marked point of the
component `i`, which goes up there or down. -/
abbrev turnedWord (m : Fin r → ℕ) (i : Fin r) (a : ℕ) (up : Bool) : List PlanarPiece :=
  let μ := segmentBase T.layers m
  let l₀ := cableLevel T.layers μ (S.marking.point i).1
  let offset (j s : ℕ) := (((levelWord [] T.layers j).take s).map fun x => cableBase m x.1).sum
  let p₀ := offset (S.marking.point i).1 (S.marking.point i).2 + if up then a else m i - 2 - a
  (cableWord T.layers μ).take l₀ ++ [.cap p₀, .cup p₀] ++ (cableWord T.layers μ).drop l₀

end CableSetting

/-- **The tower of a cable with a turn compared with a drawn link**: a reading of its word, by the
plane points of the parallels at the places `x`, and a comparison of its complex with the labelled
states. -/
structure TurnedComparison (k : Type) [Field k] (S : CableSetting T) (t : Fin r → ℤ) {m : Fin r → ℕ}
    {i : Fin r} {a : ℕ} (ha : a ≤ m i) (δ : ℤ) (x : Parallel (addPair m i) → ℝ)
    (Z : Canon.DrawnDiagram) where
  /-- The direction of the component at its marked point. -/
  up : Bool
  getElem?_eq : (levelWord [] T.layers (S.marking.point i).1)[(S.marking.point i).2]? =
    some (some i, up)
  /-- The reading of the word. -/
  reading : WordReading (S.turnedWord (addPair m i) i a up) Z.diagram
  /-- The labelled states of the chains of the tower. -/
  states : ∀ l : ℤ, EmptyChains (S.turnedTower t ha δ k) l →ₗ[k] Chains k Z.diagram
  liesOn_iff : ∀ (j s : ℕ) (l : Fin r) (b : Bool) (c : Fin (addPair m i l)),
    (levelWord [] T.layers j)[s]? = some (some l, b) → ∀ q,
      (j ≤ (S.marking.point i).1 →
        (reading.LiesOn (cableLevel T.layers (segmentBase T.layers (addPair m i)) j,
            (((levelWord [] T.layers j).take s).map fun x => cableBase (addPair m i) x.1).sum +
              laneIndex (addPair m i l) b c) q ↔
          IsOver Z q (planePoint
            (S.tube l (turnPlace S.strands (S.marking.point i) up (j, s), (x ⟨l, c⟩ : ℂ)))))) ∧
      ((S.marking.point i).1 ≤ j → j ≤ T.layers.length →
        (reading.LiesOn (cableLevel T.layers (segmentBase T.layers (addPair m i)) j + 2,
            (((levelWord [] T.layers j).take s).map fun x => cableBase (addPair m i) x.1).sum +
              laneIndex (addPair m i l) b c) q ↔
          IsOver Z q (planePoint
            (S.tube l (turnPlace S.strands (S.marking.point i) (!up) (j, s), (x ⟨l, c⟩ : ℂ))))))
  piece_eq : ∀ (j : ℕ) (l l' : Fin r) (b b' : Bool) (c : Fin (addPair m i l))
    (c' : Fin (addPair m i l')) (θ θ' : ℝ) (z : Fin Z.diagram.numCrossings),
      IsTubeCrossing S.strands S.tube Z j l l' b b' (x ⟨l, c⟩) (x ⟨l', c'⟩) θ θ' z →
        reading.piece z = cableLevel T.layers (segmentBase T.layers (addPair m i)) j +
            (if j < (S.marking.point i).1 then 0 else 2) +
            (addPair m i l - 1 - laneIndex (addPair m i l) b c) * addPair m i l' +
            laneIndex (addPair m i l') b' c' ∧
          SlotsOver Z z (reading.slot z)
            (fun t => planePoint (S.tube l (θ + upSign b * t, (x ⟨l, c⟩ : ℂ))))
            fun t => planePoint (S.tube l' (θ' + upSign b' * t, (x ⟨l', c'⟩ : ℂ)))
  isStateComparison : IsStateComparison (S.turnedTower t ha δ k) Z.diagram
    (Z.diagram.numPositive - Z.diagram.numNegative + ∑ l, t l - δ) states
  isUnder : ∀ p : StagePlace (S.turnedStages t m i a δ), reading.IsUnder states
    ((towerSpot k 0 (S.turnedStages t m i a δ) p.1.1 p.1.2).castTop
      (S.towerAfter_turnedStages t ha δ))
    (p.1.2.up (stageOffset (S.turnedStages t m i a δ) p.1.1))

/-- **The tower of a cable with a turn is compared with every drawn link with such a turn** that has
as many negative crossings. -/
theorem CableSetting.nonempty_turnedComparison (k : Type) [Field k] [CharZero k]
    (S : CableSetting T) (t : Fin r → ℤ) {m : Fin r → ℕ} {i : Fin r} {a : ℕ} (ha : a ≤ m i) (δ : ℤ)
    {x : Parallel (addPair m i) → ℝ} {Z : Canon.DrawnDiagram}
    (hZ : IsTurnedPicture Z S.diagram (fun i t => S.link i t 2) S.level S.window (addPair m i)
      (fun i a => -(S.width * Real.arctan (placeAt x i a))) i a
      (S.strands.place (S.marking.point i)))
    (hneg : Z.diagram.numNegative =
      crossingCount (-1) (cabledLayers T.layers (segmentBase T.layers (addPair m i))).flatten) :
    Nonempty (TurnedComparison k S t ha δ x Z) := by
  obtain ⟨hj, up, hup⟩ := S.marking.exists_point_strand i
  obtain ⟨R, h1, h2⟩ := hZ.exists_wordReading_tube S.isProjectionOf S.isRibbon (S.marked i) hup
  have hm := addPair_eq_update m i
  have hW := S.marking.stagesWord_movieTower t δ (some fun w => (0, w)) hm ha hup
  have hsh := S.marking.shifts_movieTower t (a := a) δ hm
  have hh : stagesHShift (S.turnedStages t m i a δ) = -Z.diagram.numNegative := by
    rw [hneg]
    exact hsh.1
  have hne : S.turnedStages t m i a δ ≠ [] := fun h => by
    have e := hW.symm.trans (congrArg stagesWord h)
    simp [stagesWord] at e
  have e : (Z.diagram.numPositive - Z.diagram.numNegative + ∑ l, t l - δ : ℤ) =
      Z.diagram.numPositive - 2 * Z.diagram.numNegative -
        stagesQShift (S.turnedStages t m i a δ) := by
    rw [hsh.2, ← hneg]
    ring
  have hfits := (S.marking.isCableTower_movieTower t (some fun w => (0, w)) δ ha hm).fits
  have hend := (wordAfter_stagesWord 0 _).trans (S.towerAfter_turnedStages t ha δ)
  rw [hW] at hfits hend
  obtain ⟨φ, hφ, -⟩ := R.exists_towerComparisons (k := k) (isPlanar_diagram Z) hfits hend
  have hu := hφ ⟨S.turnedStages t m i a δ, hne, hW, hh⟩ (S.towerAfter_turnedStages t ha δ)
  rw [← e] at hu
  exact ⟨{
    up := up
    getElem?_eq := hup
    reading := R
    states := _
    liesOn_iff := fun j s l b c hs q => by
      simpa only [placeAt_of_lt c.2] using h1 j s l b c hs c.2 q
    piece_eq := fun j l l' b b' c c' θ θ' z hz => by
      have h := h2 j l l' b b' c c' θ θ' z c.2 c'.2
      simp only [placeAt_of_lt c.2, placeAt_of_lt c'.2] at h
      exact h hz
    isStateComparison := hu.1
    isUnder := hu.2 }⟩

end FoamCat

end

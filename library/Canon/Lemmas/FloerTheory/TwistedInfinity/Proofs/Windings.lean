/-
Windings of chosen directions, and one line on each of their torsion parts.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix

/-!
# Windings with one line on each torsion part

A winding frame has `k` directions.  Some of them, `e`, are wound many times; for the others the
circles of the frame are replaced by their dual circles.  The points where the wound circles turn
give one variable for each wound direction.

## Main definitions

* `FloerTheory.TwistedInfinity.windPoints F e`: the turn points of the directions `e`.
* `FloerTheory.TwistedInfinity.windDiagram hd A hw`: the winding of the directions in `A`.
* `FloerTheory.TwistedInfinity.HoldsForWindings F P`: `P` holds for all large numbers of turns and all
  flat translates.
* `FloerTheory.TwistedInfinity.HasIntegralLines F hd e`: the homology of each torsion part is `ℤ`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}

/-- The turn points of the directions `e`, left ones first. -/
def windPoints (F : WindFrame X d k) {s : ℕ} (e : Fin s ↪ Fin k) : Fin (s + s) → X :=
  Fin.append (F.turnLeft ∘ e) (F.turnRight ∘ e)

/-- The directions `e` without the `i`-th one. -/
def withoutDirection {s : ℕ} (e : Fin (s + 1) ↪ Fin k) (i : Fin (s + 1)) : Fin s ↪ Fin k :=
  i.succAboveEmb.trans e

omit [RiemannSurface X] in
/-- The turn points are off the circles. -/
theorem windPoints_notMem {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ} (hw : F.IsWinding n h)
    (hn : n ≠ 0) (A : Finset (Fin k)) {s : ℕ} (e : Fin s ↪ Fin k) (q : Fin (s + s)) :
    windPoints F e q ∉ circleSet F.lower ∪ circleSet (F.family A n h) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · rw [windPoints, Fin.append_left]
    exact (hw.turn_notMem hn A (e i)).1
  · rw [windPoints, Fin.append_right]
    exact (hw.turn_notMem hn A (e i)).2

/-- A property of windings holds for all large numbers of turns and all flat translates. -/
def HoldsForWindings (F : WindFrame X d k)
    (P : ∀ (N : ℕ) (h : Fin d → ℝ → ℝ), F.IsWinding (-(N : ℤ)) h → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧ ∀ h : Fin d → ℝ → ℝ, IsFlatTranslate δ h →
    ∀ hw, P N h hw

namespace HoldsForWindings

variable {F : WindFrame X d k}
  {P Q : ∀ (N : ℕ) (h : Fin d → ℝ → ℝ), F.IsWinding (-(N : ℤ)) h → Prop}

omit [RiemannSurface X] in
theorem mono (hP : HoldsForWindings F P) (h : ∀ N g hw, 0 < N → P N g hw → Q N g hw) :
    HoldsForWindings F Q := by
  obtain ⟨N₀, hP⟩ := hP
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  obtain ⟨δ, hδ, hP⟩ := hP N (by omega)
  exact ⟨δ, hδ, fun g hg hw => h N g hw (by omega) (hP g hg hw)⟩

omit [RiemannSurface X] in
theorem all {s : ℕ}
    {P : Fin s → ∀ (N : ℕ) (h : Fin d → ℝ → ℝ), F.IsWinding (-(N : ℤ)) h → Prop}
    (hP : ∀ i, HoldsForWindings F (P i)) : HoldsForWindings F fun N h hw => ∀ i, P i N h hw := by
  choose N₀ hP using hP
  refine ⟨Finset.univ.sup N₀, fun N hN => ?_⟩
  choose δ hδ hP using fun i => hP i N ((Finset.le_sup (Finset.mem_univ i)).trans hN)
  obtain ⟨ε, hε, h⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin s) with hs | hs
    · exact ⟨1, one_pos, fun i => (hs.false i).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min δ
      exact ⟨δ i, hδ i, hi⟩
  exact ⟨ε, hε, fun g hg hw i => hP i g (hg.mono (h i)) hw⟩

omit [RiemannSurface X] in
theorem and (hP : HoldsForWindings F P) (hQ : HoldsForWindings F Q) :
    HoldsForWindings F fun N h hw => P N h hw ∧ Q N h hw := by
  obtain ⟨N₀, hP⟩ := hP
  obtain ⟨N₁, hQ⟩ := hQ
  refine ⟨N₀ + N₁, fun N hN => ?_⟩
  obtain ⟨δ, hδ, hP⟩ := hP N (by omega)
  obtain ⟨δ', hδ', hQ⟩ := hQ N (by omega)
  exact ⟨min δ δ', lt_min hδ hδ', fun g hg hw =>
    ⟨hP g (hg.mono (min_le_left _ _)) hw, hQ g (hg.mono (min_le_right _ _)) hw⟩⟩

end HoldsForWindings

variable [Nonempty X]

/-- The winding of the directions in `A`, as a pointed diagram. -/
abbrev windDiagram {F : WindFrame X d k} (hd : 0 < d) (A : Finset (Fin k)) {n : ℤ}
    {h : Fin d → ℝ → ℝ} (hw : F.IsWinding n h) : PointedDiagram :=
  hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)

/-- **One line on each torsion part** of the winding of the directions `e`, for every system of
orientations and generic paths of all data. -/
def HasIntegralLines (F : WindFrame X d k) (hd : 0 < d) {s : ℕ} (e : Fin s ↪ Fin k) : Prop :=
  HoldsForWindings F fun _ _ hw => ∀ Δ : AnalyticData (windDiagram hd (Finset.univ.map e) hw),
    Δ.HoldsForGenericPath (HasLinesAt (windDiagram hd (Finset.univ.map e) hw) (windPoints F e)
      (laurentTurns s))

end FloerTheory.TwistedInfinity

end

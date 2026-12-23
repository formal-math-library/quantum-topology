/-
Flat translates give the diagrams of the windings.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyComplement
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.SmallTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.TwistedLines
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.WoundArc

/-!
# Flat translates of the windings

For each number of turns all translates flat enough are small, their circles do not disconnect
the surface and miss the base point, the turn points and the tips, and each wound circle is an
arc in the outer half of its dual band.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.eventually_isWinding`,
  `exists_isWinding`: all this holds for all small `δ`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}

/-- A translate flatter than `δ` is flatter than any larger bound. -/
theorem IsFlatTranslate.mono {δ δ' : ℝ} {h : Fin d → ℝ → ℝ} (hf : IsFlatTranslate δ h)
    (hle : δ ≤ δ') : IsFlatTranslate δ' h :=
  fun j => ⟨(hf j).1, (hf j).2.1, fun r =>
    ⟨((hf j).2.2 r).1.trans hle, ((hf j).2.2 r).2.trans hle⟩⟩

namespace WindFrame

variable (F : WindFrame X d k)

/-- What the windings of `n` turns moved by `h` have: a small translate, and for each set of
indices circles that do not disconnect the surface, arcs in the dual bands, and the base point,
the tips and the turn points off them. -/
structure IsWinding (n : ℤ) (h : Fin d → ℝ → ℝ) : Prop where
  /-- The translate is small. -/
  isSmallTranslate : F.IsSmallTranslate n h
  /-- The circles do not disconnect the surface. -/
  isPreconnected : ∀ A, IsPreconnected (circleSet (F.family A n h))ᶜ
  /-- The base point is off the circles. -/
  z_notMem : ∀ A, F.z ∉ circleSet F.lower ∪ circleSet (F.family A n h)
  /-- A wound circle is an arc in the outer half of its dual band. -/
  exists_isWoundArc : ∀ A, ∀ i ∈ A,
    ∃ ρ : ℝ → ℝ, F.IsWoundArc (F.family A n h) n i (F.windAngle n h i) ρ
  /-- The tips are off the circles, at level zero if wound. -/
  tipPoint_notMem : ∀ A i l, |l| ≤ |n| → (i ∈ A ∨ l ≠ 0) →
    F.tipPoint n l i ∉ circleSet F.lower ∪ circleSet (F.family A n h)
  /-- The turn points are off the circles. -/
  turn_notMem : n ≠ 0 → ∀ A i, F.turnLeft i ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧
    F.turnRight i ∉ circleSet F.lower ∪ circleSet (F.family A n h)

omit [RiemannSurface X] in
/-- The turn points of the first directions are off the circles. -/
theorem IsWinding.twistPoints_notMem {n : ℤ} {h : Fin d → ℝ → ℝ} (hw : F.IsWinding n h)
    (hn : n ≠ 0) (A : Finset (Fin k)) {s : ℕ} (hs : s ≤ k) (q : Fin (s + s)) :
    F.twistPoints hs q ∉ circleSet F.lower ∪ circleSet (F.family A n h) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · rw [twistPoints, Fin.append_left]
    exact (hw.turn_notMem hn A (Fin.castLE hs i)).1
  · rw [twistPoints, Fin.append_right]
    exact (hw.turn_notMem hn A (Fin.castLE hs i)).2

/-- **All translates flat enough are windings.** -/
theorem eventually_isWinding (n : ℤ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h, IsFlatTranslate δ h → F.IsWinding n h := by
  filter_upwards [F.eventually_isSmallTranslate n, F.eventually_exists_isWoundArc]
    with δ hsmall harc h hf
  have hh : F.IsSmallTranslate n h := hsmall h (fun j => (hf j).1) (fun j => (hf j).2.1)
    (fun j r => ((hf j).2.2 r).1) fun j r => ((hf j).2.2 r).2
  refine ⟨hh, fun A => F.isPreconnected_family A n (fun j => (hh.contDiff j).continuous)
    hh.periodic hh.abs_lt, hh.z_notMem,
    harc n h hh (fun j r => ((hf j).2.2 r).1) (fun j r => ((hf j).2.2 r).2),
    fun A i l hl h0 => hh.tipPoint_notMem hl h0, fun hn A i =>
      ⟨hh.turn_notMem hn (abs_of_pos F.gap_pos),
        hh.turn_notMem hn (by rw [abs_neg, abs_of_pos F.gap_pos])⟩⟩

/-- There is a bound below which all translates are windings. -/
theorem exists_isWinding (n : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, IsFlatTranslate δ h → F.IsWinding n h := by
  obtain ⟨δ, hδ, hpos⟩ := ((F.eventually_isWinding n).and self_mem_nhdsWithin).exists
  exact ⟨δ, hpos, hδ⟩

end WindFrame

end FloerTheory.TorsionNonvanishing

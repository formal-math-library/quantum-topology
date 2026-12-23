/-
Values of the count of triangles of each multiplicity on the quarter disc.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.InsideMultiplicity
import Canon.Lemmas.FloerAnalysis.Naturality.LevelCountAll
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle

/-!
# Levels of the triangle on the quarter disc

A point inside the quarter disc is passed once, positively, by the one holomorphic triangle.  So
the count at that point is one at the multiplicity one and zero at all other multiplicities, in
contrast with points outside, and with corners off the tori there is nothing to count.

## Main results

* `FloerTheory.TriangleStepTests.triangleLevelCount_quarter_inside`: the level one.
* `FloerTheory.TriangleStepTests.triangleLevelCount_eq_zero_of_notMem`: corners lie on the tori.
-/

open Complex Metric Set Function
open HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open FloerAnalysis FloerAnalysis.QuarterDisc FloerAnalysis.TriangleModel
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TriangleStepTests

/-- With a corner off the torus of an edge that meets it no triangle is counted. -/
theorem triangleLevelCount_eq_zero_of_notMem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {p : S}
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y v : SymmetricProductSpace S d}
    (h : x ∉ torus a ∩ torus b ∨ y ∉ torus b ∩ torus c ∨ v ∉ torus a ∩ torus c) (n : ℤ) :
    triangleLevelCount a b c p J x y v n = 0 := by
  have hI : ∀ w : ℂ, ‖w‖ = 1 → w ∈ closedBall (0 : ℂ) 1 := fun w hw =>
    mem_closedBall_zero_iff.2 hw.le
  have hnone : ∀ u, ¬ IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u := by
    rintro u ⟨hx, hy, hv, ha, hb, hc⟩
    rcases h with h | h | h <;> refine h ⟨?_, ?_⟩
    · rw [← hx ⟨-I, hI _ (by simp)⟩ rfl]; exact ha _ (by simp) (by simp)
    · rw [← hx ⟨-I, hI _ (by simp)⟩ rfl]; exact hb _ (by simp) (by simp) (by simp)
    · rw [← hy ⟨-1, hI _ (by simp)⟩ rfl]; exact hb _ (by simp) (by simp) (by simp)
    · rw [← hy ⟨-1, hI _ (by simp)⟩ rfl]; exact hc _ (by simp) (by simp) (by simp)
    · rw [← hv ⟨I, hI _ (by simp)⟩ rfl]; exact ha _ (by simp) (by simp)
    · rw [← hv ⟨I, hI _ (by simp)⟩ rfl]; exact hc _ (by simp) (by simp) (by simp)
  rw [triangleLevelCount_univ, show {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) | ∃ ψ :
      TriangleClass (torus a) (torus b) (torus c) x y v,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity p ψ m ↔ m = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ} = ∅ from ?_, ncard_empty, Nat.cast_zero]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro u ⟨ψ, -, -, hu, -⟩
  exact hnone u hu

/-- **The level one**: at a point inside the quarter the count is one at the multiplicity one and
zero at every other one, minus one among them. -/
theorem triangleLevelCount_quarter_inside {w : ℂ} (hw : w ∈ openQuarter) (n : ℤ) :
    triangleLevelCount (single realArc) (single imagArc) (single roundArc) w complexFamily
      (pt 0) (pt I) (pt 1) n = if n = 1 then 1 else 0 := by
  obtain ⟨u, h, hu, hmem, -⟩ := exists_quarterTriangle
  have huniq : ∀ {φ} {u'}, u' ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily φ → u' = u :=
    fun h' => ContinuousMap.ext fun z => (eq_quarterTriangle h' z).trans (hu z).symm
  rw [triangleLevelCount_univ]
  split_ifs with hn
  · subst hn
    convert Nat.cast_one (R := ZMod 2)
    convert Set.ncard_singleton u using 2
    exact Set.eq_singleton_iff_unique_mem.2
      ⟨⟨_, isTriangleIndex_iff _, isTriangleMultiplicity_inside hw hmem, hmem⟩,
        fun u' ⟨_, _, _, hu'⟩ => huniq hu'⟩
  · convert Nat.cast_zero (R := ZMod 2)
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
    rintro u' ⟨φ, -, hφ, hu'⟩
    exact hn ((isTriangleMultiplicity_inside hw hu' n).1 ((hφ n).2 rfl))

end FloerTheory.TriangleStepTests

end

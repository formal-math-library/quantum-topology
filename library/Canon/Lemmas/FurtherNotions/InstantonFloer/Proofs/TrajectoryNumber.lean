/-
The number of trajectories of index one between two generators of the instanton complex.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectorySigns

/-!
# The number of trajectories is a finite sum of signs

The sums in the instanton complex of a closed three-manifold are finite and have no defaults in
them.  The frame of the tangent bundle, which the signs of trajectories were computed with, exists
by Stiefel's theorem.

## Main results

* `InstantonFloer.Admissible.OrientationData.count_eq_sum_signs`: the number of trajectories.
* `InstantonFloer.Admissible.OrientationData.differential_single_eq_sum_signs`: the differential.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

/-- **The number `n(x, y)` is a finite sum of signs.**  There are finitely many trajectories of
index one from `x` to `y` up to translation of time, each of them has exactly one sign, `1` or
`-1`, translates have the same sign, and `n(x, y)` is the sum of these signs. -/
theorem count_eq_sum_signs (d : OrientationData a) (x y : a.CriticalClass) :
    ∃ (h : (translationOrbit '' d.trajectories x y 1).Finite)
      (σ : Set (ℝ → FrameOneForm a.atlas) → ℤˣ),
      (∀ B ∈ d.trajectories x y 1, ∀ τ : ℤ,
        d.IsTrajectorySign x y B τ ↔ τ = σ (translationOrbit B)) ∧
        d.count x y = ∑ O ∈ h.toFinset, (σ O : ℤ) := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨e⟩ := Closed.nonempty_orientedFrame_of_compactSpace o
  obtain ⟨σ, hσ, h⟩ := d.exists_count_eq_sum x y e
  refine ⟨d.finite_orbits x y e, σ, fun B hB τ => ?_, h⟩
  have h1 := hσ _ (mem_image_of_mem _ hB) B ⟨0, funext fun t => congrArg B (add_zero t)⟩
  exact ⟨fun hτ => FurtherProofs.InstantonKnot.Official.eq_of_isFrameSign hτ.2 h1.2,
    fun hτ => hτ ▸ h1⟩

/-- **Floer's differential.**  The coefficient of `y` in `∂ x` is the sum of the signs of the
trajectories of index one from `x` to `y` up to translation of time, of which there are finitely
many. -/
theorem differential_single_eq_sum_signs (d : OrientationData a) (R : Type) [CommRing R]
    (x y : a.CriticalClass) :
    ∃ (h : (translationOrbit '' d.trajectories x y 1).Finite)
      (σ : Set (ℝ → FrameOneForm a.atlas) → ℤˣ),
      (∀ B ∈ d.trajectories x y 1, ∀ τ : ℤ,
        d.IsTrajectorySign x y B τ ↔ τ = σ (translationOrbit B)) ∧
        d.differential R (Finsupp.single x 1) y = ∑ O ∈ h.toFinset, ((σ O : ℤ) : R) := by
  obtain ⟨h, σ, hσ, hc⟩ := d.count_eq_sum_signs x y
  refine ⟨h, σ, hσ, ?_⟩
  have := a.finite_criticalClass
  have := Fintype.ofFinite a.CriticalClass
  classical
  rw [differential, operatorOfMatrix, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, hc]

end InstantonFloer.Admissible.OrientationData

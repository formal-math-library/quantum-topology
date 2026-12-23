/-
The trajectories of index one in the instanton complex of an admissible bundle.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite
import Canon.Lemmas.FurtherNotions.InstantonFloer.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign

/-!
# The signs of the trajectories of index one

The instanton complex of a closed three-manifold has finitely many generators.  Between two of them
there are finitely many trajectories of index one up to translation, and each of these has exactly
one sign.  So the entries of the differential are finite sums of signs.  The manifold is given with
an oriented frame of its tangent bundle, which exists by Stiefel's theorem.

## Main results

* `InstantonFloer.Admissible.FloerData.finite_criticalClass`: **finitely many generators**.
* `InstantonFloer.Admissible.OrientationData.finite_orbits`: **finitely many trajectories**.
* `InstantonFloer.Admissible.OrientationData.existsUnique_sign`: **each has one sign**.
* `InstantonFloer.Admissible.OrientationData.exists_count_eq_sum`: the entries of the differential.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible OrientationData
open GaugeAnalysis.Marking (carriedForm)
open FurtherProofs.InstantonKnot.Official (eq_of_isFrameSign exists_isPathBetween)

noncomputable section

namespace FurtherProofs.InstantonKnot.FloerSlice

variable (N : FloerSlice) (x y : N.Generator)

/-- The trajectories of index one on a slice have signs. -/
private theorem exists_isTrajectorySign {B : ℝ → FrameOneForm N.data.atlas}
    (hB : B ∈ N.orientation.trajectories x y 1) :
    ∃ σ, ∀ C ∈ translationOrbit B, N.orientation.IsTrajectorySign x y C σ := by
  obtain ⟨-, o, ρ, -, -, η, d, τ, ho, hd⟩ := N.exists_isOfficial
  obtain ⟨σ, hσ⟩ := ho.exists_isTrajectorySign (hd.mem_trajectories hB)
  refine ⟨σ, ?_⟩
  rintro _ ⟨c, rfl⟩
  obtain ⟨β, -, hβ⟩ := exists_isPathBetween (mem_image_of_mem _ hB) ⟨c, rfl⟩
  obtain ⟨β', -, hβ'⟩ := exists_isPathBetween
    (mem_image_of_mem _ (hd.mem_trajectories hB)) ⟨c, rfl⟩
  have h := hd.symm.isTrajectorySign hβ' (hσ _ ⟨c, rfl⟩)
  rwa [hd.carriedForm_star hβ.isConnection] at h

/-- There are finitely many trajectories of index one on a slice. -/
private theorem finite_orbits :
    (translationOrbit '' N.orientation.trajectories x y 1).Finite := by
  obtain ⟨-, o, ρ, -, h, η, d, τ, ho, hd⟩ := N.exists_isOfficial
  refine ((ho.finite_orbits h x y).image (image fun B t =>
    carriedForm (fun i r => star (τ x i r)) (B t))).subset ?_
  rintro _ ⟨B, hB, rfl⟩
  refine ⟨_, mem_image_of_mem _ (hd.mem_trajectories hB), ?_⟩
  refine (range_comp _ _).symm.trans (congrArg range (funext fun c => ?_))
  obtain ⟨β, -, hβ⟩ := exists_isPathBetween (mem_image_of_mem _ hB) ⟨c, rfl⟩
  exact hd.carriedForm_star hβ.isConnection

end FurtherProofs.InstantonKnot.FloerSlice

namespace InstantonFloer.Admissible

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

/-- **There are finitely many generators.** -/
theorem FloerData.finite_criticalClass (a : FloerData o w) : Finite a.CriticalClass :=
  have := a.t2Space
  have := a.compactSpace
  GaugeAnalysis.finite_criticalClass_of_isTransverseCurve a a.isAdmissible.choose_spec.1

namespace OrientationData

variable (d : OrientationData a) (x y : a.CriticalClass)

open FurtherProofs.InstantonKnot in
/-- The data of a closed three-manifold with an admissible bundle as a slice. -/
private def slice (e : Closed.OrientedFrame o) : FloerSlice :=
  have := a.t2Space
  have := a.compactSpace
  .ofData (A := a.marked) d (d.exists_isParity a.marked.isTransverseCurve).choose_spec ⟨e⟩

/-- **There are finitely many trajectories** of index one between two generators, up to
translation. -/
theorem finite_orbits (e : Closed.OrientedFrame o) :
    (translationOrbit '' d.trajectories x y 1).Finite :=
  (d.slice e).finite_orbits x y

/-- **Each trajectory of index one has exactly one sign**, which it shares with its translates. -/
theorem existsUnique_sign (e : Closed.OrientedFrame o) {O : Set (ℝ → FrameOneForm a.atlas)}
    (hO : O ∈ translationOrbit '' d.trajectories x y 1) :
    ∃! σ : ℤ, ∀ B ∈ O, d.IsTrajectorySign x y B σ := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨B, hB, rfl⟩ := hO
  obtain ⟨σ, hσ⟩ := (d.slice e).exists_isTrajectorySign x y hB
  have h : B ∈ translationOrbit B := ⟨0, funext fun t => congrArg B (add_zero t)⟩
  exact ⟨σ, hσ, fun σ' hσ' => eq_of_isFrameSign (hσ' B h).2 (hσ B h).2⟩

/-- **The entries of the differential** are finite sums of signs. -/
theorem exists_count_eq_sum (e : Closed.OrientedFrame o) :
    ∃ σ : Set (ℝ → FrameOneForm a.atlas) → ℤˣ,
      (∀ O ∈ translationOrbit '' d.trajectories x y 1, ∀ B ∈ O, d.IsTrajectorySign x y B (σ O)) ∧
        d.count x y = ∑ O ∈ (d.finite_orbits x y e).toFinset, (σ O : ℤ) := by
  have key (O) (hO : O ∈ translationOrbit '' d.trajectories x y 1) :
      ∃ ε : ℤˣ, ∀ B ∈ O, d.IsTrajectorySign x y B ε := by
    obtain ⟨σ, hσ, -⟩ := d.existsUnique_sign x y e hO
    obtain ⟨B, -, rfl⟩ := hO
    obtain ⟨-, p, -, hp⟩ := hσ _ ⟨0, rfl⟩
    exact ⟨hp.1.unit, hσ⟩
  choose! σ hσ using key
  refine ⟨σ, hσ, (finsum_mem_eq_finite_toFinset_sum _ (d.finite_orbits x y e)).trans
    (Finset.sum_congr rfl fun O hO => ?_)⟩
  have hO := (d.finite_orbits x y e).mem_toFinset.1 hO
  have h := d.existsUnique_sign x y e hO
  exact (dif_pos h).trans (h.unique h.choose_spec.1 (hσ O hO))

end OrientationData

end InstantonFloer.Admissible

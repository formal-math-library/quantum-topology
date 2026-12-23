import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides
import Canon.Published2.BoundingDiscs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Curves that bound discs on one side of a surface

The proofs give a smooth disc in a three-manifold by a smooth map of the whole plane, the official
definition by a map that is smooth near the closed unit disc.  Every map of the second kind agrees
near the closed disc with one of the first, so the curves that bound discs in a subset are the same.

## Main results

* `Published2.Links.BoundingDiscs.boundsSmoothDiscIn_iff`: for one curve.
* `Published2.Links.BoundingDiscs.boundDisjointDiscsIn_iff`: for a family of curves and disjoint
  discs.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

namespace Published2.Links.BoundingDiscs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- A map of the plane that is smooth near the closed unit disc agrees near that disc with a map
that is smooth on the whole plane. -/
theorem exists_contMDiff_eventuallyEq {f : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (hUs : closedBall (0 : ℂ) 1 ⊆ U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) :
    ∃ d : ℂ → X, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧ ∀ z ∈ closedBall (0 : ℂ) 1, d =ᶠ[𝓝 z] f := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU hUs
  rw [cthickening_closedBall hδ.le zero_le_one] at h
  let b : ContDiffBump (0 : ℂ) := ⟨1 + δ / 2, 1 + δ, by positivity, by linarith⟩
  refine ⟨fun z => f ((b z : ℝ) • z), hf.comp_contMDiff (b.contDiff.smul contDiff_id).contMDiff
    fun z => h ?_, fun z hz => ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg b.nonneg]
    rcases lt_or_ge ‖z‖ (1 + δ) with hz | hz
    · exact (mul_le_of_le_one_left (norm_nonneg z) b.le_one).trans (hz.le.trans_eq (add_comm _ _))
    · rw [b.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
      positivity
  · filter_upwards [ball_mem_nhds z (half_pos hδ)] with w hw
    rw [b.one_of_mem_closedBall, one_smul]
    exact mem_closedBall.2 ((dist_triangle w z 0).trans
      ((add_le_add (mem_ball.1 hw).le (mem_closedBall.1 hz)).trans_eq (add_comm _ _)))

/-- The subset `C` of a smooth three-manifold is the rim of a smooth disc with its inside in `U` in
the sense of the proofs exactly when it bounds a disc in `U` officially, for all `U` and `C`. -/
theorem boundsSmoothDiscIn_iff {U C : Set X} :
    Canon.BoundsSmoothDiscIn U C ↔ Published2.BoundingDiscs.BoundsDiscIn U C := by
  have key {d : ℂ → X} (h : InjOn d (closedBall 0 1)) :
      d '' closedBall 0 1 \ d '' sphere 0 1 = d '' ball 0 1 := by
    rw [← h.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  constructor
  · rintro ⟨d, hd, himm, hinj, rfl, hin⟩
    exact ⟨_, ⟨d, ⟨univ, isOpen_univ, subset_univ _, hd.contMDiffOn⟩, hinj,
      fun z hz => himm z (mem_closedBall_zero_iff.1 hz), rfl, rfl⟩, by rwa [key hinj]⟩
  · rintro ⟨_, ⟨f, ⟨V, hV, hVs, hf⟩, hinj, himm, rfl, rfl⟩, hin⟩
    obtain ⟨d, hd, hdf⟩ := exists_contMDiff_eventuallyEq hV hVs hf
    have h : EqOn d f (closedBall 0 1) := fun z hz => (hdf z hz).self_of_nhds
    refine ⟨d, hd, fun z hz => ?_, hinj.congr h.symm, (h.mono sphere_subset_closedBall).image_eq,
      by rwa [(h.mono ball_subset_closedBall).image_eq, ← key hinj]⟩
    have hz := mem_closedBall_zero_iff.2 hz
    rw [Canon.differential, (hdf z hz).mfderiv_eq]
    exact himm z hz

/-- The subsets `C i` of a smooth three-manifold are rims of disjoint smooth discs with their
insides in `U` in the sense of the proofs exactly when they bound disjoint discs in `U` officially,
for all `U` and all finite families. -/
theorem boundDisjointDiscsIn_iff {n : ℕ} {U : Set X} {C : Fin n → Set X} :
    Canon.BoundDisjointDiscsIn U C ↔ Published2.BoundingDiscs.BoundDisjointDiscsIn U C := by
  constructor
  · rintro ⟨W, hW, h⟩
    choose hCW hD using h
    choose D hD hDU using fun i => boundsSmoothDiscIn_iff.1 (hD i)
    have hDW (i) : D i ⊆ W i := fun x hx =>
      (em (x ∈ C i)).elim (fun h => hCW i h) fun h => (hDU i ⟨hx, h⟩).2
    exact ⟨D, fun i => ⟨hD i, (hDU i).trans inter_subset_left⟩,
      fun i j hij => (hW hij).mono (hDW i) (hDW j)⟩
  · rintro ⟨D, h, hD⟩
    refine ⟨D, hD, fun i => ⟨?_, boundsSmoothDiscIn_iff.2
      ⟨D i, (h i).1, subset_inter (h i).2 sdiff_subset⟩⟩⟩
    obtain ⟨f, -, -, -, hf, hC⟩ := (h i).1
    exact hC ▸ hf ▸ image_mono sphere_subset_closedBall

end Published2.Links.BoundingDiscs

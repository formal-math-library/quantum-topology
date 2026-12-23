/-
The holomorphic bigon between the real axis and the unit circle as a disk in the model of the
first symmetric product of the plane.
-/
import Canon.Lemmas.HeegaardFloer.HolomorphicBigon
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.HeegaardFloer.Translation

/-!
# The holomorphic bigon as a Whitney disk

The conformal map `HeegaardFloer.bigonDisk` of the closed unit disk onto the upper half of the
unit disk is a Whitney disk from `-1` to `1` between the real axis and the unit circle without
the point `-i`.  In the model `ℂ^1` of the first symmetric product of the plane it is holomorphic
for the standard complex structure, and its translates by the automorphisms of the disk that fix
`±i` are pairwise different.

## Main results

* `HeegaardFloer.isWhitneyDisk_bigonDisk_punctured`: it is a Whitney disk.
* `HeegaardFloer.isHolomorphicDisk_planeDisk_bigonDisk`: it is holomorphic.
* `HeegaardFloer.isTranslate_comp_diskTranslation`,
  `HeegaardFloer.IsTranslate.exists_eq_comp_diskTranslation`: the translates of a disk are its
  composites with the automorphisms.
* `HeegaardFloer.infinite_setOf_isTranslate_planeDisk_bigonDisk`: it has infinitely many
  translates.
-/

open scoped Manifold ContDiff

open Complex Metric

namespace HeegaardFloer

open PlaneModel

/-- The conformal map of the closed unit disk onto the upper half of the closed unit disk is a
Whitney disk from `-1` to `1` between the real axis and the unit circle without the point
`-i`. -/
theorem isWhitneyDisk_bigonDisk_punctured :
    IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1 bigonDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ⟨?_, ?_⟩⟩
  · rw [bigonDisk_apply, hz, bigonMap_neg_I]
  · rw [bigonDisk_apply, hz, bigonMap_I]
  · exact im_bigonMap_of_re_nonneg hn hre
  · exact norm_bigonMap_of_re_nonpos hn hre
  · intro h
    have h1 := im_bigonMap_nonneg_of_re_nonpos hn hre
    rw [bigonDisk_apply] at h
    rw [h] at h1
    simp at h1
    linarith

/-- At the point `1`, in the middle of the first boundary arc, the conformal map takes the value
`0`, which is not on the unit circle. -/
theorem bigonMap_one : bigonMap 1 = 0 := by
  simp [bigonMap, add_comm]

/-- The conformal map is complex differentiable in the open unit disk. -/
theorem differentiableOn_diskExtension_bigonDisk :
    DifferentiableOn ℂ (diskExtension bigonDisk) (ball 0 1) :=
  differentiableOn_bigonMap.congr fun z hz => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    simp [diskExtension, hz', bigonDisk_apply]

/-- In the model `ℂ^1`, the conformal map is a holomorphic disk for the standard complex
structure, multiplication by `i`. -/
theorem isHolomorphicDisk_planeDisk_bigonDisk :
    IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
        (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) (planeDisk bigonDisk) :=
  (isHolomorphicDisk_planeDisk_iff bigonDisk).2 differentiableOn_diskExtension_bigonDisk

/-- Composing a map of the closed unit disk with the automorphism `z ↦ (z - i c) / (1 + i c z)`
gives a translate of the map. -/
theorem isTranslate_comp_diskTranslation {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) {c : ℝ} (hc : |c| < 1) :
    IsTranslate u (u.comp (diskTranslation c hc)) :=
  ⟨c, hc, fun z z' h => by
    rw [ContinuousMap.comp_apply, (eq_diskTranslation_iff hc z z').2 h]⟩

/-- A translate of a map of the closed unit disk is its composite with one of the automorphisms
`z ↦ (z - i c) / (1 + i c z)`. -/
theorem IsTranslate.exists_eq_comp_diskTranslation {X : Type*} [TopologicalSpace X]
    {u v : C(closedBall (0 : ℂ) 1, X)} (h : IsTranslate u v) :
    ∃ (c : ℝ) (hc : |c| < 1), v = u.comp (diskTranslation c hc) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, ContinuousMap.ext fun z =>
    h z (diskTranslation c hc z) ((eq_diskTranslation_iff hc z _).1 rfl)⟩

/-- In the model `ℂ^1`, the conformal map has infinitely many translates: the translations of
the strip act freely on it. -/
theorem infinite_setOf_isTranslate_planeDisk_bigonDisk :
    {V | IsTranslate (planeDisk bigonDisk) V}.Infinite := by
  have hmaps : ∀ c : Set.Ioo (-1 : ℝ) 1, |(c : ℝ)| < 1 := fun c => abs_lt.2 c.2
  have hinj : Function.Injective fun c : Set.Ioo (-1 : ℝ) 1 =>
      (planeDisk bigonDisk).comp (diskTranslation c (hmaps c)) := by
    intro c d h
    refine Subtype.ext (diskTranslation_injective (hmaps c) (hmaps d)
      (ContinuousMap.ext fun z => injective_bigonDisk ?_))
    exact congrFun (DFunLike.congr_fun h z) 0
  have hinf : Infinite (Set.Ioo (-1 : ℝ) 1) := (Set.Ioo_infinite (by norm_num)).to_subtype
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨c, rfl⟩
  exact isTranslate_comp_diskTranslation _ (hmaps c)

end HeegaardFloer

import Canon.Geometry.Manifold.Instances.Stiefel.Stable
import Canon.Lemmas.Links2.ManifoldSpace.Image
import Canon.Published2.ManifoldSpace.Planes
import Canon.Published2.ManifoldSpace.Scanning

/-!
# Submanifolds raised along a new axis

A submanifold `W` of `ℝ^N` is placed in `ℝ^(N + 1)` at a height, which a point of the unit interval
gives as in scanning. At the ends of the interval it disappears. Affine planes stay affine planes.

## Main results

* `Published2.ManifoldSpace.mem_scanned_image`: the points of the raised manifold.
* `Published2.ManifoldSpace.IsStructuredFamily.scanned_image`: a continuous family can be raised.
* `Published2.ManifoldSpace.scanned_image_affinePlane`: raised affine planes.
* `Published2.ManifoldSpace.scanned_image_scanned`: one can scan along the last old axes before.
-/

open Set
open scoped unitInterval

namespace Published2.ManifoldSpace

variable {Y Y' : Type*} {N k m : ℕ}

theorem stageInclusion_single (i : Fin N) (a : ℝ) :
    EuclideanSpace.stageInclusion N (EuclideanSpace.single i a) =
      EuclideanSpace.single i.castSucc a := by
  ext l
  refine Fin.lastCases ?_ (fun l => ?_) l <;> simp [EuclideanSpace.stageInclusion]

theorem displacement_one (t : Fin 1 → I) : displacement (le_refl (N + 1)) t =
    EuclideanSpace.single (Fin.last N) (position (t 0)) := by
  have h (i : Fin 1) : Fin.castLE (le_refl (N + 1)) (Fin.natAdd N i) = Fin.last N :=
    Fin.ext (by simp)
  simp_rw [displacement, h]
  ext i
  simp

theorem displacement_succ (h : k + m = N) (h' : k + (m + 1) = N + 1) (t : Fin (m + 1) → I) :
    displacement h'.le t =
      EuclideanSpace.stageInclusion N (displacement h.le fun i => t i.castSucc) +
        EuclideanSpace.single (Fin.last N) (position (t (Fin.last m))) := by
  subst h
  have h1 (i : Fin m) : Fin.castLE h'.le (Fin.natAdd k i.castSucc) =
      (Fin.castLE (le_refl (k + m)) (Fin.natAdd k i)).castSucc := Fin.ext (by simp)
  have h2 : Fin.castLE h'.le (Fin.natAdd k (Fin.last m)) = Fin.last (k + m) := Fin.ext (by simp)
  simp_rw [displacement, Fin.sum_univ_castSucc, h2, h1, map_sum, map_smul, stageInclusion_single]
  congr 1
  ext i
  simp

/-- The points of a manifold raised along the new axis. -/
theorem mem_scanned_image {j : Y → Y'} {W : Set (EuclideanSpace ℝ (Fin N) × Y)} {t : Fin 1 → I}
    {z : EuclideanSpace ℝ (Fin (N + 1)) × Y'} :
    z ∈ scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' W) t ↔
      ¬ (t 0 = 0 ∨ t 0 = 1) ∧ ∃ w ∈ W, z = (EuclideanSpace.stageInclusion N w.1 +
        EuclideanSpace.single (Fin.last N) (position (t 0)), j w.2) := by
  simp only [scanned, displacement_one, Cube.boundary, mem_ofPred_eq, Fin.exists_fin_one, mem_image,
    Prod.ext_iff, Prod.map_fst, Prod.map_snd, ← sub_eq_iff_eq_add, eq_comm]

/-- A continuous family of submanifolds with structure can be raised along the new axis. -/
theorem IsStructuredFamily.scanned_image {P : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Y'] {n : ℕ∞} {d : ℕ} {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {ξ' : Y' → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))}
    {W : P → Set (EuclideanSpace ℝ (Fin N) × Y)} (hW : IsStructuredFamily n d univ ξ W)
    (j : C(Y, Y')) (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap) :
    IsStructuredFamily n d univ ξ' fun p : P × (Fin 1 → I) =>
      scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' W p.1) p.2 := by
  have hW' := hW.image (f := (EuclideanSpace.stageInclusion N).toContinuousLinearMap)
    (EuclideanSpace.stageInclusion N).injective j.continuous hj
  refine isStructuredFamily_scanned le_rfl hW' ?_
  rintro p _ ⟨z, -, rfl⟩ i hi
  obtain rfl := Fin.last_le_iff.1 hi
  simp [EuclideanSpace.stageInclusion]

/-- Scanning along the last old axes and then along the new axis is scanning along all of them. -/
theorem scanned_image_scanned (h : k + m = N) (h' : k + (m + 1) = N + 1) (j : Y → Y')
    (W : Set (EuclideanSpace ℝ (Fin N) × Y)) (t : Fin (m + 1) → I) :
    scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j ''
        scanned h.le W fun i => t i.castSucc) (fun _ : Fin 1 => t (Fin.last m)) =
      scanned h'.le (Prod.map (EuclideanSpace.stageInclusion N) j '' W) t := by
  ext z
  rw [mem_scanned_image]
  constructor
  · rintro ⟨h1, w, hw, rfl⟩
    refine ⟨?_, _, hw.2, ?_⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases (fun hi => h1 hi) (fun i hi => hw.1 ⟨i, hi⟩) i hi
    · simp [displacement_succ h h', map_sub]
  · rintro ⟨h1, w, hw, h2⟩
    refine ⟨fun h3 => h1 ⟨_, h3⟩, (w.1 + displacement h.le fun i => t i.castSucc, w.2),
      ⟨fun ⟨i, hi⟩ => h1 ⟨_, hi⟩, by simpa⟩, ?_⟩
    rw [displacement_succ h h', ← sub_sub, eq_comm, Prod.ext_iff] at h2
    ext1
    · simpa [sub_eq_iff_eq_add, add_assoc, add_comm, add_left_comm] using h2.1
    · exact h2.2

section Planes

variable {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
  {ξ' : Y' → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))} {j : Y → Y'}

/-- A raised affine plane is an affine plane. -/
theorem scanned_image_affinePlane
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap) (y : Y)
    (v : EuclideanSpace ℝ (Fin N)) {t : Fin 1 → I} (ht : t ∉ Cube.boundary (Fin 1)) :
    scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' affinePlane ξ y v) t =
      affinePlane ξ' (j y) (EuclideanSpace.stageInclusion N v +
        EuclideanSpace.single (Fin.last N) (position (t 0))) := by
  ext z
  rw [mem_scanned_image, and_iff_right fun h => ht ⟨0, h⟩]
  constructor
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    refine ⟨?_, rfl⟩
    rw [hj, add_sub_add_right_eq_sub, ← map_sub]
    exact Submodule.mem_map_of_mem hw
  · rintro ⟨hz, hy⟩
    rw [hj] at hz
    obtain ⟨u, hu, h⟩ := hz
    refine ⟨(u + v, y), ⟨by simpa using hu, rfl⟩, Prod.ext ?_ hy⟩
    rw [map_add, add_assoc, ← sub_eq_iff_eq_add]
    exact h.symm

theorem scanned_image_mem_affinePlanes
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap)
    (W : Set (EuclideanSpace ℝ (Fin N) × Y)) (hW : W ∈ affinePlanes ξ) (t : Fin 1 → I) :
    scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' W) t ∈ affinePlanes ξ' := by
  by_cases ht : t ∈ Cube.boundary (Fin 1)
  · exact Or.inl (eq_empty_of_forall_notMem fun _ hz => hz.1 ht)
  · obtain rfl | ⟨p, rfl⟩ := hW
    · exact Or.inl (eq_empty_of_forall_notMem fun _ hz => by simpa using hz.2)
    · exact Or.inr ⟨(j p.1, _), (scanned_image_affinePlane hj p.1 p.2 ht).symm⟩

end Planes

end Published2.ManifoldSpace

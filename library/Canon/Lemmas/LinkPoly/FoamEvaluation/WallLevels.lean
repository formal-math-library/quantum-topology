/-
Walls on the two sides of a plane and triangles in it.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWalls

/-!
# Walls about the middle plane

Walls from below and from above meet only in the middle plane, where they are segments; a wall
meets a figure in that plane as its segment does.

* `GlFoam.middleLift`: the plane as the middle of the slab.
* `GlFoam.collarFan_height_mem`: the heights of the corners of a wall.
* `GlFoam.wall_opposite_inter`: walls on the two sides meet in their common part.
* `GlFoam.wall_middleLift_inter`: a wall and a figure in the middle plane meet in their common part.
-/

namespace GlFoam

/-- The lift of the plane to the middle of the slab. -/
noncomputable def middleLift : ℝ × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
  (LinearMap.inl ℝ (ℝ × ℝ) ℝ).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) (((0, 0), 1 / 2) : (ℝ × ℝ) × ℝ)

/-- The lift of a point to the middle of the slab. -/
theorem middleLift_apply (q : ℝ × ℝ) : middleLift q = (q, 1 / 2) := by
  simp [middleLift, Prod.ext_iff]

/-- The lift to the middle of the slab is injective. -/
theorem middleLift_injective : Function.Injective middleLift := fun q q' h => by
  rw [middleLift_apply, middleLift_apply] at h
  exact congrArg Prod.fst h

variable {a b a' b' : ℝ × ℝ} {z z' w : ℝ}

/-- The corners of a wall are between its two levels. -/
theorem collarFan_height_mem (j : Fin 4) (k : Fin 3) :
    (collarFan a b z z' j k).2 ∈ segment ℝ z z' :=
  (wall_proj (subset_convexHull ℝ _ (Set.mem_range_self k))).2

/-- Walls on the two sides of a level over segments that coincide or meet in common ends meet in
their common part. -/
theorem wall_opposite_inter (hz : z < z') (hw : z' < w)
    (hmeet : ({a, b} : Set (ℝ × ℝ)) = {a', b'} ∨
      segment ℝ a b ∩ segment ℝ a' b' ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {a', b'}) (i j : Fin 4) :
    convexHull ℝ (Set.range (collarFan a b z z' i)) ∩
        convexHull ℝ (Set.range (collarFan a' b' w z' j)) ⊆
      convexHull ℝ (Set.range (collarFan a b z z' i) ∩ Set.range (collarFan a' b' w z' j)) := by
  rintro v ⟨hv, hv'⟩
  have h1 := (wall_proj hv).2
  have h2 := (wall_proj hv').2
  rw [segment_eq_Icc hz.le] at h1
  rw [segment_symm, segment_eq_Icc hw.le] at h2
  have hm : v.2 = z' := le_antisymm h1.2 h2.1
  refine convexHull_mono ?_ (level_inter Set.inter_subset_right Set.inter_subset_right hmeet
    ⟨wall_level hz.ne hv hm, wall_level hw.ne' hv' hm⟩)
  exact fun x hx => ⟨hx.1.1, hx.2.1⟩

/-- A wall to the middle plane meets a figure there in their common part, if its segment does. -/
theorem wall_middleLift_inter (hz : z ≠ 1 / 2) {T : Set (ℝ × ℝ)}
    (hT : ∀ q ∈ convexHull ℝ T, q ∈ segment ℝ a b → q ∈ convexHull ℝ (T ∩ {a, b})) (i : Fin 4) :
    convexHull ℝ (Set.range (collarFan a b z (1 / 2) i)) ∩ convexHull ℝ (middleLift '' T) ⊆
      convexHull ℝ (Set.range (collarFan a b z (1 / 2) i) ∩ middleLift '' T) := by
  rintro v ⟨hv, hv'⟩
  rw [← AffineMap.image_convexHull] at hv'
  obtain ⟨q, hq, rfl⟩ := hv'
  have hA := wall_level hz hv (by rw [middleLift_apply])
  have hseg : q ∈ segment ℝ a b := by
    have := (level_proj Set.inter_subset_right hA).1
    rwa [middleLift_apply] at this
  have h1 := Set.mem_image_of_mem middleLift (hT q hq hseg)
  rw [AffineMap.image_convexHull] at h1
  have hpair : middleLift '' (T ∩ {a, b}) ⊆ {(a, 1 / 2), (b, 1 / 2)} := by
    rintro _ ⟨r, ⟨-, rfl | rfl⟩, rfl⟩ <;> simp [middleLift_apply]
  refine convexHull_mono ?_
    (convexHull_inter_of_subset_pair Set.inter_subset_right hpair ⟨hA, h1⟩)
  exact Set.inter_subset_inter Set.inter_subset_left (Set.image_mono Set.inter_subset_left)

end GlFoam

/-
Charts of the pair of pants by itself, and the markings of it without curves.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsParity
import Canon.Surface.Marking

/-!
# Charts and markings of the pair of pants

A chart of the standard pair of pants by itself permutes the boundary circles with their lowest
points, and interior points are those which go to interior points.  A marking without curves
consists of three seams in one such chart.

## Main results

* `FurtherNotions.LegoGraph.mapsTo_circle`, `mem_inner_iff`: circles and interior points in a chart.
* `FurtherNotions.LegoGraph.exists_seams`: the seams of a marking without curves.
-/

open scoped Manifold
open Metric Set Complex Surface Surface.Planar Surface.PantsModel
open BordismPresentation.SeamOrientation BordismPresentation.PantsParity

namespace FurtherNotions.LegoGraph

variable {φ : ℂ → Pants}

/-- A chart of the pair of pants carries the circle of a corner to the circle of its image. -/
theorem mapsTo_circle (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ)
    {j k : Fin 3} (h : (φ (corner j) : ℂ) = corner k) :
    MapsTo (fun z => (φ z : ℂ)) (sphere (![-1, 0, 1] j) (![1 / 2, 2, 1 / 2] j))
      (sphere (![-1, 0, 1] k) (![1 / 2, 2, 1 / 2] k)) := by
  have hcirc : ∀ i : Fin 3, ∃ l, pants.centre l = ![-1, 0, 1] i ∧
      pants.radius l = ![1 / 2, 2, 1 / 2] i ∧
        corner i ∈ sphere (pants.centre l) (pants.radius l) := by
    have hI : ∀ z : ℂ, ‖z - I / 2 - z‖ = 1 / 2 := fun z => by
      rw [show z - I / 2 - z = -(I / 2) by ring]
      simp
    intro i
    fin_cases i
    · exact ⟨1, rfl, rfl, mem_sphere_iff_norm.2 (hI (-1))⟩
    · exact ⟨0, rfl, rfl, by simp [pants, corner, outerPoint]⟩
    · exact ⟨2, rfl, rfl, mem_sphere_iff_norm.2 (hI 1)⟩
  obtain ⟨j', hj, hj', hjm⟩ := hcirc j
  obtain ⟨k', hk, hk', hkm⟩ := hcirc k
  rw [← hj, ← hj', ← hk, ← hk']
  obtain ⟨y, -, hy⟩ := (hφ.2.2.2.2.1 _ (circles_eq ▸ mem_range_self j')).2.resolve_left
    (notMem_empty _)
  intro z hz
  have := hy.subset (mem_image_of_mem φ hz)
  rwa [connectedComponentIn_eq (hy.subset (mem_image_of_mem φ hjm)),
    pants.connectedComponentIn_boundary (h ▸ hkm)] at this

/-- A chart of the pair of pants carries interior points, and only these, to interior points. -/
theorem mem_inner_iff (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ)
    {z : ℂ} (hz : z ∈ pants.carrier) : (φ z : ℂ) ∈ pants.inner ↔ z ∈ pants.inner := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hzi
    obtain ⟨k, hk⟩ := pants.mem_sdiff_inner.1 ⟨hz, hzi⟩
    obtain ⟨y, -, hy⟩ := (hφ.2.2.2.2.1 _ (circles_eq ▸ mem_range_self k)).2.resolve_left
      (notMem_empty _)
    have := connectedComponentIn_subset _ _ (hy.subset (mem_image_of_mem φ hk))
    rw [boundary_eq] at this
    exact this.2 h
  · have := (eq_of_isCutComponent hφ.2.2.1).subset (mem_image_of_mem φ (inner_eq.subset h))
    rwa [lift_image pants.inner_subset_carrier] at this

/-- A seam leaves the interior of the pair of pants only at the lowest points of the circles. -/
theorem seam_subset {T : Set (Set ℂ)} (hT : IsPantsSeams T) {A : Set ℂ} (hA : A ∈ T) :
    A ⊆ openHoledDisc 2 pantsHoles ∪ vertices 2 pantsHoles := by
  have key : ∀ {B : Set ℂ} {p q : ℂ}, IsPantsArc B p q →
      B ⊆ openHoledDisc 2 pantsHoles ∪ {p, q} := by
    rintro B p q ⟨γ, -, rfl, rfl, rfl, hi⟩ _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · exact .inr (.inl (congrArg γ h0))
    by_cases h1 : t = 1
    · exact .inr (.inr (congrArg γ h1))
    exact .inl (hi t h0 h1)
  rw [vertices_eq]
  obtain ⟨A', B, C, hA', hB, hC, -, -, -, rfl⟩ := hT
  rcases hA with rfl | rfl | rfl
  · exact (key hA').trans (union_subset_union_right _ (by grind))
  · exact (key hB).trans (union_subset_union_right _ (by grind))
  · exact (key hC).trans (union_subset_union_right _ (by grind))

variable {M : Marking eSurface}

/-- A chart of a marking without curves is a chart of the pair of pants, and all seams meet its
image. -/
theorem chart_of_curves_eq_empty (hM : M.curves = ∅)
    (hφ : IsPieceChart eSurface M.curves (M.points ∪ eSurface.markedPoints) 2 pantsHoles φ) :
    IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ ∧
      seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) = M.seams := by
  have hp : M.points = ∅ := subset_empty_iff.1 (by
    have := M.points_subset
    rwa [hM, sUnion_empty] at this)
  rw [hM, hp] at hφ
  refine ⟨hφ, subset_antisymm (fun _ h => h.1) fun A hA => ⟨hA, ?_⟩⟩
  have h := M.seam_meets A hA
  rwa [hM, sdiff_boundary, ← lift_image pants.inner_subset_carrier,
    ← eq_of_isCutComponent hφ.2.2.1] at h

/-- A marking without curves consists of three seams in a chart of the pair of pants. -/
theorem exists_seams (hM : M.curves = ∅) : ∃ (φ : ℂ → Pants) (T : Set (Set ℂ)),
    IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ ∧ IsPantsSeams T ∧
      M.seams = (fun s => φ '' s) '' T := by
  have h0 : (0 : ℂ) ∈ pants.inner := by
    rw [inner_eq, mem_openHoledDisc_pants]
    norm_num
  obtain ⟨φ, T, hφ, -, hT, hs⟩ := M.exists_pants (lift 0) (by
    rw [hM, sdiff_boundary, mem_preimage, val_lift (pants.inner_subset_carrier h0)]
    exact h0)
  obtain ⟨h, e⟩ := chart_of_curves_eq_empty hM hφ
  exact ⟨φ, T, h, hT, e ▸ hs⟩

end FurtherNotions.LegoGraph

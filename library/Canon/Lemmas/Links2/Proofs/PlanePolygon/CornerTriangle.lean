import Canon.Lemmas.Links2.Proofs.PlanePolygon.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Ears
import Canon.Published2.PlanePolygon.Ear
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The triangle at a corner of a plane polygon

The proofs describe the triangle at a corner of a plane polygon by coordinates along the two sides.

## Main statements

* `Published2.Links.PlanePolygon.cornerTriangle_eq_iff`: the closed triangle is the official one
  exactly when the three corners do not lie on a line.
* `Published2.Links.PlanePolygon.cornerInside_eq`: the open triangle is always the interior of the
  official closed one.
-/

open Complex Set Canon.PlanePolygon

noncomputable section

namespace Published2.Links.PlanePolygon

variable {u v w : ℂ}

/-- Three points lie on a line exactly when two sides of their triangle are parallel. -/
theorem collinear_iff_cross : Collinear ℝ {u, v, w} ↔ cross (u - v) (w - v) = 0 := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨r, hr⟩ := hd u (by simp)
    obtain ⟨s, hs⟩ := hd w (by simp)
    rw [hr, hs]
    simp [cross]
    ring
  · intro h
    by_cases hw : w = v
    · exact ⟨u - v, by
        rintro _ (rfl | rfl | rfl)
        exacts [⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp [hw]⟩]⟩
    · have hne : w - v ≠ 0 := sub_ne_zero.2 hw
      refine ⟨w - v, fun p hp => ?_⟩
      obtain rfl | rfl | rfl : p = u ∨ p = v ∨ p = w := hp
      · refine ⟨((p - v) / (w - v)).re, ?_⟩
        have him : ((p - v) / (w - v)).im = 0 := by
          rw [Complex.div_im, ← sub_div, div_eq_zero_iff]
          simp only [cross] at h
          exact .inl (by linarith)
        have he : ((((p - v) / (w - v)).re : ℝ) : ℂ) = (p - v) / (w - v) :=
          Complex.ext (by simp) (by simp [him])
        rw [Complex.real_smul, he, div_mul_cancel₀ _ hne]
        simp
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]

/-- The triangle given by coordinates is the convex hull of its corners. -/
theorem triangle_eq_convexHull (h : cross (u - v) (w - v) ≠ 0) :
    triangle u v w = convexHull ℝ {u, v, w} := by
  refine Subset.antisymm (fun q hq => ?_) (convexHull_min ?_ convex_triangle)
  · have h3 := (convex_convexHull ℝ {u, v, w}).sum_mem (t := Finset.univ)
      (w := ![coordU u v w q, coordV u v w q, coordW u v w q]) (z := ![u, v, w])
      (fun j _ => by fin_cases j; exacts [hq.1, hq.2.2, hq.2.1])
      (by simp [Fin.sum_univ_three, coordV]; ring)
      (fun j _ => subset_convexHull _ _ (by fin_cases j <;> simp))
    convert h3 using 1
    rw [Fin.sum_univ_three]
    refine (eq_add_coord h q).trans ?_
    simp [coordV]
    ring
  · rintro _ (rfl | rfl | rfl)
    exacts [segment_left_subset_triangle h (left_mem_segment ℝ _ _),
      segment_left_subset_triangle h (right_mem_segment ℝ _ _),
      segment_subset_triangle h (left_mem_segment ℝ _ _)]

/-- The open triangle given by coordinates is the interior of the convex hull of the corners. -/
theorem openTriangle_eq_interior : openTriangle u v w = interior (convexHull ℝ {u, v, w}) := by
  by_cases h : cross (u - v) (w - v) = 0
  · rw [eq_comm, show openTriangle u v w = ∅ from
      eq_empty_of_forall_notMem fun q hq => by simpa [coordU, h] using hq.1]
    refine not_nonempty_iff_eq_empty.1 fun hne => ?_
    have h1 := interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hne
    have h2 := collinear_iff_finrank_le_one.1 (collinear_iff_cross.2 h)
    rw [← direction_affineSpan, h1, AffineSubspace.direction_top, finrank_top,
      Complex.finrank_real_complex] at h2
    omega
  rw [← triangle_eq_convexHull h]
  obtain ⟨hU, hW⟩ := continuous_coord (u := u) (v := v) (w := w)
  refine Subset.antisymm (interior_maximal openTriangle_subset
    ((isOpen_lt continuous_const hU).inter ((isOpen_lt continuous_const hW).inter
      (isOpen_lt continuous_const ((continuous_const.sub hU).sub hW))))) fun q hq => ?_
  have key : ∀ d : ℂ, ∃ t : ℝ, t < 0 ∧ q + (t : ℂ) * (d - q) ∈ triangle u v w := fun d => by
    have hlim : Filter.Tendsto (fun t : ℝ => q + (t : ℂ) * (d - q)) (nhdsWithin 0 (Iio 0))
        (nhds q) :=
      ((by fun_prop : Continuous fun t : ℝ => q + (t : ℂ) * (d - q)).tendsto' 0 q
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hq)).and
      self_mem_nhdsWithin).exists
    exact ⟨t, ht.2, ht.1⟩
  obtain ⟨r, hr, hr'⟩ := key u
  obtain ⟨s, hs, hs'⟩ := key w
  obtain ⟨t, ht, ht'⟩ := key v
  have h1 := hr'.1
  have h2 := hs'.2.1
  have h3 := ht'.2.2
  rw [coordU_combo, (coord_corner_u h).1] at h1
  rw [coordW_combo, (coord_corner_w h).2.1] at h2
  rw [coordV_combo, coord_corner_v.2.2] at h3
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

variable {n : ℕ} {P : ℤ → ℂ}

/-- The official corner triangle of a periodic sequence. -/
theorem cornerTriangle_polygon (hP : ∀ i, P (i + n) = P i) (i : Fin n) :
    Published2.PlanePolygon.cornerTriangle (polygon n P) i =
      convexHull ℝ {P (i - 1), P i, P (i + 1)} := by
  rw [Published2.PlanePolygon.cornerTriangle, polygon_finRotate_symm hP,
    polygon_finRotate (by simpa using hP 0)]
  rfl

/-- **The triangle at a corner.** It is the official one exactly when the vertex and its two
neighbours do not lie on a line. -/
theorem cornerTriangle_eq_iff (hP : ∀ i, P (i + n) = P i) (i : Fin n) :
    Canon.PlanePolygon.cornerTriangle P i =
        Published2.PlanePolygon.cornerTriangle (polygon n P) i ↔
      ¬ Collinear ℝ {P (i - 1), P i, P (i + 1)} := by
  rw [cornerTriangle_polygon hP, collinear_iff_cross]
  refine ⟨fun h h0 => ?_, fun h => triangle_eq_convexHull h⟩
  have h1 : Bornology.IsBounded (convexHull ℝ {P (i - 1), P i, P (i + 1)}) :=
    isBounded_convexHull.2 (toFinite _).isBounded
  rw [← h] at h1
  refine NormedSpace.unbounded_univ ℝ ℂ (h1.subset fun q _ => ?_)
  simp [Canon.PlanePolygon.cornerTriangle, triangle, coordV, coordU, coordW, h0]

/-- **The inside of a corner triangle.** It is the interior of the official corner triangle. -/
theorem cornerInside_eq (hP : ∀ i, P (i + n) = P i) (i : Fin n) :
    cornerInside P i = interior (Published2.PlanePolygon.cornerTriangle (polygon n P) i) := by
  rw [cornerTriangle_polygon hP, cornerInside, openTriangle_eq_interior]

end Published2.Links.PlanePolygon

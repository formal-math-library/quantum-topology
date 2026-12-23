/-
Levels that are nowhere tangent to a surface of Euclidean three-space.
-/
import Canon.Lemmas.Analysis.Sard
import Canon.Lemmas.Knot.SeifertNormal

/-!
# Levels transverse to a spanning surface

Sard's theorem for a smooth function `h` on a surface `F` of `ℝ³`: almost every level of `h` is
nowhere tangent to `F`.  The surface is covered by countably many flattening charts; in a chart
`φ`, the function `h ∘ φ⁻¹` restricted to the coordinate plane is a smooth function of two
variables, whose critical values form a null set (`Sard.volume_image_setOf_fderiv_eq_zero`); and
at a point where this function is not critical, a straight line of the plane, or a half-line of
the half-plane, gives a curve of `F` along which `h` is not stationary.  The same holds for the
boundary curve of the surface, with the edge of the half-plane in place of the plane.

## Main results

* `Knot.ae_forall_exists_curve_fderiv_ne_zero`: for almost every `a`, at every point of `F` with
  `h = a` some curve of `F` starts with a velocity on which the derivative of `h` does not
  vanish.
* `Knot.ae_forall_exists_curve_fderiv_ne_zero_of_edge`: the same for the boundary curve.
* `Knot.exists_mem_forall_exists_curve`: every non-empty open set of real numbers contains an
  `a` such that the plane `x = a` is tangent neither to the surface nor to its boundary curve.
-/

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Sard's theorem in a chart.**  Let `φ` be a chart of the smooth structure of `ℝ³`, `h` a
smooth real function and `π` a linear map of `ℝ³`, for instance the projection onto a coordinate
plane or line.  The values of `h` at the points `x` of the domain of `φ` whose image is fixed
by `π` and at which the derivative of `h ∘ φ⁻¹` vanishes on the range of `π` form a null set. -/
theorem volume_image_chart_critical_eq_zero
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h)
    (π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    volume (h '' {x | x ∈ φ.source ∧ π (φ x) = φ x ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ h x (fderiv ℝ φ.symm (φ x) (π v)) = 0}) = 0 := by
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have hV : IsOpen (π ⁻¹' φ.target) := φ.open_target.preimage π.continuous
  have hG : ContDiffOn ℝ ∞ (fun y => h (φ.symm (π y))) (π ⁻¹' φ.target) :=
    hh.comp_contDiffOn (hsymm.comp π.contDiff.contDiffOn (mapsTo_preimage _ _))
  refine measure_mono_null ?_ (Sard.volume_image_setOf_fderiv_eq_zero hV hG)
  rintro _ ⟨x, ⟨hx, hπy, hcrit⟩, rfl⟩
  have hy : φ x ∈ φ.target := φ.map_source hx
  refine ⟨φ x, ⟨by rw [mem_preimage, hπy]; exact hy, ?_⟩, by
    change h (φ.symm (π (φ x))) = h x
    rw [hπy, φ.left_inv hx]⟩
  -- the chain rule
  have h1 : HasFDerivAt h (fderiv ℝ h x) (φ.symm (π (φ x))) := by
    rw [hπy, φ.left_inv hx]
    exact (hh.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ x)) (π (φ x)) := by
    rw [hπy]
    exact (differentiableAt_chart_symm hφ hy).hasFDerivAt
  have h3 : HasFDerivAt (fun y => h (φ.symm (π y)))
      ((fderiv ℝ h x).comp ((fderiv ℝ φ.symm (φ x)).comp π)) (φ x) :=
    h1.comp (φ x) (h2.comp (φ x) π.hasFDerivAt)
  rw [h3.fderiv]
  ext v
  exact hcrit v

/-- A curve of a set along which a function is not stationary, from a chart: if the chart `φ`
carries the part of `S` in its domain onto the part of `H` in its range, the ray from `φ x` in
the direction `u` stays in `H`, and the derivative of `h ∘ φ⁻¹` at `φ x` does not vanish on `u`,
then some curve of `S` starts at `x` with a velocity on which the derivative of `h` does not
vanish. -/
theorem exists_curve_fderiv_ne_zero_of_chart {S H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ H) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ φ.source) {u : EuclideanSpace ℝ (Fin 3)} (hu : ∀ s : ℝ, 0 ≤ s → φ x + s • u ∈ H)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hne : fderiv ℝ h x (fderiv ℝ φ.symm (φ x) u) ≠ 0) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ S) ∧ γ 0 = x ∧ HasDerivWithinAt γ w (Ici 0) 0 ∧
        fderiv ℝ h x w ≠ 0 := by
  obtain ⟨γ, δ, hδ, hγS, hγ0, hγ⟩ := exists_curve_of_chart hφ hS hx hu
  refine ⟨γ, _, hγS, hγ0, hγ, ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero hδ.ne' hne

/-- **Sard's theorem on a surface.**  Let `F` be a subset of `ℝ³` that is near each of its points
a smooth surface, with or without boundary, and let `h` be a smooth real function.  Then for
almost every real `a`, the level `h = a` is nowhere tangent to `F`: at every point `x` of `F`
with `h x = a` some curve in `F` starts at `x` with a velocity on which the derivative of `h`
does not vanish. -/
theorem ae_forall_exists_curve_fderiv_ne_zero
    (hF : ∀ p ∈ F, IsSurfaceAt F p ∨ IsSurfaceWithEdgeAt F C p)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∀ᵐ a : ℝ, ∀ x ∈ F, h x = a →
      ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ F) ∧ γ 0 = x ∧ HasDerivWithinAt γ w (Ici 0) 0 ∧
          fderiv ℝ h x w ≠ 0 := by
  -- the projection onto the coordinate plane
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hπ0 : ∀ y : EuclideanSpace ℝ (Fin 3), π y 0 = 0 := fun y => by simp [π]
  have hπ : ∀ y : EuclideanSpace ℝ (Fin 3), y 0 = 0 → π y = y := fun y hy => by
    ext i
    simp [π, hy]
  -- a flattening chart at every point of `F`
  have hchart : ∀ p ∈ F,
      ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ∧ p ∈ φ.source ∧
          (φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} ∨
            φ '' (φ.source ∩ F) =
              φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}) := by
    intro p hp
    rcases hF p hp with ⟨φ, hφ, hpφ, hφF⟩ | ⟨φ, hφ, hpφ, hφF, -⟩
    · exact ⟨φ, hφ, hpφ, Or.inl hφF⟩
    · exact ⟨φ, hφ, hpφ, Or.inr hφF⟩
  have : Nonempty (OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
    ⟨OpenPartialHomeomorph.refl _⟩
  choose! Φ hΦ hpΦ hΦF using hchart
  obtain ⟨t, htF, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun z => (Φ z).source) (s := F)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((Φ z).open_source.mem_nhds (hpΦ z hz))
  rw [ae_iff]
  have hnull : volume (⋃ z ∈ t, h '' {x | x ∈ (Φ z).source ∧ π (Φ z x) = Φ z x ∧
      ∀ v : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ h x (fderiv ℝ (Φ z).symm (Φ z x) (π v)) = 0}) = 0 :=
    (measure_biUnion_null_iff ht).2 fun z hz =>
      volume_image_chart_critical_eq_zero (hΦ z (htF hz)) hh π
  refine measure_mono_null (fun a ha => ?_) hnull
  by_contra hcon
  refine ha fun x hxF hxa => ?_
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hxF)
  have hzF : z ∈ F := htF hzt
  set φ := Φ z with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := hΦ z hzF
  -- the image of `x` lies in the coordinate plane
  have hx0 : φ x 0 = 0 := by
    rcases hΦF z hzF with hE | hE
    · exact chart_mem_of_mem hE hxz hxF
    · exact (chart_mem_of_mem hE hxz hxF).1
  -- a direction of the plane along which `h ∘ φ⁻¹` is not stationary
  obtain ⟨v, hv0, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 ∧
      fderiv ℝ h x (fderiv ℝ φ.symm (φ x) v) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hcon (mem_iUnion₂.2 ⟨z, hzt, x, ⟨hxz, hπ _ hx0, fun v => hnone (π v) (hπ0 v)⟩, hxa⟩)
  -- a curve of `F` in this direction or in the opposite one
  rcases hΦF z hzF with hE | hE
  · refine exists_curve_fderiv_ne_zero_of_chart hφ hE hxz (fun s _ => ?_) hv
    change (φ x + s • v) 0 = 0
    simp [hx0, hv0]
  · have hx1 : 0 ≤ φ x 1 := (chart_mem_of_mem hE hxz hxF).2
    rcases le_total 0 (v 1) with hv1 | hv1
    · refine exists_curve_fderiv_ne_zero_of_chart hφ hE hxz (fun s hs => ⟨?_, ?_⟩) hv
      · simp [hx0, hv0]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg hx1 (mul_nonneg hs hv1)
    · refine exists_curve_fderiv_ne_zero_of_chart hφ hE hxz (u := -v)
        (fun s hs => ⟨?_, ?_⟩) ?_
      · simp [hx0, hv0]
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        exact add_nonneg hx1 (mul_nonneg hs (neg_nonneg.2 hv1))
      · rw [map_neg, map_neg]
        exact neg_ne_zero.2 hv

/-- **Sard's theorem on the boundary curve of a surface.**  Let `C` be the boundary curve of a
smooth surface `F` of `ℝ³` and `h` a smooth real function.  Then for almost every real `a`, the
level `h = a` is nowhere tangent to `C`: at every point `x` of `C` with `h x = a` some curve in
`C` starts at `x` with a velocity on which the derivative of `h` does not vanish. -/
theorem ae_forall_exists_curve_fderiv_ne_zero_of_edge
    (hC : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∀ᵐ a : ℝ, ∀ x ∈ C, h x = a →
      ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ C) ∧ γ 0 = x ∧ HasDerivWithinAt γ w (Ici 0) 0 ∧
          fderiv ℝ h x w ≠ 0 := by
  -- the projection onto the third coordinate line
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hπ0 : ∀ y : EuclideanSpace ℝ (Fin 3), π y 0 = 0 ∧ π y 1 = 0 := fun y => by simp [π]
  have hπ : ∀ y : EuclideanSpace ℝ (Fin 3), y 0 = 0 → y 1 = 0 → π y = y := fun y hy0 hy1 => by
    ext i
    fin_cases i <;> simp [π, hy0, hy1]
  have : Nonempty (OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
    ⟨OpenPartialHomeomorph.refl _⟩
  choose! Φ hΦ hpΦ _ hΦC using hC
  obtain ⟨t, htC, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun z => (Φ z).source) (s := C)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((Φ z).open_source.mem_nhds (hpΦ z hz))
  rw [ae_iff]
  have hnull : volume (⋃ z ∈ t, h '' {x | x ∈ (Φ z).source ∧ π (Φ z x) = Φ z x ∧
      ∀ v : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ h x (fderiv ℝ (Φ z).symm (Φ z x) (π v)) = 0}) = 0 :=
    (measure_biUnion_null_iff ht).2 fun z hz =>
      volume_image_chart_critical_eq_zero (hΦ z (htC hz)) hh π
  refine measure_mono_null (fun a ha => ?_) hnull
  by_contra hcon
  refine ha fun x hxC hxa => ?_
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hxC)
  have hzC : z ∈ C := htC hzt
  set φ := Φ z with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := hΦ z hzC
  have hE : φ '' (φ.source ∩ C) =
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := hΦC z hzC
  -- the image of `x` lies on the coordinate line
  have hx01 : φ x 0 = 0 ∧ φ x 1 = 0 := chart_mem_of_mem hE hxz hxC
  -- `h ∘ φ⁻¹` is not stationary along the line
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ h x (fderiv ℝ φ.symm (φ x) (π v)) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hcon (mem_iUnion₂.2 ⟨z, hzt, x, ⟨hxz, hπ _ hx01.1 hx01.2, hnone⟩, hxa⟩)
  refine exists_curve_fderiv_ne_zero_of_chart hφ hE hxz (fun s _ => ⟨?_, ?_⟩) hv
  · simp [hx01.1, (hπ0 v).1]
  · simp [hx01.2, (hπ0 v).2]

/-- **A level transverse to a surface and to its boundary curve.**  Let `F` be a subset of `ℝ³`
that is a smooth surface near each of its points off `C` and a smooth surface with boundary
curve `C` near each point of `C`.  Every non-empty open set of real numbers contains a number
`a` such that the plane `x = a` is tangent neither to `F` nor to `C`: at each point of `F` on
the plane some curve of `F` starts with a velocity whose first coordinate is not zero, and at
each point of `C` on the plane some curve of `C` does. -/
theorem exists_mem_forall_exists_curve (hF : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hC : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ a ∈ s,
      (∀ p ∈ F, p 0 = a →
        ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
          (∀ s, 0 ≤ s → γ s ∈ F) ∧ γ 0 = p ∧ HasDerivWithinAt γ w (Ici 0) 0 ∧ w 0 ≠ 0) ∧
      ∀ p ∈ C, p 0 = a →
        ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
          (∀ s, 0 ≤ s → γ s ∈ C) ∧ γ 0 = p ∧ HasDerivWithinAt γ w (Ici 0) 0 ∧ w 0 ≠ 0 := by
  have hF' : ∀ p ∈ F, IsSurfaceAt F p ∨ IsSurfaceWithEdgeAt F C p := by
    intro p hp
    by_cases hpC : p ∈ C
    · exact Or.inr (hC p hpC)
    · exact Or.inl (hF p ⟨hp, hpC⟩)
  have hproj : ContDiff ℝ ∞
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff _
  obtain ⟨a, has, ha⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hs.measure_pos volume hne).ne' (ae_restrict_of_ae
      ((ae_forall_exists_curve_fderiv_ne_zero hF' hproj).and
        (ae_forall_exists_curve_fderiv_ne_zero_of_edge hC hproj)))
  refine ⟨a, has, fun p hp hpa => ?_, fun p hp hpa => ?_⟩
  · obtain ⟨γ, w, hγ, hγ0, hγw, hw⟩ := ha.1 p hp hpa
    exact ⟨γ, w, hγ, hγ0, hγw, by rwa [ContinuousLinearMap.fderiv] at hw⟩
  · obtain ⟨γ, w, hγ, hγ0, hγw, hw⟩ := ha.2 p hp hpa
    exact ⟨γ, w, hγ, hγ0, hγw, by rwa [ContinuousLinearMap.fderiv] at hw⟩

end Knot

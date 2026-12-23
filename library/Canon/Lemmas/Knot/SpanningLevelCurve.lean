/-
The cut of a smooth surface of `ℝ³` by a plane `x = c` that is not tangent to it.
-/
import Canon.Lemmas.Knot.LevelPlane
import Canon.Lemmas.Knot.ChartNormalChange
import Canon.Lemmas.Jordan.PlaneCurve

/-!
# The level curve of a surface at a transverse point

A smooth surface of `ℝ³` is cut by the planes `x = c`.  At a point off the edge where the plane
is not tangent to the surface, that is where some curve of the surface crosses the plane with
non-zero speed, the cut is a smooth regular curve of the plane: it is the zero set of the first
coordinate of a flattening chart, restricted to the plane, and the differential of this function
does not vanish at the point.

## Main results

* `Knot.hasFDerivAt_levelPoint`: the parametrisation of a plane `x = c` by the complex line has
  the linear parametrisation of the plane `x = 0` as derivative.
* `Knot.isCurveAt_level`: the cut of a surface by a plane `x = c` is a smooth regular plane
  curve near every point off the edge at which the plane is not tangent.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- The point of the plane `x = c` with complex coordinate `z` is the point `(c, 0, 0)` moved by
the point of the plane `x = 0` with the same coordinate. -/
theorem levelPoint_eq_single_add (c : ℝ) (z : ℂ) :
    levelPoint c z = EuclideanSpace.single (0 : Fin 3) c + complexPlaneInclL z := by
  rw [complexPlaneInclL_apply]
  ext i
  fin_cases i <;> simp [levelPoint, complexPlaneIncl]

/-- The parametrisation of the plane `x = c` by the complex line has the linear parametrisation
of the plane `x = 0` as derivative. -/
theorem hasFDerivAt_levelPoint (c : ℝ) (z : ℂ) :
    HasFDerivAt (levelPoint c) complexPlaneInclL z := by
  have h : levelPoint c = fun ζ => EuclideanSpace.single (0 : Fin 3) c + complexPlaneInclL ζ :=
    funext (levelPoint_eq_single_add c)
  rw [h]
  exact complexPlaneInclL.hasFDerivAt.const_add _

/-- A vector of `ℝ³` is the sum of its component along the first axis and of the vector of the
plane `x = 0` with the same last two coordinates. -/
theorem eq_smul_single_add_complexPlaneInclL (v : EuclideanSpace ℝ (Fin 3)) :
    v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      complexPlaneInclL (complexPlaneProj v) := by
  rw [complexPlaneInclL_apply]
  ext i
  fin_cases i <;> simp [complexPlaneIncl, complexPlaneProj]

/-- **The level curve of a surface.**  Let `F` be a smooth surface without boundary near its
point `p` of the plane `x = c`, and let some curve of `F` that starts at `p` have a velocity
whose first coordinate is not zero, so that the plane is not tangent to `F` at `p`.  Then near
the complex coordinate of `p` the cut of `F` by the plane, read in the complex coordinate of the
plane, is a smooth regular curve: the zero set of a smooth real function whose differential does
not vanish at that point. -/
theorem isCurveAt_level {F : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ} {z : ℂ}
    (hs : IsSurfaceAt F (levelPoint c z)) (hz : levelPoint c z ∈ F)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : IsVelocityIn F (levelPoint c z) w) (hw0 : w 0 ≠ 0) :
    PlaneCurve.IsCurveAt (levelPoint c ⁻¹' F) z := by
  obtain ⟨φ, hφ, hp, hF⟩ := hs
  refine ⟨levelPoint c ⁻¹' φ.source, fun ζ => φ (levelPoint c ζ) 0,
    φ.open_source.preimage (continuous_levelPoint c), hp, ?_, ?_, ?_⟩
  · -- the function is smooth on the part of the plane in the domain of the chart
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rw [contMDiffOn_iff_contDiffOn] at h
    have h1 : ContDiffOn ℝ ∞ (fun ζ => φ (levelPoint c ζ)) (levelPoint c ⁻¹' φ.source) :=
      h.comp (contDiff_levelPoint c).contDiffOn fun ζ hζ => hζ
    exact (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn h1
  · -- its differential is the first coordinate of the derivative of the chart on the plane
    have hd : HasFDerivAt (fun ζ => φ (levelPoint c ζ) 0)
        (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ φ (levelPoint c z))).comp complexPlaneInclL) z :=
      (hasFDerivAt_chart_zero hφ hp).comp z (hasFDerivAt_levelPoint c z)
    rw [hd.fderiv]
    intro h0
    have hincl : ∀ ζ : ℂ, fderiv ℝ φ (levelPoint c z) (complexPlaneInclL ζ) 0 = 0 := fun ζ =>
      congrArg (fun T : ℂ →L[ℝ] ℝ => T ζ) h0
    -- the velocity `w` is killed too, and it has a component along the first axis
    have hw' : fderiv ℝ φ (levelPoint c z) w 0 = 0 :=
      (isVelocityIn_iff_of_isSurfaceChart hφ hF hp hz).1 hw
    have he0 : fderiv ℝ φ (levelPoint c z) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 := by
      rw [eq_smul_single_add_complexPlaneInclL w, map_add, map_smul, PiLp.add_apply,
        PiLp.smul_apply, hincl, add_zero, smul_eq_mul] at hw'
      exact (mul_eq_zero.1 hw').resolve_left hw0
    -- so the first coordinate of the derivative of the chart vanishes, which is absurd
    have hall : ∀ v : EuclideanSpace ℝ (Fin 3), fderiv ℝ φ (levelPoint c z) v 0 = 0 := fun v => by
      rw [eq_smul_single_add_complexPlaneInclL v, map_add, map_smul, PiLp.add_apply,
        PiLp.smul_apply, hincl, he0, add_zero, smul_zero]
    have h1 := hall (fderiv ℝ φ.symm (φ (levelPoint c z))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    rw [fderiv_chart_comp_symm hφ hp] at h1
    simp at h1
  · -- in the domain of the chart the surface is the zero set of the first coordinate
    ext ζ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨hζF, hζ⟩
      exact ⟨chart_mem_of_mem hF hζ hζF, hζ⟩
    · rintro ⟨hζ0, hζ⟩
      have h1 : φ (levelPoint c ζ) ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
        ⟨φ.map_source hζ, hζ0⟩
      rw [← hF] at h1
      obtain ⟨q, ⟨hq, hqF⟩, hqe⟩ := h1
      have hqz : q = levelPoint c ζ := φ.injOn hq hζ hqe
      exact ⟨hqz ▸ hqF, hζ⟩

end Knot

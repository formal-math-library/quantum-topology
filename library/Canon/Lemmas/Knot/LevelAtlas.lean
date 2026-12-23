/-
The atlas of a level surface over a knot.
-/
import Canon.Lemmas.Knot.LevelSurface
import Canon.Lemmas.Manifold.HalfPlaneAtlas

/-!
# The atlas of a level surface

A level surface over a knot (`Knot.IsLevelSurface`) is flattened onto a half-plane by charts of
`ℝ³ × ℝ`, so it is a smooth surface with boundary
(`Manifold.exists_chartedSpace_of_halfPlaneChart`).  Its boundary is its part at the height
`1`: a chart that carries the heights at most `1` onto a half-space carries the height `1` onto
the edge of the half-space (`Knot.IsLevelChart.apply_zero_eq`, `Knot.IsLevelChart.snd_symm_eq`).

## Main results

* `Knot.IsLevelSurface.exists_chartedSpace`: a level surface is a smooth surface with boundary,
  a smooth domain of `ℝ³ × ℝ`, and its boundary is its part at the height `1`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

/-- The inclusion of the plane into `ℝ⁴` as the plane `y₂ = y₃ = 0`: the point `(u₀, u₁)` goes to
`(u₀, u₁, 0, 0)`. -/
noncomputable def flatPlaneIncl : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))

/-- The projection of `ℝ⁴` onto the plane of the first two coordinates: the point
`(y₀, y₁, y₂, y₃)` goes to `(y₀, y₁)`. -/
noncomputable def flatPlaneProj : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The projection is a retraction onto the included plane. -/
theorem flatPlaneProj_flatPlaneIncl (u : EuclideanSpace ℝ (Fin 2)) :
    flatPlaneProj (flatPlaneIncl u) = u := by
  ext i
  fin_cases i <;> simp [flatPlaneProj, flatPlaneIncl]

/-- The first coordinate of the projection. -/
theorem flatPlaneProj_apply_zero (y : EuclideanSpace ℝ (Fin 4)) : flatPlaneProj y 0 = y 0 := by
  simp [flatPlaneProj]

/-- The included plane is the plane `y₂ = y₃ = 0`. -/
theorem flatPlaneIncl_flatPlaneProj_eq_iff (y : EuclideanSpace ℝ (Fin 4)) :
    flatPlaneIncl (flatPlaneProj y) = y ↔ y 2 = 0 ∧ y 3 = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h
    have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) h
    simp [flatPlaneProj, flatPlaneIncl] at h2 h3
    exact ⟨h2.symm, h3.symm⟩
  · rintro ⟨h2, h3⟩
    ext i
    fin_cases i <;> simp [flatPlaneProj, flatPlaneIncl, h2, h3]

variable {F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Every point of a level surface has a chart of `ℝ³ × ℝ` that flattens the surface onto a
half-plane and sends the point to the edge of the half-plane exactly when its height is `1`. -/
theorem IsLevelSurface.exists_halfPlaneChart (hF : IsLevelSurface F k) (x : F) :
    ∃ d : Manifold.HalfPlaneChart flatPlaneIncl flatPlaneProj F x,
      (flatPlaneProj (d.toFlat x) 0 = 0 ↔
        (x : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ {z : EuclideanSpace ℝ (Fin 3) × ℝ | z.2 = 1}) := by
  obtain ⟨φ, hφ, hx⟩ := hF.chart x x.2
  refine ⟨⟨φ, hx, hφ.contDiffOn, hφ.contDiffOn_symm, flatPlaneProj_flatPlaneIncl, ?_⟩, ?_⟩
  · rw [hφ.image_inter]
    congr 1
    ext y
    change (0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0) ↔
      (flatPlaneIncl (flatPlaneProj y) = y ∧ 0 ≤ flatPlaneProj y 0)
    rw [flatPlaneIncl_flatPlaneProj_eq_iff, flatPlaneProj_apply_zero]
    tauto
  · rw [flatPlaneProj_apply_zero]
    refine ⟨fun h0 => ?_, fun h1 => hφ.apply_zero_eq hx h1⟩
    have h1 := hφ.snd_symm_eq (φ.map_source hx) h0
    rwa [φ.left_inv hx] at h1

/-- **A level surface is a smooth surface with boundary.**  A level surface `F` over a knot
carries an atlas modelled on the half-plane for which it is a smooth surface with boundary, the
inclusion into `ℝ³ × ℝ` realises it as a smooth domain and has injective differential at every
point, and the boundary is the part of `F` at the height `1`. -/
theorem IsLevelSurface.exists_chartedSpace (hF : IsLevelSurface F k) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) F,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ F ∧
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3) × ℝ) ∧
      (∀ x : F, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3) × ℝ) x)) ∧
      (𝓡∂ 2).boundary F =
        Subtype.val ⁻¹' {z : EuclideanSpace ℝ (Fin 3) × ℝ | z.2 = 1} :=
  Manifold.exists_chartedSpace_of_halfPlaneChart hF.exists_halfPlaneChart

end Knot

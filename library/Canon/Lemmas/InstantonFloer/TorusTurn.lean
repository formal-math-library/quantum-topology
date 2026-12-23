/-
Vector fields of the cylinder over the flat three-torus that turn with the level.
-/
import Canon.Lemmas.InstantonFloer.TorusKink

/-!
# Vertical vector fields that turn with the level

On the cylinder `[0, 1] × ℝ³ / ℤ³` a smooth map `w : ℝ → ℝ³` gives the vector field that is
`(0, w t)` at the points of level `t`; it is smooth.  The map `turn` goes from the second
coordinate vector of `ℝ³` at the time `0` through the first coordinate vector at the time
`1 / 2` back to the second at the time `1` and never vanishes: the vector field of `turn` along
a vertical arc is nowhere zero, but at the middle level it is tangent to the product of the
segment with the coordinate circle in the first direction.

* `InstantonFloer.TorusAxis.contMDiff_vertical_comp`: smoothness of the field of `w`.
* `InstantonFloer.TorusAxis.turn`, with `turn_zero`, `turn_one`, `turn_half`, `turn_ne_zero`.
* `InstantonFloer.TorusAxis.exists_ray_cylinder`: the vertical vector of the first coordinate
  vector is a velocity of a curve in the product of the segment with the coordinate circle.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open InstantonFloer.OrientedCylinder

/-- The vector field of the cylinder over the flat three-torus that is `(0, w t)` at the points
of level `t`, in every preferred chart, is smooth when `w` is. -/
theorem contMDiff_vertical_comp {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hw : ContDiff ℝ ∞ w) :
    ContMDiff (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun p : Space 3 (FlatTorus 3) => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (3 + 1))) p
        (vertical (w ((toProd p).1 : ℝ)) p) :
          TangentBundle (𝓡∂ (3 + 1)) (Space 3 (FlatTorus 3)))) := by
  intro p₀
  rw [Bundle.contMDiffAt_section]
  have hev : (fun p : Space 3 (FlatTorus 3) =>
      (trivializationAt (EuclideanSpace ℝ (Fin (3 + 1))) (TangentSpace (𝓡∂ (3 + 1))) p₀
        (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (3 + 1))) p
          (vertical (w ((toProd p).1 : ℝ)) p))).2)
        =ᶠ[𝓝 p₀] fun p => modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
          w ((toProd p).1 : ℝ)) := by
    have hs : (extChartAt (𝓡∂ (3 + 1)) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    filter_upwards [hs] with p hp
    have hp' := (mem_extChartAt_source_iff p₀ p).1 hp
    have hp2 := hp'
    rw [extChartAt_prod] at hp2
    have h := tangentCoordChange_eq p p₀ p ⟨mem_extChartAt_source _, hp'⟩
    rw [tangentCoordChange_prod ⟨mem_extChartAt_source _, hp2.1⟩
      ⟨mem_extChartAt_source _, hp2.2⟩,
      FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source _) hp2.2] at h
    rw [TangentBundle.trivializationAt_apply]
    change tangentCoordChange (𝓡∂ (3 + 1)) p p₀ p
      (modelEquiv 3 (0, w ((toProd p).1 : ℝ))) = _
    rw [h]
    simp
  have hsm : ContMDiff (𝓡∂ (3 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 + 1))) ∞
      (fun p : Space 3 (FlatTorus 3) => modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
        w ((toProd p).1 : ℝ))) :=
    ((modelEquiv 3).contDiff.comp (contDiff_const.prodMk hw)).comp_contMDiff contMDiff_level
  exact hsm.contMDiffAt.congr_of_eventuallyEq hev

/-! ### A vector that turns into the first direction and back -/

/-- The vector of `ℝ³` that goes from the second coordinate vector at the time `0` along a
segment to the first coordinate vector at the time `1 / 2`, and back at the time `1`. -/
def turn (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (4 * r * (1 - r)) • EuclideanSpace.single 0 1 +
    (1 - 4 * r * (1 - r)) • EuclideanSpace.single 1 1

/-- The turning vector depends smoothly on the time. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  unfold turn
  fun_prop

/-- The turning vector starts at the second coordinate vector. -/
theorem turn_zero : turn 0 = EuclideanSpace.single 1 1 := by
  simp [turn]

/-- The turning vector ends at the second coordinate vector. -/
theorem turn_one : turn 1 = EuclideanSpace.single 1 1 := by
  simp [turn]

/-- At half time the turning vector is the first coordinate vector. -/
theorem turn_half : turn (1 / 2) = EuclideanSpace.single 0 1 := by
  unfold turn
  norm_num

/-- The turning vector never vanishes: its first two components add up to `1`. -/
theorem turn_ne_zero (r : ℝ) : turn r ≠ 0 := fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [turn] at h0 h1
  rcases h0 with h0 | h0 <;> nlinarith

/-- In the cylinder over the flat three-torus, at every point `(t, a)`, the vertical vector of
the first coordinate vector is the one-sided velocity of a curve that starts at the point and
runs in the product of the segment with the coordinate circle through `a` in the first
direction. -/
theorem exists_ray_cylinder (a : EuclideanSpace ℝ (Fin 3)) (t : Icc (0 : ℝ) 1) :
    ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = ofProd (t, FlatTorus.proj a) ∧
      γ '' Ici 0 ⊆ cylinderOver (range (circle 0 a)) ∧
      HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))) := by
  obtain ⟨γ, h0, hγ, hd⟩ := exists_ray 0 a
  refine ⟨fun s => (ofProd (t, γ s) : Space 3 (FlatTorus 3)),
    congrArg (fun y => (ofProd (t, y) : Space 3 (FlatTorus 3))) h0, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hγ ⟨s, hs, rfl⟩
  · have hsl := hasMFDerivAt_slice (m := 3) t (γ 0)
    have hcomp := hsl.comp_hasMFDerivWithinAt 0 hd
    have hL : ((modelEquiv 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) :=
      ContinuousLinearMap.ext_ring (by simp)
    exact hcomp.congr_mfderiv hL

end InstantonFloer.TorusAxis

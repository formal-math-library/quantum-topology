/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.Tangle.Category

/-!
# Rescaling a tangle in the direction of the viewer

The linear map `(x, y, z) ↦ (x, c y, z)` of `ℝ³` with `0 < |c| ≤ 1` carries a tangle in the box
to a tangle in the box with the same projection to the `(x, z)`-plane. For `c > 0` the order of
the points over a point of the plane is kept, for `c < 0` it is reversed (the mirror image in
the plane `y = 0`).

## Main definitions

* `Tangle.yScale`: the linear map `(x, y, z) ↦ (x, c y, z)`.
* `Tangle.scaleY`: the image of a tangle under `yScale c`.
-/

open Function Set
open scoped ContDiff

namespace Tangle

variable {X : TangleSkeleton}

/-- The linear map `(x, y, z) ↦ (x, c y, z)` of `ℝ³`. -/
noncomputable def yScale (c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
    (c - 1) • (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- The map `yScale c` sends the point `(x, y, z)` of `ℝ³` to `(x, c y, z)`. -/
theorem yScale_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    yScale c p = !₂[p 0, c * p 1, p 2] := by
  ext i
  fin_cases i <;> simp [yScale]
  ring

/-- The map `yScale c` does not change the first coordinate of a point. -/
theorem yScale_apply_zero (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : yScale c p 0 = p 0 := by
  rw [yScale_apply]; rfl

/-- The map `yScale c` multiplies the second coordinate of a point by `c`. -/
theorem yScale_apply_one (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : yScale c p 1 = c * p 1 := by
  rw [yScale_apply]; rfl

/-- The map `yScale c` does not change the third coordinate of a point. -/
theorem yScale_apply_two (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : yScale c p 2 = p 2 := by
  rw [yScale_apply]; rfl

/-- The map `yScale c` is injective for `c ≠ 0`. -/
theorem yScale_injective {c : ℝ} (hc : c ≠ 0) : Injective (yScale c) := by
  intro p q h
  ext i
  fin_cases i
  · have := congrArg (· 0) h
    simp only [yScale_apply_zero] at this
    exact this
  · have := congrArg (· 1) h
    simp only [yScale_apply_one] at this
    exact mul_left_cancel₀ hc this
  · have := congrArg (· 2) h
    simp only [yScale_apply_two] at this
    exact this

/-- For `|c| ≤ 1` the map `yScale c` sends the interior of a tangle box into itself. -/
theorem yScale_mem_tangleBoxInterior {c : ℝ} (hc1 : |c| ≤ 1) {w h : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ tangleBoxInterior w h) : yScale c p ∈ tangleBoxInterior w h := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine ⟨by rwa [yScale_apply_zero], ?_, by rwa [yScale_apply_two]⟩
  rw [yScale_apply_one]
  have hlt : |c * p 1| < 1 := by
    rw [abs_mul]
    have hp1 : |p 1| < 1 := abs_lt.2 h1
    nlinarith [abs_nonneg c, abs_nonneg (p 1)]
  exact abs_lt.1 hlt

/-- The derivative of a curve composed with `yScale c`. -/
theorem deriv_yScale_comp (c : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun t => yScale c (f t)) s = yScale c (deriv f s) :=
  ((yScale c).hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv

/-- The image of a tangle under `(x, y, z) ↦ (x, c y, z)`, for `0 < |c| ≤ 1`. -/
noncomputable def scaleY (T : Tangle X) (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1) : Tangle X where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  circ := fun i z => yScale c (T.circ i z)
  arc := fun j s => yScale c (T.arc j s)
  circ_contDiff := fun i => (yScale c).contDiff.comp (T.circ_contDiff i)
  arc_contDiff := fun j => (yScale c).contDiff.comp (T.arc_contDiff j)
  circ_deriv_ne_zero := fun i t h => by
    have hd : DifferentiableAt ℝ (fun t => T.circ i (Circle.exp t)) t :=
      ((T.circ_contDiff i).differentiable (by simp)).differentiableAt
    rw [deriv_yScale_comp c hd] at h
    exact T.circ_deriv_ne_zero i t (yScale_injective hc (by rw [h, map_zero]))
  arc_deriv_ne_zero := fun j s hs h => by
    have hd : DifferentiableAt ℝ (T.arc j) s :=
      ((T.arc_contDiff j).differentiable (by simp)).differentiableAt
    rw [deriv_yScale_comp c hd] at h
    exact T.arc_deriv_ne_zero j s hs (yScale_injective hc (by rw [h, map_zero]))
  injective := by
    intro p q h
    apply T.injective
    rcases p with p | p <;> rcases q with q | q <;> exact yScale_injective hc h
  topX := T.topX
  bottomX := T.bottomX
  topX_strictMono := T.topX_strictMono
  bottomX_strictMono := T.bottomX_strictMono
  topX_mem := T.topX_mem
  bottomX_mem := T.bottomX_mem
  arc_end := fun j b => by
    rw [T.arc_end j b]
    rcases X.ends (j, b) with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, yScale_apply] <;>
      ext i <;> fin_cases i <;> simp
  circ_mem := fun i z => yScale_mem_tangleBoxInterior hc1 (T.circ_mem i z)
  arc_mem := fun j s hs => yScale_mem_tangleBoxInterior hc1 (T.arc_mem j s hs)

variable (T : Tangle X) (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1)

/-- A point of the rescaled tangle `T.scaleY c hc hc1` is the image under `yScale c` of the
corresponding point of `T`. -/
theorem scaleY_toFun (p : X.Point) : (T.scaleY c hc hc1).toFun p = yScale c (T.toFun p) := by
  rcases p with p | p <;> rfl

/-- Rescaling in the direction of the viewer does not change the projection. -/
theorem scaleY_projection (p : X.Point) :
    (T.scaleY c hc hc1).projection p = T.projection p := by
  simp only [projection, scaleY_toFun, yScale_apply_zero, yScale_apply_two]

/-- The second coordinate of a point of the rescaled tangle `T.scaleY c hc hc1` is `c` times that of
the corresponding point of `T`. -/
theorem scaleY_toFun_one (p : X.Point) :
    (T.scaleY c hc hc1).toFun p 1 = c * T.toFun p 1 := by
  rw [scaleY_toFun, yScale_apply_one]

/-- The rescaled tangle `T.scaleY c hc hc1` has the height of `T`. -/
theorem scaleY_height : (T.scaleY c hc hc1).height = T.height := rfl

/-- The velocity of the rescaled tangle at a point of an arc. -/
theorem scaleY_velocity_inr (j : Fin X.arcs) (s : unitInterval) :
    (T.scaleY c hc hc1).velocity (.inr (j, s)) = yScale c (T.velocity (.inr (j, s))) :=
  deriv_yScale_comp c ((T.arc_contDiff j).differentiable (by simp)).differentiableAt

/-- The velocity of an arc of the rescaled tangle. -/
theorem deriv_scaleY_arc (j : Fin X.arcs) (s : ℝ) :
    deriv ((T.scaleY c hc hc1).arc j) s = yScale c (deriv (T.arc j) s) :=
  deriv_yScale_comp c ((T.arc_contDiff j).differentiable (by simp)).differentiableAt

end Tangle

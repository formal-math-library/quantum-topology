/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.CliffordChart

/-!
# The Clifford torus, its chart and its two solid tori

The Clifford chart with both signs positive is an open embedding of `ℝ³` into the unit sphere of
`ℝ⁴`. On the plane `z = 0` it is the standard parametrisation of the Clifford torus by
`Circle × Circle`, read in the tangents of the half angles. The two solid tori are homeomorphic
to `Circle × D²` through the directions of the second and of the first pair of coordinates.

## Main definitions and results

* `Manifold3.cliffordLowerSide`, `Manifold3.cliffordUpperSide`: the two solid tori.
* `Manifold3.cliffordTorusMap`, `Manifold3.cliffordTorusHomeomorph`: the torus.
-/

open Metric Topology

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3

/-- The squared norm of the first pair of coordinates. -/
def cliffordNormFst (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The squared norm of the second pair of coordinates. -/
def cliffordNormSnd (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 2 ^ 2 + x 3 ^ 2

/-- The inverse of the Clifford chart on its range. -/
noncomputable def cliffordChartInv (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(x : EuclideanSpace ℝ (Fin 4)) 1 /
      (√(cliffordNormFst x) + (x : EuclideanSpace ℝ (Fin 4)) 0),
    (x : EuclideanSpace ℝ (Fin 4)) 3 /
      (√(cliffordNormSnd x) + (x : EuclideanSpace ℝ (Fin 4)) 2),
    (cliffordNormFst x - cliffordNormSnd x) /
      (2 * (√(cliffordNormFst x) * √(cliffordNormSnd x)))]

/-! ### The torus -/

/-- The solid torus where the first pair of coordinates is dominated by the second. -/
@[reducible] def cliffordLowerSide : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The solid torus where the second pair of coordinates is dominated by the first. -/
@[reducible] def cliffordUpperSide : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The point `(p, q) / √2` of the Clifford torus. -/
noncomputable def cliffordTorusMap :
    C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun p => ⟨!₂[(p.1 : ℂ).re / √2, (p.1 : ℂ).im / √2, (p.2 : ℂ).re / √2, (p.2 : ℂ).im / √2],
      mem_sphere_zero_iff_norm.2 (norm_clifford_point p.1 p.2)⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop⟩

end FurtherProofs.RationalSurgery.Manifold3

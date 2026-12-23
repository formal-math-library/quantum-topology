/-
Loops along the axes of the flat torus.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop

/-!
# Loops along the axes of the flat torus

For each axis `a` the loops `τ ↦ proj (τ / 2π • e_a + 2 y₀ • e_{a+1} + 2 y₁ • e_{a+2})` form an
immersed family over the plane whose pull-back of a form is `1 / 2π` times its `a`-th component.
Every point of the torus lies on such a loop, and shifting the time gives the loop based at it.

## Main definitions

* `GaugeAnalysis.TorusTrajectory.axisPoint a`: the point of `ℝ³` with given coordinates along `a`.
* `GaugeAnalysis.TorusTrajectory.axisLoopMap a`: the loops.

## Main results

* `GaugeAnalysis.TorusTrajectory.loopPullback_axisLoopMap`: the pull-back of a form.
-/

open scoped Manifold ContDiff Quaternion
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)
open InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The point with coordinate `x` along the axis `a` and `y` across it, scaled by two. -/
def axisPoint (a : Fin 3) :
    ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).smulRight (EuclideanSpace.single a 1) +
    ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).smulRight
        (EuclideanSpace.single (a + 1) 1) +
    ((2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).smulRight
        (EuclideanSpace.single (a + 2) 1)

/-- The coordinates of the point. -/
theorem axisPoint_apply (a : Fin 3) (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    axisPoint a (x, y) a = x ∧ axisPoint a (x, y) (a + 1) = 2 * y 0 ∧
      axisPoint a (x, y) (a + 2) = 2 * y 1 := by
  fin_cases a <;> simp [axisPoint]

/-- The map is injective. -/
theorem injective_axisPoint (a : Fin 3) : Function.Injective (axisPoint a) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨h0, h1, h2⟩ := axisPoint_apply a x y
  obtain ⟨h0', h1', h2'⟩ := axisPoint_apply a x' y'
  refine Prod.ext (by rw [← h0, h, h0']) (PiLp.ext fun i => ?_)
  fin_cases i
  · show y 0 = y' 0
    linarith [(congrArg (fun v => v (a + 1)) h : axisPoint a (x, y) (a + 1) = _)]
  · show y 1 = y' 1
    linarith [(congrArg (fun v => v (a + 2)) h : axisPoint a (x, y) (a + 2) = _)]

/-- The loops along the axis `a`. -/
def axisLoopMap (a : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : FlatTorus 3 :=
  proj (axisPoint a (p.1 / (2 * Real.pi), p.2))

/-- The loops are smooth. -/
theorem contMDiff_axisLoopMap (a : Fin 3) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (axisLoopMap a) :=
  (Manifold.FlatTorus.contMDiff_proj ∞).comp
    ((axisPoint a).contDiff.comp (by fun_prop : ContDiff ℝ ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1 / (2 * Real.pi), p.2))).contMDiff

/-- A period along the axis is a step of the lattice. -/
theorem axisPoint_add_one (a : Fin 3) (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    axisPoint a (x + 1, y) = axisPoint a (x, y) + EuclideanSpace.single a (1 : ℝ) := by
  ext i
  fin_cases a <;> fin_cases i <;> simp [axisPoint]

/-- The loops are closed. -/
theorem periodic_axisLoopMap (a : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun τ => axisLoopMap a (τ, y)) (2 * Real.pi) := fun τ => by
  simp only [axisLoopMap]
  rw [add_div, div_self (by positivity), axisPoint_add_one, Manifold.FlatTorus.proj_add_single_one]

/-- The differential of the loops. -/
theorem mfderiv_axisLoopMap (a : Fin 3) (p v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (axisLoopMap a) p v =
      (axisPoint a (v.1 / (2 * Real.pi), v.2) : EuclideanSpace ℝ (Fin 3)) := by
  set L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (axisPoint a).comp (((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ _).prod
      (ContinuousLinearMap.snd ℝ ℝ _)) with hL
  have hval : ∀ w : ℝ × EuclideanSpace ℝ (Fin 2), L w = axisPoint a (w.1 / (2 * Real.pi), w.2) :=
    fun w => by simp [L, div_eq_inv_mul]
  have hc : axisLoopMap a = proj ∘ L := funext fun w => by simp [axisLoopMap, hval]
  rw [hc]
  have h1 := mfderiv_comp p
    ((Manifold.FlatTorus.contMDiff_proj (d := 3) 1 (L p)).mdifferentiableAt one_ne_zero)
    L.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, L.fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
  rw [← hval]
  exact congrFun (congrArg DFunLike.coe h1) v

/-- The loops are immersed. -/
theorem injective_mfderiv_axisLoopMap (a : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (axisLoopMap a) p) := by
  intro v w h
  have h' := injective_axisPoint a
    (((mfderiv_axisLoopMap a p v).symm.trans h).trans (mfderiv_axisLoopMap a p w))
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext ((div_left_inj' (by positivity)).1 h'.1) h'.2

/-- The coefficient of a coordinate field in the coordinate frame. -/
theorem coeff_torusModel (c j : Fin 3) (x : FlatTorus 3) :
    torusModel.isFrame.coeff c x (torusModel.toFun j x) = if j = c then 1 else 0 := by
  rw [IsLocalFrameOn.coeff, dif_pos (Set.mem_univ x),
    ← IsLocalFrameOn.toBasisAt_coe torusModel.isFrame (Set.mem_univ x) j,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- A loop moves along its axis with speed `1 / 2π`. -/
theorem loopSpeed_axisLoopMap (a c : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    loopSpeed torusModel (axisLoopMap a) c p = if a = c then (2 * Real.pi)⁻¹ else 0 := by
  have hv : (axisPoint a ((1 : ℝ) / (2 * Real.pi), (0 : EuclideanSpace ℝ (Fin 2))) :
      EuclideanSpace ℝ (Fin 3)) = (2 * Real.pi)⁻¹ • EuclideanSpace.single a 1 := by
    simp [axisPoint]
  rw [loopSpeed]
  simp only [mfderiv_axisLoopMap, hv]
  change torusModel.isFrame.coeff c (axisLoopMap a p)
    ((2 * Real.pi)⁻¹ • torusModel.toFun a (axisLoopMap a p)) = _
  rw [map_smul, coeff_torusModel, smul_eq_mul]
  split_ifs <;> simp

/-- **The pull-back of a form** by the loops is its component along the axis. -/
theorem loopPullback_axisLoopMap (a : Fin 3) (A : Form (FlatTorus 3))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    loopPullback torusModel (axisLoopMap a) A p =
      (2 * Real.pi)⁻¹ • A a (axisLoopMap a p) := by
  simp only [loopPullback, loopSpeed_axisLoopMap, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The coordinates along an axis of a point of `ℝ³`. -/
def axisCoord (a : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (2 * Real.pi * z a, WithLp.toLp 2 ![z (a + 1) / 2, z (a + 2) / 2])

/-- The coordinates are smooth. -/
theorem contDiff_axisCoord (a : Fin 3) : ContDiff ℝ ∞ (axisCoord a) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (contDiff_const.mul (hp a)).prodMk (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact (hp (a + 1)).div_const 2
  · exact (hp (a + 2)).div_const 2

/-- Every point lies on the loop through its coordinates. -/
theorem axisLoopMap_axisCoord (a : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    axisLoopMap a (axisCoord a z) = proj z := by
  simp only [axisLoopMap, axisCoord, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  congr 1
  ext i
  fin_cases a <;> fin_cases i <;> simp [axisPoint] <;> ring

/-- The loop along the axis `a` based at a point. -/
def basedLoop (a : Fin 3) (x : FlatTorus 3) (τ : ℝ) : FlatTorus 3 :=
  x + proj ((τ / (2 * Real.pi)) • EuclideanSpace.single a (1 : ℝ))

/-- The based loop is the loop through the point with the time shifted. -/
theorem basedLoop_eq (a : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    basedLoop a (axisLoopMap a p) r = axisLoopMap a (p.1 + r, p.2) := by
  simp only [basedLoop, axisLoopMap, ← Manifold.FlatTorus.proj_add]
  congr 1
  ext i
  fin_cases a <;> fin_cases i <;> simp [axisPoint] <;> ring

end GaugeAnalysis.TorusTrajectory

end

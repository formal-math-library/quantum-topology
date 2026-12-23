import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The cross product of two gradients is free of divergence

For two scalar functions `u` and `v` of three coordinates and functions `α` and `β` of one
variable, the field `α(u) β(v) (∇u × ∇v)` has divergence zero: the first derivatives of `α` and
`β` meet a vanishing triple product and the second derivatives of `u` and `v` are symmetric.

## Main definitions

* `HigherFusion.gradientCross`: the coordinates of the cross product of two gradients.

## Main results

* `HigherFusion.sum_fderiv_gradientCross`
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

/-- The coordinate `i` of the cross product of the gradients of `u` and `v`. -/
def gradientCross (u v : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ u y (Pi.single (i + 1) 1) * fderiv ℝ v y (Pi.single (i + 2) 1) -
    fderiv ℝ u y (Pi.single (i + 2) 1) * fderiv ℝ v y (Pi.single (i + 1) 1)

variable {u v : (Fin 3 → ℝ) → ℝ} {α β : ℝ → ℝ} {y : Fin 3 → ℝ}

/-- A first partial derivative has the second derivative as derivative. -/
theorem hasFDerivAt_partial (hu : ContDiffAt ℝ 2 u y) (w : Fin 3 → ℝ) :
    HasFDerivAt (fun z => fderiv ℝ u z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ u) y)) y :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt

/-- The coordinates of `α(u) β(v) (∇u × ∇v)` are differentiable. -/
theorem differentiableAt_gradientCross (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y)
    (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β) (i : Fin 3) :
    DifferentiableAt ℝ (fun z => α (u z) * β (v z) * gradientCross u v i z) y :=
  (((hα _).comp y (hu.differentiableAt (by simp))).mul
    ((hβ _).comp y (hv.differentiableAt (by simp)))).mul
    (((hasFDerivAt_partial hu _).differentiableAt.mul
      (hasFDerivAt_partial hv _).differentiableAt).sub
    ((hasFDerivAt_partial hu _).differentiableAt.mul
      (hasFDerivAt_partial hv _).differentiableAt))

/-- The field `α(u) β(v) (∇u × ∇v)` is free of divergence. -/
theorem sum_fderiv_gradientCross (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y)
    (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β) :
    ∑ i : Fin 3, fderiv ℝ (fun z => α (u z) * β (v z) * gradientCross u v i z) y
      (Pi.single i 1) = 0 := by
  have h : ∀ i : Fin 3, HasFDerivAt (fun z => α (u z) * β (v z) * gradientCross u v i z) _ y :=
    fun i => (((hα (u y)).hasDerivAt.comp_hasFDerivAt y
        (hu.differentiableAt (by simp)).hasFDerivAt).mul
      ((hβ (v y)).hasDerivAt.comp_hasFDerivAt y
        (hv.differentiableAt (by simp)).hasFDerivAt)).mul
      (((hasFDerivAt_partial hu (Pi.single (i + 1) 1)).mul
          (hasFDerivAt_partial hv (Pi.single (i + 2) 1))).sub
        ((hasFDerivAt_partial hu (Pi.single (i + 2) 1)).mul
          (hasFDerivAt_partial hv (Pi.single (i + 1) 1))))
  have su : IsSymmSndFDerivAt ℝ u y := hu.isSymmSndFDerivAt (by simp)
  have sv : IsSymmSndFDerivAt ℝ v y := hv.isSymmSndFDerivAt (by simp)
  simp only [fun i => (h i).fderiv, Fin.sum_univ_three]
  simp only [gradientCross, Function.comp_apply, add_apply,
    sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Pi.mul_apply]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rw [su (Pi.single 1 1) (Pi.single 0 1), su (Pi.single 2 1) (Pi.single 0 1),
    su (Pi.single 2 1) (Pi.single 1 1), sv (Pi.single 1 1) (Pi.single 0 1),
    sv (Pi.single 2 1) (Pi.single 0 1), sv (Pi.single 2 1) (Pi.single 1 1)]
  ring

end HigherFusion

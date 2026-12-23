/-
Configurations with prescribed slopes of their edges.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix

/-!
# Slope systems

On moving straight lines the difference of the two ends of an edge is an affine function of the
configuration, so prescribing the two slopes of every edge, its horizontal differences divided
by the vertical one, is an inhomogeneous linear system.  A slope system is the abstract form of
this: as many quotients of affine functions as there are coordinates.  The configuration with
given slopes is unique where the determinant of the system is not zero, and the slopes at which
it is zero, or at which the configuration satisfies one more affine equation, are a null set.

## Main definitions

* `Jacobi.Strands.SlopeSystem`: numerators and denominators.
* `Jacobi.Strands.SlopeSystem.solve`: the configuration with given slopes.

## Main results

* `Jacobi.Strands.SlopeSystem.eq_solve`
* `Jacobi.Strands.SlopeSystem.volume_constrained`
* `Jacobi.Strands.SlopeSystem.setIntegral_eq`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- As many quotients of two affine functions as there are coordinates. -/
structure SlopeSystem (H : Type*) where
  /-- The numerators. -/
  num : H → ((H → ℝ) →ᵃ[ℝ] ℝ)
  /-- The denominators. -/
  den : H → ((H → ℝ) →ᵃ[ℝ] ℝ)

namespace SlopeSystem

variable (S : SlopeSystem H)

/-- The quotients. -/
def slope (x : H → ℝ) (h : H) : ℝ := S.num h x / S.den h x

/-- The configurations with no denominator zero. -/
def Regular (x : H → ℝ) : Prop := ∀ h, S.den h x ≠ 0

/-- The matrix of the system that prescribes the slopes `u`. -/
def matrix (u : H → ℝ) : Matrix H H ℝ :=
  Matrix.of fun i j => (S.num i).linear (Pi.single j 1) - u i * (S.den i).linear (Pi.single j 1)

/-- The right hand side of the system that prescribes the slopes `u`. -/
def target (u : H → ℝ) (i : H) : ℝ := u i * S.den i 0 - S.num i 0

/-- The configuration with slopes `u`, where the system is not singular. -/
def solve (u : H → ℝ) : H → ℝ := (S.matrix u)⁻¹.mulVec (S.target u)

theorem matrix_mulVec (u x : H → ℝ) (i : H) :
    (S.matrix u).mulVec x i = (S.num i).linear x - u i * (S.den i).linear x := by
  have e : ∀ f : (H → ℝ) →ₗ[ℝ] ℝ, f x = ∑ j, f (Pi.single j 1) * x j := fun f => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum, mul_comm]
  simp only [Matrix.mulVec, dotProduct, matrix, Matrix.of_apply, e, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mulVec_eq_target_iff (u x : H → ℝ) :
    (S.matrix u).mulVec x = S.target u ↔ ∀ i, S.num i x = u i * S.den i x := by
  have e : ∀ f : (H → ℝ) →ᵃ[ℝ] ℝ, f x = f.linear x + f 0 := fun f => congrFun f.decomp x
  simp only [funext_iff, matrix_mulVec, target, e]
  exact forall_congr' fun i => ⟨fun h => by linear_combination h,
    fun h => by linear_combination h⟩

/-- A configuration with slopes `u` solves the system of `u`. -/
theorem mulVec_of_slope {u x : H → ℝ} (hx : S.Regular x) (h : S.slope x = u) :
    (S.matrix u).mulVec x = S.target u := by
  rw [mulVec_eq_target_iff]
  intro i
  rw [← congrFun h i, slope, div_mul_cancel₀ _ (hx i)]

/-- Where the system is not singular the configuration with given slopes is unique. -/
theorem eq_solve {u x : H → ℝ} (hu : (S.matrix u).det ≠ 0) (hx : S.Regular x)
    (h : S.slope x = u) : x = S.solve u := by
  rw [solve, ← S.mulVec_of_slope hx h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu), Matrix.one_mulVec]

theorem mulVec_solve {u : H → ℝ} (hu : (S.matrix u).det ≠ 0) :
    (S.matrix u).mulVec (S.solve u) = S.target u := by
  rw [solve, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu),
    Matrix.one_mulVec]

/-- The solution has the prescribed slopes if no denominator vanishes there. -/
theorem slope_solve {u : H → ℝ} (hu : (S.matrix u).det ≠ 0) (hx : S.Regular (S.solve u)) :
    S.slope (S.solve u) = u := by
  funext i
  rw [slope, (S.mulVec_eq_target_iff u _).1 (S.mulVec_solve hu) i, mul_div_cancel_right₀ _ (hx i)]

omit [DecidableEq H] in
theorem continuous_affine (f : (H → ℝ) →ᵃ[ℝ] ℝ) : Continuous f := by
  rw [AffineMap.decomp f]
  exact f.linear.continuous_of_finiteDimensional.add continuous_const

omit [Fintype H] in
theorem continuous_matrix : Continuous S.matrix := by
  refine _root_.continuous_matrix fun i j => ?_
  simp only [matrix, Matrix.of_apply]
  fun_prop

theorem continuous_det : Continuous fun u => (S.matrix u).det :=
  S.continuous_matrix.matrix_det

theorem isOpen_nonsingular : IsOpen {u | (S.matrix u).det ≠ 0} :=
  isOpen_ne_fun S.continuous_det continuous_const

/-- The solution is measurable in the slopes. -/
theorem measurable_solve : Measurable S.solve := by
  refine measurable_pi_lambda _ fun i => ?_
  simp only [solve, Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun j _ => ((S.continuous_det.measurable.inv).mul
    ((S.continuous_matrix.matrix_adjugate.matrix_elem i j).measurable)).mul ?_
  exact ((measurable_pi_apply j).mul measurable_const).sub measurable_const

/-! ### The derivative of the slopes -/

/-- An affine function as a continuous one. -/
def linearPart (f : (H → ℝ) →ᵃ[ℝ] ℝ) : (H → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f.linear

omit [DecidableEq H] in
theorem hasFDerivAt_affine (f : (H → ℝ) →ᵃ[ℝ] ℝ) (x : H → ℝ) :
    HasFDerivAt f (linearPart f) x := by
  rw [show (f : (H → ℝ) → ℝ) = fun y => linearPart f y + f 0 from
    funext fun y => congrFun f.decomp y]
  exact (linearPart f).hasFDerivAt.add_const _

/-- The derivative of the slopes. -/
def slopeDeriv (x : H → ℝ) : (H → ℝ) →L[ℝ] (H → ℝ) :=
  ContinuousLinearMap.pi fun h =>
    (S.den h x)⁻¹ • (linearPart (S.num h) - S.slope x h • linearPart (S.den h))

omit [DecidableEq H] in
theorem hasFDerivAt_slope {x : H → ℝ} (hx : S.Regular x) :
    HasFDerivAt S.slope (S.slopeDeriv x) x := by
  refine hasFDerivAt_pi.2 fun h => ?_
  have hn := hasFDerivAt_affine (S.num h) x
  have hd := (hasDerivAt_inv (hx h)).comp_hasFDerivAt x (hasFDerivAt_affine (S.den h) x)
  refine ((hn.mul hd).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => div_eq_mul_inv _ _)
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, smul_apply,
    sub_apply, smul_eq_mul, slope, Function.comp_apply]
  field_simp [hx h]
  ring

/-- The Jacobian of the slopes. -/
theorem det_slopeDeriv (x : H → ℝ) :
    (S.slopeDeriv x).det = (∏ h, (S.den h x)⁻¹) * (S.matrix (S.slope x)).det := by
  have e : (S.slopeDeriv x : (H → ℝ) →ₗ[ℝ] (H → ℝ)) = Matrix.toLin'
      (Matrix.diagonal (fun h => (S.den h x)⁻¹) * S.matrix (S.slope x)) := by
    refine LinearMap.ext fun v => funext fun h => ?_
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, matrix_mulVec]
    rfl
  change LinearMap.det (S.slopeDeriv x : (H → ℝ) →ₗ[ℝ] (H → ℝ)) = _
  rw [e, LinearMap.det_toLin', Matrix.det_mul, Matrix.det_diagonal]

omit [DecidableEq H] in
theorem isOpen_regular : IsOpen {x | S.Regular x} := by
  simp only [Regular, ofPred_forall]
  exact isOpen_iInter_of_finite fun h => isOpen_ne_fun (continuous_affine _) continuous_const

/-! ### Null sets of slopes -/

omit [DecidableEq H] in
/-- The slopes of configurations in a null set are a null set. -/
theorem volume_image {s : Set (H → ℝ)} (hs : ∀ x ∈ s, S.Regular x) (h0 : volume s = 0) :
    volume (S.slope '' s) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => (S.hasFDerivAt_slope (hs x hx)).differentiableAt.differentiableWithinAt) h0

omit [DecidableEq H] in
/-- A level set of an affine function that is not constant is a null set. -/
theorem volume_levelSet (f : (H → ℝ) →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) (c : ℝ) :
    volume {x | f x = c} = 0 := by
  set A : AffineSubspace ℝ (H → ℝ) := (AffineSubspace.mk' c (⊥ : Submodule ℝ ℝ)).comap f
  have e : {x | f x = c} = (A : Set (H → ℝ)) := by
    ext x
    simp [A, sub_eq_zero]
  rw [e]
  refine Measure.addHaar_affineSubspace volume A fun htop => hf (LinearMap.ext fun v => ?_)
  have h : ∀ x, f x = c := fun x => by
    have : x ∈ ({x | f x = c} : Set _) := by rw [e, htop]; trivial
    exact this
  have := congrFun f.decomp v
  simp only [h, Pi.add_apply] at this
  change f.linear v = 0
  linarith [h 0]

omit [DecidableEq H] in
/-- The slopes of configurations on a hyperplane are a null set. -/
theorem volume_constrained (f : (H → ℝ) →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) (c : ℝ) :
    volume (S.slope '' {x | S.Regular x ∧ f x = c}) = 0 :=
  S.volume_image (fun _ hx => hx.1) (measure_mono_null (fun _ hx => hx.2) (volume_levelSet f hf c))

/-! ### The change of variables -/

/-- The slopes of a set of configurations without singular ones are those at which the system is
not singular and the solution lies in the set. -/
theorem image_eq {s : Set (H → ℝ)} (hs : ∀ x ∈ s, S.Regular x) :
    S.slope '' {x | x ∈ s ∧ (S.matrix (S.slope x)).det ≠ 0} =
      {u | (S.matrix u).det ≠ 0 ∧ S.solve u ∈ s} := by
  ext u
  constructor
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    exact ⟨hd, by rwa [← S.eq_solve hd (hs x hx) rfl]⟩
  · rintro ⟨hd, hx⟩
    have e := S.slope_solve hd (hs _ hx)
    exact ⟨S.solve u, ⟨hx, by rwa [e]⟩, e⟩

/-- **Change of variables.**  An integral against the absolute Jacobian of the slopes over a set of
configurations is an integral over slopes. -/
theorem setIntegral_eq {s : Set (H → ℝ)} (hm : MeasurableSet s) (hs : ∀ x ∈ s, S.Regular x)
    (g : (H → ℝ) → ℝ) :
    ∫ x in s, |(S.slopeDeriv x).det| * g (S.slope x) =
      ∫ u in {u | (S.matrix u).det ≠ 0 ∧ S.solve u ∈ s}, g u := by
  have hcont : ContinuousOn (fun x => (S.matrix (S.slope x)).det) {x | S.Regular x} := fun x hx =>
    (S.continuous_det.continuousAt.comp
      (S.hasFDerivAt_slope hx).continuousAt).continuousWithinAt
  set s' := {x | x ∈ s ∧ (S.matrix (S.slope x)).det ≠ 0}
  have hm' : MeasurableSet s' := by
    have e : s' = s ∩ ({x | S.Regular x} ∩ (fun x => (S.matrix (S.slope x)).det) ⁻¹' {0}ᶜ) := by
      ext x
      exact ⟨fun h => ⟨h.1, hs x h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e]
    exact hm.inter (hcont.isOpen_inter_preimage S.isOpen_regular
      isOpen_compl_singleton).measurableSet
  have hz : ∀ x ∈ s \ s', |(S.slopeDeriv x).det| * g (S.slope x) = 0 := fun x hx => by
    have : (S.matrix (S.slope x)).det = 0 := by_contra fun h => hx.2 ⟨hx.1, h⟩
    simp [det_slopeDeriv, this]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm (fun x hx => hx.1) hz,
    ← S.image_eq hs]
  have hinj : InjOn S.slope s' := fun x hx y hy e => by
    rw [S.eq_solve hx.2 (hs x hx.1) rfl, S.eq_solve hy.2 (hs y hy.1) rfl, e]
  have := integral_image_eq_integral_abs_det_fderiv_smul volume hm'
    (fun x hx => (S.hasFDerivAt_slope (hs x hx.1)).hasFDerivWithinAt) hinj g
  simpa only [smul_eq_mul] using this.symm

end SlopeSystem

end Jacobi.Strands

end

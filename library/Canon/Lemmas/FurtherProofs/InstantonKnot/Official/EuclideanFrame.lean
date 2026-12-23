/-
The exterior derivative and the divergence of a one-form of Euclidean space in a moving frame.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# One-forms of Euclidean space in a moving frame

The exterior derivative of a one-form on two vectors of a moving frame, and the divergence for a
metric for which the frame is orthonormal, in terms of the components in the frame and of the
brackets of its vector fields.

## Main results

* `curl_frame`: the exterior derivative on two vectors of the frame.
* `divergence_frame`: the divergence, for the density which the inverse frame defines.
-/

open scoped ContDiff Topology
open InstantonWeb

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {c : Fin n → Coord n → Coord n} {β : Coord n → Fin n → W} {y : Coord n}
  {R : Coord n → Matrix (Fin n) (Fin n) ℝ}

/-- The derivative of a component of a one-form in a moving frame. -/
theorem fderiv_sum_smul (hβ : ∀ μ, DifferentiableAt ℝ (fun z => β z μ) y) {e : Coord n → Coord n}
    (he : DifferentiableAt ℝ e y) (v : Coord n) :
    fderiv ℝ (fun z => ∑ μ, e z μ • β z μ) y v =
      ∑ μ, (fderiv ℝ e y v μ • β y μ + e y μ • fderiv ℝ (fun z => β z μ) y v) := by
  have h (μ : Fin n) : HasFDerivAt (fun z => e z μ)
      ((EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).comp (fderiv ℝ e y)) y :=
    (EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).hasFDerivAt.comp y he.hasFDerivAt
  rw [(HasFDerivAt.fun_sum fun μ _ => (h μ).fun_smul (hβ μ).hasFDerivAt).fderiv]
  simp [add_comm]

/-- The value of a derivative is the sum of the partial derivatives. -/
theorem fderiv_eq_sum_pderiv {f : Coord n → W} (v : Coord n) :
    fderiv ℝ f y v = ∑ μ, v μ • pderiv μ f y := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [map_sum, pderiv]

/-- **The exterior derivative in a moving frame.** -/
theorem curl_frame (hc : ∀ i, DifferentiableAt ℝ (c i) y)
    (hβ : ∀ μ, DifferentiableAt ℝ (fun z => β z μ) y) {s : Fin n → ℝ} {i j : Fin n}
    (hs : ∑ m, s m • c m y = fderiv ℝ (c j) y (c i y) - fderiv ℝ (c i) y (c j y)) :
    fderiv ℝ (fun z => ∑ μ, c j z μ • β z μ) y (c i y) -
        fderiv ℝ (fun z => ∑ μ, c i z μ • β z μ) y (c j y) - ∑ m, s m • ∑ μ, c m y μ • β y μ =
      ∑ μ, ∑ ν, (c i y μ * c j y ν) •
        (pderiv μ (fun z => β z ν) y - pderiv ν (fun z => β z μ) y) := by
  have h1 : ∑ m, s m • ∑ μ, c m y μ • β y μ =
      ∑ μ, (fderiv ℝ (c j) y (c i y) - fderiv ℝ (c i) y (c j y)) μ • β y μ := by
    rw [← hs]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [Finset.sum_smul]
  have h2 : ∑ μ, ∑ ν, (c i y μ * c j y ν) • pderiv μ (fun z => β z ν) y =
      ∑ ν, c j y ν • fderiv ℝ (fun z => β z ν) y (c i y) := by
    rw [Finset.sum_comm]
    simp only [fderiv_eq_sum_pderiv, Finset.smul_sum, smul_smul, mul_comm]
  have h3 : ∑ μ, ∑ ν, (c i y μ * c j y ν) • pderiv ν (fun z => β z μ) y =
      ∑ μ, c i y μ • fderiv ℝ (fun z => β z μ) y (c j y) := by
    simp only [fderiv_eq_sum_pderiv, Finset.smul_sum, smul_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, h2, h3, fderiv_sum_smul hβ (hc _), h1,
    Finset.sum_add_distrib, PiLp.sub_apply, sub_smul]
  abel

/-- The determinant is differentiable. -/
theorem differentiable_det : Differentiable ℝ fun M : Fin n → Fin n → ℝ => (Matrix.of M).det := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  fun_prop

/-- The derivative of the determinant along a line through the identity. -/
theorem hasDerivAt_det_one_add (N : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • N).det) N.trace 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul N.trace).const_add 1).add
    (((Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • N.map Polynomial.C)).divX.divX.hasDerivAt
      (0 : ℝ)).mul (hasDerivAt_pow 2 (0 : ℝ)))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    Matrix.det_one_add_smul t N)).congr_deriv (by simp)

/-- **The derivative of the determinant** of a field of invertible matrices. -/
theorem fderiv_det {f : Coord n → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ a b, DifferentiableAt ℝ (fun z => f z a b) y) (h : IsUnit (f y).det) (v : Coord n) :
    fderiv ℝ (fun z => (f z).det) y v =
      (f y).det * ((f y)⁻¹ * Matrix.of fun a b => fderiv ℝ (fun z => f z a b) y v).trace := by
  have h1 : HasFDerivAt (fun z => (fun a b => f z a b : Fin n → Fin n → ℝ))
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
        fderiv ℝ (fun z => f z a b) y) y :=
    hasFDerivAt_pi.2 fun a => hasFDerivAt_pi.2 fun b => (hf a b).hasFDerivAt
  have h2 := (differentiable_det (fun a b => f y a b)).hasFDerivAt.comp y h1
  set H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => fderiv ℝ (fun z => f z a b) y v
  have h3 := (differentiable_det (fun a b => f y a b)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const (fun a b => H a b : Fin n → Fin n → ℝ)).const_add
      (fun a b => f y a b : Fin n → Fin n → ℝ)) (by simp)
  have h4 := ((hasDerivAt_det_one_add ((f y)⁻¹ * H)).const_mul (f y).det).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => show (f y + t • H).det =
      (f y).det * (1 + t • ((f y)⁻¹ * H)).det by
      rw [← Matrix.det_mul, mul_add, mul_one, mul_smul_comm, ← mul_assoc,
        Matrix.mul_nonsing_inv _ h, one_mul])
  have h5 := h3.unique h4
  rw [one_smul] at h5
  exact (congrArg (fun L : Coord n →L[ℝ] ℝ => L v) h2.fderiv).trans h5

/-- The divergence of a vector field of a frame for the metric that makes the frame orthonormal. -/
theorem sum_pderiv_frame (hc : ∀ i z μ, c i z μ = R z μ i)
    (hR : ∀ μ i, DifferentiableAt ℝ (fun z => R z μ i) y) (h : IsUnit (R y).det)
    {s : Fin n → Fin n → Fin n → ℝ} (hs : ∀ m i, ∑ p, s m i p • c p y =
      fderiv ℝ (c i) y (c m y) - fderiv ℝ (c m) y (c i y)) (i : Fin n) :
    ∑ μ, pderiv μ (fun z => (R z).det⁻¹ * R z μ i) y = (R y).det⁻¹ * ∑ m, s m i m := by
  have h0 := h.ne_zero
  have hd : DifferentiableAt ℝ (fun z => (R z).det) y := by
    simp only [Matrix.det_apply]
    fun_prop
  have hcd (i : Fin n) (v : Coord n) (μ : Fin n) :
      fderiv ℝ (c i) y v μ = fderiv ℝ (fun z => R z μ i) y v := by
    have hci : DifferentiableAt ℝ (c i) y :=
      differentiableAt_euclidean.2 fun μ => by simpa only [hc] using hR μ i
    have h := ((EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).hasFDerivAt.comp y hci.hasFDerivAt).fderiv
    rw [show (fun z => R z μ i) = (EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ) ∘ c i from
      funext fun z => (hc i z μ).symm, h]
    rfl
  have h1 (m : Fin n) : s m i m = ∑ μ, (R y)⁻¹ m μ *
      (fderiv ℝ (fun z => R z μ i) y (c m y) - fderiv ℝ (fun z => R z μ m) y (c i y)) := by
    have h5 : (R y).mulVec (s m i) = fun μ =>
        fderiv ℝ (fun z => R z μ i) y (c m y) - fderiv ℝ (fun z => R z μ m) y (c i y) := by
      funext μ
      have h6 := congrArg (fun v : Coord n => v μ) (hs m i)
      simp only [PiLp.sub_apply, hcd] at h6
      rw [← h6]
      simp [Matrix.mulVec, dotProduct, hc, mul_comm]
    have h7 := congrFun (congrArg (R y)⁻¹.mulVec h5) m
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec] at h7
    exact h7
  have h2 : ∑ m, ∑ μ, (R y)⁻¹ m μ * fderiv ℝ (fun z => R z μ i) y (c m y) =
      ∑ μ, pderiv μ (fun z => R z μ i) y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have h5 (ν : Fin n) : ∑ m, R y ν m * (R y)⁻¹ m μ = (1 : Matrix (Fin n) (Fin n) ℝ) ν μ :=
      congrFun (congrFun (Matrix.mul_nonsing_inv _ h) ν) μ
    simp only [fderiv_eq_sum_pderiv (c _ y), hc, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h6 (ν : Fin n) (q : ℝ) : ∑ m, (R y)⁻¹ m μ * (R y ν m * q) =
        (1 : Matrix (Fin n) (Fin n) ℝ) ν μ * q := by
      rw [← h5, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp [h6, Matrix.one_apply]
  have h3 : ∑ m, ∑ μ, (R y)⁻¹ m μ * fderiv ℝ (fun z => R z μ m) y (c i y) =
      ((R y)⁻¹ * Matrix.of fun a b => fderiv ℝ (fun z => R z a b) y (c i y)).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  have h4 (μ : Fin n) : pderiv μ (fun z => (R z).det⁻¹ * R z μ i) y =
      (R y).det⁻¹ * pderiv μ (fun z => R z μ i) y +
        c i y μ * pderiv μ (fun z => (R z).det⁻¹) y := by
    rw [pderiv, fderiv_fun_mul (hd.fun_inv h0) (hR μ i), hc]
    rfl
  have h5 : ∑ μ, c i y μ * pderiv μ (fun z => (R z).det⁻¹) y = -((R y).det⁻¹ *
      ((R y)⁻¹ * Matrix.of fun a b => fderiv ℝ (fun z => R z a b) y (c i y)).trace) := by
    have h6 := fderiv_eq_sum_pderiv (f := fun z => (R z).det⁻¹) (y := y) (c i y)
    simp only [smul_eq_mul] at h6
    have h7 := ((hasDerivAt_inv h0).comp_hasFDerivAt y hd.hasFDerivAt).fderiv
    have h8 := congrArg (fun L : Coord n →L[ℝ] ℝ => L (c i y)) h7
    refine h6.symm.trans (h8.trans ?_)
    rw [_root_.smul_apply, fderiv_det (fun a b => hR a b) h, smul_eq_mul]
    field_simp
  simp only [h4, Finset.sum_add_distrib, h5, h1, mul_sub, Finset.sum_sub_distrib, h2, h3,
    ← Finset.mul_sum]
  ring

/-- **The divergence of a one-form in an orthonormal frame.** -/
theorem divergence_frame (hc : ∀ i z μ, c i z μ = R z μ i)
    (hR : ∀ μ i, DifferentiableAt ℝ (fun z => R z μ i) y) (h : IsUnit (R y).det)
    {s : Fin n → Fin n → Fin n → ℝ} (hs : ∀ m i, ∑ p, s m i p • c p y =
      fderiv ℝ (c i) y (c m y) - fderiv ℝ (c m) y (c i y))
    (hβ : ∀ μ, DifferentiableAt ℝ (fun z => β z μ) y) :
    ∑ i, (fderiv ℝ (fun z => ∑ μ, c i z μ • β z μ) y (c i y) +
        (∑ m, s m i m) • ∑ μ, c i y μ • β y μ) =
      (R y).det • ∑ μ, pderiv μ (fun z => (R z).det⁻¹ •
        ∑ ν, (R z * (R z).transpose) μ ν • β z ν) y := by
  have hd : DifferentiableAt ℝ (fun z => (R z).det) y := by
    simp only [Matrix.det_apply]
    fun_prop
  have hω (i : Fin n) : DifferentiableAt ℝ (fun z => ∑ μ, c i z μ • β z μ) y := by
    simp only [hc]
    fun_prop
  have h1 (μ : Fin n) : (fun z => (R z).det⁻¹ • ∑ ν, (R z * (R z).transpose) μ ν • β z ν) =
      fun z => ∑ i, ((R z).det⁻¹ * R z μ i) • ∑ ν, c i z ν • β z ν := by
    funext z
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, Finset.smul_sum,
      smul_smul, hc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ν _ => by rw [mul_assoc]
  have h2 (μ : Fin n) : pderiv μ (fun z => ∑ i, ((R z).det⁻¹ * R z μ i) • ∑ ν, c i z ν • β z ν) y =
      ∑ i, (((R y).det⁻¹ * c i y μ) • pderiv μ (fun z => ∑ ν, c i z ν • β z ν) y +
        pderiv μ (fun z => (R z).det⁻¹ * R z μ i) y • ∑ ν, c i y ν • β y ν) := by
    have hm (i : Fin n) : DifferentiableAt ℝ (fun z => (R z).det⁻¹ * R z μ i) y :=
      (hd.fun_inv h.ne_zero).fun_mul (hR μ i)
    rw [pderiv, (HasFDerivAt.fun_sum fun i _ =>
      (hm i).hasFDerivAt.fun_smul (hω i).hasFDerivAt).fderiv]
    simp [pderiv, hc]
  simp only [h1, h2]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_pderiv_frame hc hR h hs, smul_add, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ h.ne_zero, one_mul, fderiv_eq_sum_pderiv]
  simp only [← smul_smul, ← Finset.smul_sum]
  rw [smul_smul, mul_inv_cancel₀ h.ne_zero, one_smul]

end FurtherProofs.InstantonKnot.Official

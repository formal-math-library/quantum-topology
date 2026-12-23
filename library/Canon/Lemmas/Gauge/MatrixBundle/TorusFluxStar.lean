/-
The Hodge star and the norm of the curvature of the connections of constant flux.
-/
import Canon.Lemmas.Gauge.ChartBridge.DensityAlgebra
import Canon.Lemmas.Gauge.ChartBridge.Duality
import Canon.Lemmas.Gauge.MatrixBundle.TorusFlux
import Canon.Lemmas.Manifold.HodgeStarFour

/-!
# The curvature of constant flux in the standard frame

On the flat four-torus the curvature `2π i diag (1, -1) (dx₀ ∧ dx₁ + s dx₂ ∧ dx₃)` is
anti-self-dual exactly for `s = -1`, and its squared norm is `8π² (1 + s²)`.

## Main results

* `Gauge.MatrixBundle.TorusFlux.hodgeStar_curvature_eq_neg_iff`: anti-self-duality.
* `Gauge.MatrixBundle.TorusFlux.sum_norm_sq_curvature`: the squared norm.
-/

open Set Module
open scoped Manifold ContDiff Bundle Matrix.Norms.L2Operator
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)
open Gauge.CurvatureEstimates (Space)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle.TorusFlux

variable (s : ℤ)

/-- The standard basis of a tangent space of the torus. -/
def frame (q : FlatTorus 4) : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- The standard basis is orthonormal for the flat metric. -/
theorem inner_frame (q : FlatTorus 4) (i j : Fin 4) :
    (Manifold.FlatTorus.metric 4).inner q (frame q i) (frame q j) = if i = j then 1 else 0 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j

/-- The standard basis is positively oriented. -/
theorem orientation_frame (q : FlatTorus 4) :
    ((frame q).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (Manifold.FlatTorus.orientation 4).toFun q :=
  Basis.orientation_reindex _ _

/-- The coefficient of `dx_p ∧ dx_r` in the curvature, without the factor `2π i diag (1, -1)`. -/
def coef (p r : Fin 4) : ℝ :=
  if p = 0 ∧ r = 1 then 1 else if p = 1 ∧ r = 0 then -1 else
    if p = 2 ∧ r = 3 then s else if p = 3 ∧ r = 2 then -s else 0

/-- The values of the curvature on the standard frame. -/
theorem curvature_frame {c : ℝ × ℝ} {q : FlatTorus 4} (hq : q ∈ member c) (p r : Fin 4) :
    (connection s).curvature c q ![frame q p, frame q r] =
      diagU ((2 * Real.pi * coef s p r : ℝ) * Complex.I) := by
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  have key : ∀ U W : Space 4, formMap s (U 0) (U 2) W - formMap s (W 0) (W 2) U =
      diagU (((2 * Real.pi * (U 0 * W 1 + s * U 2 * W 3) : ℝ) : ℂ) * Complex.I -
        ((2 * Real.pi * (W 0 * U 1 + s * W 2 * U 3) : ℝ) : ℂ) * Complex.I) := fun U W => by
    rw [formMap_apply, formMap_apply, ← map_sub]
  refine (curvature_apply s hq _ _).trans ((key _ _).trans ?_)
  refine congrArg diagU ?_
  have h : ∀ i k : Fin 4, (show Space 4 from frame (proj z) i) k = if k = i then 1 else 0 :=
    fun i k => by
      show (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i k = _
      simp
  rw [h, h, h, h, h, h, h, h]
  fin_cases p <;> fin_cases r <;> simp [coef, mul_assoc]

/-- The curvature is anti-self-dual at a point exactly when `s = -1`. -/
theorem hodgeStar_curvature_eq_neg_iff {c : ℝ × ℝ} {q : FlatTorus 4} (hq : q ∈ member c) :
    Manifold.hodgeStar (Manifold.FlatTorus.metric 4) (Manifold.FlatTorus.orientation 4) 2
        ((connection s).curvature c) q = -((connection s).curvature c q) ↔ s = -1 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ :=
    Manifold.hodgeStar_two_form_four_values (Manifold.FlatTorus.metric 4)
      (Manifold.FlatTorus.orientation 4) finrank_euclideanSpace_fin (frame q) (inner_frame q)
      (orientation_frame q) ((connection s).curvature c)
  constructor
  · intro h
    rw [h, ContinuousAlternatingMap.neg_apply, curvature_frame s hq, curvature_frame s hq,
      ← map_neg] at a1
    have h3 := congrFun (congrFun a1 0) 0
    simp [diagU_apply, coef, Complex.ext_iff] at h3
    have h4 : (2 * Real.pi) * (-(s : ℝ)) = (2 * Real.pi) * 1 := by linear_combination h3
    have h5 := mul_left_cancel₀ (by positivity) h4
    have h6 : (s : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h6
  · rintro rfl
    have a7 := congrArg Neg.neg a3
    rw [← ContinuousAlternatingMap.apply_pair_swap] at a7
    rw [curvature_frame _ hq] at a1 a2 a4 a5 a6 a7
    refine ContinuousAlternatingMap.ext_pair_of_basis (frame q) fun p r hpr => ?_
    rw [ContinuousAlternatingMap.neg_apply, curvature_frame _ hq, ← map_neg]
    fin_cases p <;> fin_cases r <;> first
      | exact absurd hpr (by decide)
      | exact a1.trans (by simp [coef])
      | exact a2.trans (by simp [coef])
      | exact a4.trans (by simp [coef])
      | exact a5.trans (by simp [coef])
      | exact a6.trans (by simp [coef])
      | exact a7.trans (by simp [coef])

/-- The sum over all ordered pairs of an orthonormal frame of the squared norms of the curvature
is `16π² (1 + s²)`. -/
theorem sum_norm_sq_curvature {c : ℝ × ℝ} {q : FlatTorus 4} (hq : q ∈ member c) :
    letI : Bundle.RiemannianBundle (fun q : FlatTorus 4 => TangentSpace (𝓡 4) q) :=
      ⟨(Manifold.FlatTorus.metric 4).toRiemannianMetric⟩
    haveI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
      inferInstanceAs (FiniteDimensional ℝ (Space 4))
    let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) q)
    ∑ a, ∑ b, ∑ i, ∑ j, ‖(connection s).curvature c q ![e a, e b] i j‖ ^ 2 =
      16 * Real.pi ^ 2 * (1 + (s : ℝ) ^ 2) := by
  intro e
  let _ : Bundle.RiemannianBundle (fun q : FlatTorus 4 => TangentSpace (𝓡 4) q) :=
    ⟨(Manifold.FlatTorus.metric 4).toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (FiniteDimensional ℝ (Space 4))
  simp only [← ChartBridge.frobForm_self]
  refine (ChartBridge.sum_orthonormal_eq_sum_gram ChartBridge.frobForm
    (ChartBridge.pairMap ((connection s).curvature c q)) e
    (by rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)
    (G := fun p r => if p = r then 1 else 0) (d := frame q) (fun p r => by simp [eq_comm])
    fun p r => by
      rw [Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) rfl
        (show inner ℝ (frame q k) (frame q r) = if k = r then (1 : ℝ) else 0
          from inner_frame q k r)]
      simp).trans ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ChartBridge.frobForm_self]
  show ∑ p, ∑ r, ∑ i, ∑ j,
    ‖(connection s).curvature c q ![frame q p, frame q r] i j‖ ^ 2 = _
  simp only [curvature_frame s hq]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, coef, diagU_apply, mul_pow, sq_abs]
  ring

end Gauge.MatrixBundle.TorusFlux

end

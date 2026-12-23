/-
The orientation of the fibre of the trefoil.
-/
import Canon.Lemmas.Knot.TrefoilFibre.Surface
import Canon.Lemmas.Manifold.Orientation.OfForm

/-!
# The orientation of the fibre of the trefoil

Tangent vectors `u`, `v` of the surface form a positive basis when the velocity of the weighted
dilations, the turned gradient of `z² + w³`, `u` and `v` form a positive basis of `ℂ²`.

## Main results

* `TrefoilFibre.orientation`: this orientation.
* `TrefoilFibre.orientation_boundary`: on the boundary, an outward vector followed by the velocity
  of the weighted rotations is a positive basis.
-/

open Set Module Function Metric
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open SeifertSurface.Hemisphere
open Manifold.SaddleFlow (coord)

noncomputable section

namespace TrefoilFibre

/-- The determinant of four vectors of `ℂ²`. -/
def det : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det

theorem det_apply (a b v : ℂ × ℂ) :
    det ![coord a, coord (Complex.I • b), coord v, coord (Complex.I • a)] =
      -(conj (a.1 * b.2 - a.2 * b.1) * (a.1 * v.2 - a.2 * v.1)).re := by
  rw [det, Basis.det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove]
  ring

/-- Where `z² + w³` vanishes, a tangent vector along which it decreases and the velocity of the
weighted rotations are positive. -/
theorem det_pos {p v : ℂ × ℂ} (hp : p ≠ 0) (h : poly p = 0) (him : (dPoly p v).im = 0)
    (hre : (dPoly p v).re < 0) :
    0 < det ![coord (euler p), coord (Complex.I • grad p), coord v,
      coord (Complex.I • euler p)] := by
  rw [det_apply]
  set A := (euler p).1 * (grad p).2 - (euler p).2 * (grad p).1 with hA
  set B := (euler p).1 * v.2 - (euler p).2 * v.1 with hB
  have hn := gradSq_pos hp
  have hN := dPoly_grad p
  have hE := dPoly_euler p
  rw [h, mul_zero] at hE
  have hv : dPoly p v = ((dPoly p v).re : ℂ) := Complex.ext rfl (by simp [him])
  have hAB : (gradSq p : ℂ) * B = (dPoly p v).re * A := by
    rw [← hN, ← hv, hA, hB]
    rw [dPoly_apply] at hE ⊢
    rw [dPoly_apply]
    linear_combination (v.2 * (grad p).1 - v.1 * (grad p).2) * hE
  have hA0 : A ≠ 0 := by
    intro h0
    have h1 : (gradSq p : ℂ) * (euler p).1 = 0 := by
      rw [← hN]
      rw [dPoly_apply] at hE ⊢
      linear_combination (grad p).1 * hE + 3 * p.2 ^ 2 * h0
    have h2 : (gradSq p : ℂ) * (euler p).2 = 0 := by
      rw [← hN]
      rw [dPoly_apply] at hE ⊢
      linear_combination (grad p).2 * hE - 2 * p.1 * h0
    have hn' : (gradSq p : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    exact hp (Prod.ext (by simpa [hn', euler] using h1) (by simpa [hn', euler] using h2))
  have key : gradSq p * (conj A * B).re = (dPoly p v).re * Complex.normSq A := by
    have h3 : (gradSq p : ℂ) * (conj A * B) = ((dPoly p v).re * Complex.normSq A : ℝ) := by
      rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      linear_combination conj A * hAB
    have h4 := congrArg Complex.re h3
    rwa [Complex.re_ofReal_mul, Complex.ofReal_re] at h4
  have := Complex.normSq_pos.2 hA0
  rw [neg_pos]
  by_contra hc
  nlinarith [mul_nonneg hn.le (not_lt.1 hc), mul_pos_of_neg_of_neg hre (neg_neg_of_pos this)]

/-- The form `(u, v) ↦ det (E, i N, u, v)` on the tangent plane, where `E` is the velocity of the
weighted dilations and `N` the gradient of `z² + w³`. -/
def form (x : fibre) :
    TangentSpace (𝓡∂ 2) x [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ :=
  (((det.curryLeft (coord (euler x))).curryLeft (coord (Complex.I • grad x))).compLinearMap
    ((coord : ℂ × ℂ →ₗ[ℝ] E4) ∘ₗ (dVal x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ × ℂ))).domDomCongr
      (finCongr finrank_euclideanSpace_fin.symm)

theorem form_apply (x : fibre) (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) →
    EuclideanSpace ℝ (Fin 2)) :
    form x v = det ![coord (euler x), coord (Complex.I • grad x),
      coord (dVal x (v (finCongr finrank_euclideanSpace_fin.symm 0))),
      coord (dVal x (v (finCongr finrank_euclideanSpace_fin.symm 1)))] := by
  refine congrArg det (funext fun i => ?_)
  fin_cases i <;> rfl

theorem form_ne_zero (x : fibre) : form x ≠ 0 := by
  intro h0
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h1 : form x (b.reindex σ) = 0 := by rw [h0]; rfl
  rw [form_apply] at h1
  have hb : ∀ i, (b.reindex σ) (σ i) = b i := fun i => by simp
  rw [hb, hb] at h1
  have hx := ((mem_fibre_iff x).1 x.2).1
  have hp := ne_zero_of_equations hx
  have hli : LinearIndependent ℝ ![coord (euler x), coord (Complex.I • grad x),
      coord (dVal x (b 0)), coord (dVal x (b 1))] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_four] at hg
    simp only [Matrix.cons_val] at hg
    have hg' : g 0 • euler x + g 1 • (Complex.I • grad x) +
        dVal x (g 2 • b 0 + g 3 • b 1) = 0 := by
      apply coord.injective
      simp only [map_add, map_smul, map_zero]
      rw [← add_assoc]
      exact hg
    have hk : fderiv ℝ equations x (dVal x (g 2 • b 0 + g 3 • b 1)) = 0 := by
      have : dVal x (g 2 • b 0 + g 3 • b 1) ∈
          LinearMap.ker (fderiv ℝ equations x : ℂ × ℂ →ₗ[ℝ] ℝ × ℝ) := by
        rw [← range_dVal]
        exact ⟨_, rfl⟩
      exact this
    have h2 := congrArg (fderiv ℝ equations x) hg'
    rw [map_add, hk, add_zero, map_zero, (hasFDerivAt_equations (x : ℂ × ℂ)).fderiv] at h2
    simp only [map_add, map_smul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      dPoly_euler, dPoly_I_smul, dPoly_grad] at h2
    have him : (poly x).im = 0 := congrArg Prod.snd hx
    have g1 : g 1 = 0 := by
      have := congrArg Prod.snd h2
      simpa [him, (gradSq_pos hp).ne'] using this
    have g0 : g 0 = 0 := by
      have := congrArg Prod.fst h2
      simpa [g1, (dNorm_euler_pos hp).ne'] using this
    rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg'
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent ![g 2, g 3] (by
      rw [Fin.sum_univ_two]
      exact dVal_injective x (hg'.trans (map_zero _).symm))
    intro i
    fin_cases i
    exacts [g0, g1, h3 0, h3 1]
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  exact ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det.1 ⟨hli, hspan⟩).ne_zero h1

theorem continuousAt_form (x₀ : fibre) (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) →
    EuclideanSpace ℝ (Fin 2)) :
    ContinuousAt (fun x => form x fun i => tangentCoordChange (𝓡∂ 2) x₀ x x (v i)) x₀ := by
  have hL := Manifold.continuousAt_mvfderiv_comp_tangentCoordChange
    ((Manifold.DomainChart.contMDiff_val charts x₀).of_le (m := 1) (by simp))
  have hd : ∀ i, ContinuousAt (fun x : fibre => coord (dVal x
      (tangentCoordChange (𝓡∂ 2) x₀ x x (v i)))) x₀ := fun i =>
    coord.continuous.continuousAt.comp (hL.clm_apply continuousAt_const)
  have hE : Continuous fun x : fibre => coord (euler x) := by
    unfold euler
    fun_prop
  have hN : Continuous fun x : fibre => coord (Complex.I • grad x) := by
    unfold grad
    fun_prop
  simp only [form_apply]
  refine ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuous_det).continuousAt.comp
    (continuousAt_pi.2 fun i => ?_)
  fin_cases i
  exacts [hE.continuousAt, hN.continuousAt, hd _, hd _]

/-- The orientation of the surface. -/
def orientation : Manifold.Orientation (𝓡∂ 2) fibre where
  toFun x := rayOfNeZero ℝ (form x) (form_ne_zero x)
  locally_const :=
    Manifold.eventually_map_tangentCoordChange_rayOfNeZero form form_ne_zero continuousAt_form

/-- On the boundary, an outward vector followed by the velocity of the weighted rotations is a
positive basis. -/
theorem orientation_boundary {x : fibre} (hx : poly x = 0)
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : Manifold.IsOutwardPointing (𝓡∂ 2) x (b 0))
    (h1 : dVal x (b 1) = Complex.I • euler x) :
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      orientation.toFun x := by
  refine (Basis.orientation_eq_rayOfNeZero_iff _ (form x) (form_ne_zero x)).2
    (lt_of_lt_of_eq ?_ (form_apply x (b.reindex (finCongr
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))).symm)
  have hb : ∀ i, (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))
    (finCongr finrank_euclideanSpace_fin.symm i) = b i := fun i => by simp
  rw [hb, hb, h1]
  have hp := ((mem_fibre_iff x).1 x.2).1
  refine det_pos (ne_zero_of_equations hp) hx ?_ (re_dPoly_neg hx h0)
  have h2 : dVal x (b 0) ∈ LinearMap.ker (fderiv ℝ equations x : ℂ × ℂ →ₗ[ℝ] ℝ × ℝ) := by
    rw [← range_dVal]
    exact ⟨_, rfl⟩
  rw [LinearMap.mem_ker, (hasFDerivAt_equations (x : ℂ × ℂ)).fderiv] at h2
  exact congrArg Prod.snd h2

end TrefoilFibre

end

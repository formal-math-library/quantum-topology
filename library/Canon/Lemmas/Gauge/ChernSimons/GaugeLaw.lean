/-
The Chern–Simons form and the curvature under gauge transformations.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge

/-!
# The transformation law of the Chern–Simons form

Under a gauge transformation `g` to `SL(n, ℂ)` the curvature of a connection is conjugated, and
the Chern–Simons form `trace (A ∧ dA + (2/3) A ∧ A ∧ A)` changes by that of `g⁻¹ dg`, which is
`-1/3` times `trace (g⁻¹ dg)³`, and by the exact form `-d trace (A ∧ g d(g⁻¹))`.  No flatness is
assumed.

## Main results

* `Gauge.Connection.curvature_act`: the curvature of `g⁻¹ A g + g⁻¹ dg` is `g⁻¹ F g`.
* `Gauge.Connection.csFormOf_act`: the transformation law of the Chern–Simons form.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The value of the curvature on two tangent vectors. -/
theorem Connection.curvature_apply_pair {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} (A : Connection I M G) (x : M) (u v : TangentSpace I x) :
    A.curvature x ![u, v] = Manifold.extDeriv I A.toFun x ![u, v] +
      (A x ![u] * A x ![v] - A x ![v] * A x ![u]) := by
  simp only [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply']

/-- **The curvature of a transformed connection** is the conjugated curvature. -/
theorem Connection.curvature_act (A : Connection I M (specialLinearMker n))
    (g : GaugeTransformation I M (specialLinearMker n)) (x : M) (u v : TangentSpace I x) :
    (g.act A).curvature x ![u, v] = (g x).adjugate * A.curvature x ![u, v] * g x := by
  have hrem : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] ∧
      Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    constructor <;> (funext j; fin_cases j; rfl)
  have hdd : Manifold.extDeriv I g.differentialForm = 0 :=
    Manifold.extDeriv_extDeriv ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 g.smooth')
  have hη : Manifold.extDeriv I (g.actNumerator A) x ![u, v] =
      A x ![v] * g.differentialForm x ![u] - A x ![u] * g.differentialForm x ![v] +
        Manifold.extDeriv I A.toFun x ![u, v] * g x := by
    rw [GaugeTransformation.actNumerator, Manifold.extDeriv_add
      (Manifold.IsSmoothForm.bilinear_comp _ g.smooth' A.smooth')
      g.isSmoothForm_differentialForm, hdd, add_zero,
      Manifold.extDeriv_bilinear_comp_apply _ (g.smooth'.mdifferentiableAt (by simp))
        (A.smooth'.differentiableWithinAt x), Fin.sum_univ_two, hrem.1, hrem.2,
      GaugeTransformation.differentialForm_apply, GaugeTransformation.differentialForm_apply]
    simp [sub_eq_add_neg]
  have hd : Manifold.extDeriv I (g.act A).toFun x ![u, v] =
      g.invSL.differentialForm x ![u] * g.actNumerator A x ![v] -
        g.invSL.differentialForm x ![v] * g.actNumerator A x ![u] +
        (g x).adjugate * Manifold.extDeriv I (g.actNumerator A) x ![u, v] := by
    show Manifold.extDeriv I (fun y => ((ContinuousLinearMap.mul ℝ _) (g.invSL y))
      |>.compContinuousAlternatingMap (g.actNumerator A y)) x ![u, v] = _
    rw [Manifold.extDeriv_bilinear_comp_apply _ (g.invSL.smooth'.mdifferentiableAt (by simp))
        ((g.isSmoothForm_actNumerator A).differentiableWithinAt x), Fin.sum_univ_two, hrem.1,
      hrem.2, GaugeTransformation.differentialForm_apply,
      GaugeTransformation.differentialForm_apply]
    simp [sub_eq_add_neg]
  have hN : ∀ t, g.actNumerator A x ![t] = A x ![t] * g x + g.differentialForm x ![t] :=
    fun t => rfl
  have hB : ∀ t, g.act A x ![t] = (g x).adjugate * (A x ![t] * g x + g.differentialForm x ![t]) :=
    fun t => rfl
  rw [Connection.curvature_apply_pair, Connection.curvature_apply_pair, hd, hη,
    g.differentialForm_invSL, g.differentialForm_invSL, hN, hN, hB, hB]
  have h1 := g.mul_adjugate_self x
  generalize (g x).adjugate = h at h1 ⊢
  generalize Manifold.extDeriv I A.toFun x ![u, v] = D
  generalize g.differentialForm x ![u] = P
  generalize g.differentialForm x ![v] = Q
  generalize A x ![u] = p
  generalize A x ![v] = q
  generalize g x = c at h1 ⊢
  have key : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      h * (X * c) * (h * Y) = h * (X * Y) := fun X Y => by
    rw [mul_assoc h (X * c), mul_assoc X, ← mul_assoc c h, h1, one_mul]
  calc _ = -(h * P * h * (q * c + Q)) + h * Q * h * (p * c + P) +
        (h * (q * P - p * Q) + h * D * c) +
        (h * (p * c) * (h * (q * c + Q)) + h * P * h * (q * c + Q) -
          (h * (q * c) * (h * (p * c + P)) + h * Q * h * (p * c + P))) := by noncomm_ring
    _ = _ := by rw [key, key]; noncomm_ring

/-- **The transformation law of the Chern–Simons form.**  With `C = g d(g⁻¹)`, the form
`trace (A ∧ dA + (2/3) A ∧ A ∧ A)` of `g⁻¹ A g + g⁻¹ dg` is that of `A`, less a third of
`trace (g⁻¹ dg)³` and less `d trace (A ∧ C)`. -/
theorem Connection.csFormOf_act (A : Connection I M (specialLinearMker n))
    (g : GaugeTransformation I M (specialLinearMker n)) :
    (g.act A).csFormOf (traceCLM n) (2 / 3) = A.csFormOf (traceCLM n) (2 / 3) -
      (1 / 3 : ℝ) • g.maurerCartan.cubicFormOf (traceCLM n) -
        Manifold.extDeriv I (A.pairForm g.invSL.maurerCartan) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v]
  set C := g.invSL.maurerCartan with hC
  have hC0 := g.invSL.isFlat_maurerCartan
  rw [← hC] at hC0
  have hd : ∀ (D : Connection I M (specialLinearMker n)) (a b : TangentSpace I x),
      Manifold.extDeriv I D.toFun x ![a, b] =
        D.curvature x ![a, b] - (D x ![a] * D x ![b] - D x ![b] * D x ![a]) := fun D a b => by
    rw [D.curvature_apply_pair]; abel
  have hCd : ∀ a b, C.curvature x ![a, b] = 0 := fun a b => by rw [hC0 x]; rfl
  have hθ : ∀ a, g.maurerCartan x ![a] = -((g x).adjugate * C x ![a] * g x) := fun a => by
    rw [GaugeTransformation.maurerCartan, g.act_apply_eq_conj_sub, ← hC]
    simp [Connection.trivial]
  simp only [Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, Connection.cubicFormOf_apply traceCLM_mul_comm,
    Connection.csFormOf_apply traceCLM_mul_comm, hd (g.act A), hd A, Connection.curvature_act,
    g.act_apply_eq_conj_sub, ← hC, hθ]
  rw [Connection.pairForm, Manifold.extDeriv_wedgeOne_apply_one _ A.smooth' C.smooth',
    hd A, hd A, hd A, hd C, hd C, hd C, hCd, hCd, hCd]
  simp only [mulForm_apply]
  have h1 := g.mul_adjugate_self x
  generalize (g x).adjugate = h at h1 ⊢
  generalize g x = c at h1 ⊢
  have conj : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, h * X * c * (h * Y * c) = h * (X * Y) * c :=
    fun X Y => by
      rw [← mul_assoc, ← mul_assoc (h * X * c), mul_assoc (h * X), h1, mul_one, mul_assoc h X Y]
  have ct : ∀ X : Matrix (Fin n) (Fin n) ℂ, traceCLM n (h * X * c) = traceCLM n X := fun X => by
    rw [traceCLM_mul_comm, ← mul_assoc, h1, one_mul]
  have cyc : ∀ X Y Z : Matrix (Fin n) (Fin n) ℂ,
      traceCLM n (X * (Y * Z)) = traceCLM n (Y * (Z * X)) := fun X Y Z => by
    rw [traceCLM_mul_comm, mul_assoc]
  generalize A x ![v 0] = a₁
  generalize A x ![v 1] = a₂
  generalize A x ![v 2] = a₃
  generalize C x ![v 0] = c₁
  generalize C x ![v 1] = c₂
  generalize C x ![v 2] = c₃
  generalize A.curvature x ![v 1, v 2] = f₁
  generalize A.curvature x ![v 0, v 2] = f₂
  generalize A.curvature x ![v 0, v 1] = f₃
  simp only [conj, ← mul_sub, ← sub_mul, ← mul_add, ← add_mul, mul_neg, neg_mul, neg_neg,
    map_neg, zero_sub, ct]
  simp only [mul_sub, sub_mul, map_sub, map_add, mul_assoc]
  simp only [cyc a₂, cyc c₂, cyc a₃, cyc c₃, traceCLM_mul_comm f₁ c₁, traceCLM_mul_comm f₂ c₂,
    traceCLM_mul_comm f₃ c₃]
  module

end Gauge

end

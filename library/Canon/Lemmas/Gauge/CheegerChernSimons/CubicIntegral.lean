/-
The integral of the cubic form of a connection on a three-manifold with boundary.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The cubic integral

For a flat connection for `SL(n, ℂ)` on a compact oriented three-manifold with boundary the
Cheeger–Chern–Simons value is the class of `-(1/6) ∫ trace (A ∧ A ∧ A)`.

## Main definitions

* `Gauge.GaugeTransformation.IsConstantAlongBoundary g`: the derivative of `g` vanishes on the
  vectors tangent to the boundary.
* `Gauge.cubicIntegral o A`: the integral of `trace (A ∧ A ∧ A)`.

## Main results

* `Gauge.cubicIntegral_act`: its change under gauge transformations.
* `Gauge.cubicIntegral_maurerCartan_mulSL`: additivity in the gauge transformation.
* `Gauge.cubicIntegral_maurerCartan_of_blockTriangular`: vanishing for triangular maps.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ}

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The differential of a product. -/
theorem GaugeTransformation.differentialForm_mulSL
    (g h : GaugeTransformation I M (specialLinearMker n)) (x : M) (v : TangentSpace I x) :
    (g.mulSL h).differentialForm x ![v] =
      g.differentialForm x ![v] * h x + g x * h.differentialForm x ![v] := by
  have hm := congrArg (fun T : TangentSpace I x →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v)
    ((g.smooth'.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.mul'
      (h.smooth'.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv
  rw [differentialForm_apply, differentialForm_apply, differentialForm_apply, add_comm]
  exact hm

/-- The differential of a smooth function of `g`. -/
theorem GaugeTransformation.differentialForm_comp {m : ℕ}
    (g : GaugeTransformation I M (specialLinearMker n))
    (f : GaugeTransformation I M (specialLinearMker m))
    {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ} (he : ∀ y, f y = Φ (g y))
    {x : M} (hΦ : DifferentiableAt ℝ Φ (g x)) (v : TangentSpace I x) :
    f.differentialForm x ![v] = fderiv ℝ Φ (g x) (g.differentialForm x ![v]) := by
  have hm := congrArg (fun T : TangentSpace I x →L[ℝ] Matrix (Fin m) (Fin m) ℂ => T v)
    (hΦ.hasFDerivAt.hasMFDerivAt.comp x
      (g.smooth'.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv
  rw [differentialForm_apply, differentialForm_apply, show f.toFun = Φ ∘ g.toFun from funext he]
  exact hm

/-- An entry which is constant has derivative zero. -/
theorem GaugeTransformation.differentialForm_entry_eq_zero
    (g : GaugeTransformation I M (specialLinearMker n)) {i j : Fin n} {c : ℂ}
    (hc : ∀ y, g y i j = c) (x : M) (v : TangentSpace I x) :
    g.differentialForm x ![v] i j = 0 := by
  let e : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have hm := (e.hasFDerivAt.hasMFDerivAt.comp x
      (g.smooth'.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv
  rw [show (e : Matrix (Fin n) (Fin n) ℂ → ℂ) ∘ g.toFun = fun _ => c from funext hc,
    mfderiv_const] at hm
  rw [differentialForm_apply]
  exact (congrArg (fun T : TangentSpace I x →L[ℝ] ℂ => T v) hm).symm

/-- The cubic form of a connection is smooth. -/
theorem Connection.isSmoothForm_cubicFormOf (A : Connection I M (specialLinearMker n)) :
    Manifold.IsSmoothForm I (A.cubicFormOf (traceCLM n)) :=
  Manifold.IsSmoothForm.clm_comp (L := fun _ => traceCLM n) contMDiff_const
    (A.smooth'.wedgeOne _ (A.smooth'.wedgeOne _ A.smooth'))

theorem Connection.isSmoothForm_pairForm (A C : Connection I M (specialLinearMker n)) :
    Manifold.IsSmoothForm I (A.pairForm C) :=
  A.smooth'.wedgeOne _ C.smooth'

/-- The cubic form of a connection with upper triangular values vanishes. -/
theorem Connection.cubicFormOf_eq_zero_of_blockTriangular {α : Type*} [LinearOrder α]
    {b : Fin n → α} (hb : Function.Injective b) (A : Connection I M (specialLinearMker n))
    (h : ∀ (x : M) (v : TangentSpace I x), (A x ![v]).BlockTriangular b) :
    A.cubicFormOf (traceCLM n) = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v, A.cubicFormOf_apply traceCLM_mul_comm, traceCLM_apply]
  have hdiag : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ}, X.BlockTriangular b → Y.BlockTriangular b →
      ∀ i, (X * Y) i i = X i i * Y i i := fun {X Y} hX hY i => by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne (hb.ne hk) with h1 | h1
      · rw [hX h1, zero_mul]
      · rw [hY h1, mul_zero]
    · simp
  have hz : (A x ![v 0] * (A x ![v 1] * A x ![v 2] - A x ![v 2] * A x ![v 1])).trace = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, hdiag (h x _) (((h x _).mul (h x _)).sub ((h x _).mul (h x _))) i,
      Matrix.sub_apply, hdiag (h x _) (h x _) i, hdiag (h x _) (h x _) i, mul_comm (A x ![v 2] i i),
      sub_self, mul_zero]
  rw [hz, smul_zero]
  rfl

/-- The cubic form of a map that is triangular in a fixed order vanishes. -/
theorem GaugeTransformation.cubicFormOf_maurerCartan_eq_zero_of_blockTriangular {α : Type*}
    [LinearOrder α] {b : Fin n → α} (hb : Function.Injective b)
    (g : GaugeTransformation I M (specialLinearMker n)) (h : ∀ x, (g x).BlockTriangular b) :
    g.maurerCartan.cubicFormOf (traceCLM n) = 0 := by
  refine Connection.cubicFormOf_eq_zero_of_blockTriangular hb _ fun x v => ?_
  rw [GaugeTransformation.maurerCartan_apply]
  refine Matrix.BlockTriangular.mul ?_ fun i j hij =>
    g.differentialForm_entry_eq_zero (fun y => h y hij) x v
  have : Invertible (g x) :=
    ⟨(g x).adjugate, g.adjugate_mul_self x, g.mul_adjugate_self x⟩
  have h' := Matrix.blockTriangular_inv_of_blockTriangular (h x)
  rwa [Matrix.inv_eq_left_inv (g.adjugate_mul_self x)] at h'

end Calculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The derivative of `g` vanishes on the vectors tangent to the boundary: its restriction to
the boundary is locally constant. -/
def GaugeTransformation.IsConstantAlongBoundary
    (g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)) : Prop :=
  ∀ x ∈ (𝓡∂ 3).boundary M, ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
    g.differentialForm x ![v] = 0

namespace GaugeTransformation.IsConstantAlongBoundary

variable {g h : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)}

theorem mulSL (hg : g.IsConstantAlongBoundary) (hh : h.IsConstantAlongBoundary) :
    (g.mulSL h).IsConstantAlongBoundary := fun x hx v hv => by
  refine (differentialForm_mulSL g h x v).trans ?_
  erw [hg x hx v hv, hh x hx v hv]
  rw [zero_mul, mul_zero, add_zero]

theorem invSL (hg : g.IsConstantAlongBoundary) : g.invSL.IsConstantAlongBoundary :=
  fun x hx v hv => by
    refine (differentialForm_invSL g x v).trans ?_
    erw [hg x hx v hv]
    rw [mul_zero, zero_mul, neg_zero]

/-- A smooth function of a map constant along the boundary is constant along it. -/
theorem comp {m : ℕ} (hg : g.IsConstantAlongBoundary)
    {f : GaugeTransformation (𝓡∂ 3) M (specialLinearMker m)}
    {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ} (he : ∀ y, f y = Φ (g y))
    (hΦ : ∀ y, DifferentiableAt ℝ Φ (g y)) : f.IsConstantAlongBoundary := fun x hx v hv => by
  rw [g.differentialForm_comp f he (hΦ x) v, hg x hx v hv, map_zero]

end GaugeTransformation.IsConstantAlongBoundary

variable [T2Space M]

/-- The integral of `trace (A ∧ A ∧ A)`. -/
def cubicIntegral [SigmaCompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (A : Connection (𝓡∂ 3) M (specialLinearMker n)) : ℂ :=
  Manifold.integral (𝓡∂ 3) o (A.cubicFormOf (traceCLM n))

theorem cubicIntegral_congr [SigmaCompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    {A B : Connection (𝓡∂ 3) M (specialLinearMker n)} (h : A.toFun = B.toFun) :
    cubicIntegral o A = cubicIntegral o B := by
  unfold cubicIntegral Connection.cubicFormOf
  rw [h]

/-- For a flat connection the Cheeger–Chern–Simons value is `-1/6` of the cubic integral. -/
theorem Connection.IsFlat.cheegerChernSimons_eq [SigmaCompactSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {A : Connection (𝓡∂ 3) M (specialLinearMker n)}
    (hA : A.IsFlat) :
    cheegerChernSimons o A = QuotientAddGroup.mk (-(1 / 6) * cubicIntegral o A) := by
  have hf : chernSimons.form A = fun x => (2 / 3 - 1 : ℝ) • A.cubicFormOf (traceCLM n) x :=
    funext fun x => hA.csFormOf_eq (traceCLM n) (2 / 3) x
  rw [cheegerChernSimons, chernSimons, hf, integral_const_smul, cubicIntegral]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

variable [CompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)

/-- **The change of the cubic integral under a gauge transformation.** -/
theorem cubicIntegral_act {A : Connection (𝓡∂ 3) M (specialLinearMker n)} (hA : A.IsFlat)
    (g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n))
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M, ∀ u v : EuclideanSpace ℝ (Fin 3), u 0 = 0 → v 0 = 0 →
      (A x ![u] * g.invSL.maurerCartan x ![v]).trace = 0) :
    cubicIntegral o (g.act A) = cubicIntegral o A + cubicIntegral o g.maurerCartan := by
  have h3 : 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  set η := A.pairForm g.invSL.maurerCartan
  have hη : Manifold.IsSmoothForm (𝓡∂ 3) η := A.isSmoothForm_pairForm _
  have h0 : Manifold.integral (𝓡∂ 3) o (Manifold.extDeriv (𝓡∂ 3) η) = 0 :=
    Manifold.integral_extDeriv_eq_zero_of_tangential o hη fun x hx w hw => by
      rw [show w = ![w 0, w 1] by funext i; fin_cases i <;> rfl]
      exact (A.pairForm_apply _ x _ _).trans (by
        rw [hb x hx _ _ (hw 0) (hw 1), hb x hx _ _ (hw 1) (hw 0), sub_zero])
  rw [cubicIntegral, hA.cubicFormOf_act g]
  show Manifold.integral (𝓡∂ 3) o (fun x => (A.cubicFormOf (traceCLM n) +
    g.maurerCartan.cubicFormOf (traceCLM n)) x +
      ((3 : ℝ) • Manifold.extDeriv (𝓡∂ 3) η) x) = _
  rw [Manifold.integral_add_of_continuousInCharts (𝓡∂ 3) o
      (A.isSmoothForm_cubicFormOf.add g.maurerCartan.isSmoothForm_cubicFormOf).continuousInCharts
      (hη.extDeriv.const_smul (c := (3 : ℝ))).continuousInCharts h3,
    show Manifold.integral (𝓡∂ 3) o ((3 : ℝ) • Manifold.extDeriv (𝓡∂ 3) η) = 0 from
      (integral_const_smul o 3 _).trans (by rw [h0, smul_zero]), add_zero]
  exact Manifold.integral_add_of_continuousInCharts (𝓡∂ 3) o
    A.isSmoothForm_cubicFormOf.continuousInCharts
    g.maurerCartan.isSmoothForm_cubicFormOf.continuousInCharts h3

/-- **The cubic integral of `g⁻¹ dg` is additive.** -/
theorem cubicIntegral_maurerCartan_mulSL
    {g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)} (hg : g.IsConstantAlongBoundary)
    (h : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)) :
    cubicIntegral o (g.mulSL h).maurerCartan =
      cubicIntegral o g.maurerCartan + cubicIntegral o h.maurerCartan := by
  have he : (g.mulSL h).maurerCartan.toFun = (h.act g.maurerCartan).toFun := by
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [show w = ![w 0] by funext i; fin_cases i; rfl, GaugeTransformation.maurerCartan_apply,
      GaugeTransformation.act_apply, GaugeTransformation.maurerCartan_apply,
      GaugeTransformation.differentialForm_mulSL, GaugeTransformation.mulSL_apply,
      Matrix.adjugate_mul_distrib]
    simp only [mul_add, mul_assoc]
    rw [← mul_assoc (g x).adjugate (g x) (h.differentialForm x ![w 0]), g.adjugate_mul_self,
      one_mul]
  rw [cubicIntegral_congr o he]
  refine cubicIntegral_act o g.isFlat_maurerCartan h fun x hx u v hu _ => ?_
  have hu' : g.maurerCartan x ![u] = 0 := by
    refine (GaugeTransformation.maurerCartan_apply g x u).trans ?_
    erw [hg x hx u hu]
    rw [mul_zero]
  erw [hu']
  rw [zero_mul, Matrix.trace_zero]

/-- The cubic integral vanishes for maps which are triangular in a fixed order. -/
theorem cubicIntegral_maurerCartan_of_blockTriangular {α : Type*} [LinearOrder α]
    {b : Fin n → α} (hb : Function.Injective b)
    (g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n))
    (h : ∀ x, (g x).BlockTriangular b) : cubicIntegral o g.maurerCartan = 0 := by
  have hz := g.cubicFormOf_maurerCartan_eq_zero_of_blockTriangular hb h
  rw [cubicIntegral, hz]
  have h0 := integral_const_smul o (0 : ℝ)
    (g.maurerCartan.cubicFormOf (traceCLM n))
  simp only [zero_smul] at h0
  exact h0

end Gauge

end

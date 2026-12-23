/-
Integrals of the cubic trace form of a map to the special linear group over chains.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryReduction
import Canon.Lemmas.Geometry.Manifold.ChainStokes

/-!
# The cubic trace form on smooth chains

For a smooth map `g` to `SL(n, ℂ)` the integrals of `trace (g⁻¹ dg)³` over smooth chains are
natural, invariant under constant left factors, additive in `g` on cycles, and zero for triangular
maps.

## Main definitions

* `Gauge.GaugeTransformation.comap`: a gauge transformation composed with a smooth map.
* `Gauge.cubicPeriod`: the complex integral over chains.

## Main results

* `Gauge.cubicPeriod_mulSL`: additivity on cycles.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- A gauge transformation composed with a smooth map. -/
def GaugeTransformation.comap (g : GaugeTransformation J N (specialLinearMker n)) {f : M → N}
    (hf : ContMDiff I J ∞ f) : GaugeTransformation I M (specialLinearMker n) :=
  .ofDet (fun x => g (f x)) (g.smooth'.comp hf) fun x => g.det_eq_one (f x)

@[simp]
theorem GaugeTransformation.comap_apply (g : GaugeTransformation J N (specialLinearMker n))
    {f : M → N} (hf : ContMDiff I J ∞ f) (x : M) : g.comap hf x = g (f x) := rfl

/-- A real component of the cubic form of `g⁻¹ dg`. -/
def realCubicForm (L : ℂ →L[ℝ] ℝ) (g : GaugeTransformation I M (specialLinearMker n)) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
  L.compContinuousAlternatingMap (g.maurerCartan.cubicFormOf (traceCLM n) x)

theorem isSmoothForm_realCubicForm (L : ℂ →L[ℝ] ℝ)
    (g : GaugeTransformation I M (specialLinearMker n)) :
    Manifold.IsSmoothForm I (realCubicForm L g) :=
  Manifold.IsSmoothForm.clm_comp (L := fun _ => L) contMDiff_const
    g.maurerCartan.isSmoothForm_cubicFormOf

/-- The values of a component of the cubic form. -/
theorem realCubicForm_apply (L : ℂ →L[ℝ] ℝ) (g : GaugeTransformation I M (specialLinearMker n))
    (x : M) (v : Fin 3 → TangentSpace I x) :
    realCubicForm L g x v = L ((3 : ℝ) • (g.maurerCartan x ![v 0] *
      (g.maurerCartan x ![v 1] * g.maurerCartan x ![v 2] -
        g.maurerCartan x ![v 2] * g.maurerCartan x ![v 1])).trace) := by
  rw [← traceCLM_apply, ← g.maurerCartan.cubicFormOf_apply traceCLM_mul_comm x (v 0) (v 1) (v 2),
    ← eq_vecCons_three v]
  rfl

/-- The cubic form of a composite is the pull-back. -/
theorem realCubicForm_comap (L : ℂ →L[ℝ] ℝ) (g : GaugeTransformation J N (specialLinearMker n))
    {f : M → N} (hf : ContMDiff I J ∞ f) :
    realCubicForm L (g.comap hf) = Manifold.pullback I J f (realCubicForm L g) := by
  have hθ : ∀ x (v : TangentSpace I x),
      (g.comap hf).maurerCartan x ![v] = g.maurerCartan (f x) ![mfderiv I J f x v] := by
    intro x v
    rw [GaugeTransformation.maurerCartan_apply, GaugeTransformation.maurerCartan_apply,
      GaugeTransformation.differentialForm_apply, GaugeTransformation.differentialForm_apply]
    refine congrArg ((g (f x)).adjugate * ·) ?_
    exact congrArg (fun T : TangentSpace I x →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v)
      (mfderiv_comp (I' := J) (I'' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (g := g.toFun) x
        (g.smooth'.mdifferentiableAt (by simp) (x := f x))
        ((hf x).mdifferentiableAt (by simp)))
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, realCubicForm_apply, realCubicForm_apply]
  simp only [hθ]

/-- Equal Maurer–Cartan forms give equal cubic forms. -/
theorem realCubicForm_congr (L : ℂ →L[ℝ] ℝ) {g g' : GaugeTransformation I M (specialLinearMker n)}
    (h : ∀ x v, g.maurerCartan x ![v] = g'.maurerCartan x ![v]) :
    realCubicForm L g = realCubicForm L g' := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [realCubicForm_apply, h]

/-- A constant left factor does not change the Maurer–Cartan form. -/
theorem maurerCartan_const_mulSL {a g b : GaugeTransformation I M (specialLinearMker n)}
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : ∀ x, a x = A) (hb : ∀ x, b x = a.mulSL g x) (x : M)
    (v : TangentSpace I x) : b.maurerCartan x ![v] = g.maurerCartan x ![v] := by
  have hd : a.differentialForm x ![v] = 0 :=
    Matrix.ext fun i j => a.differentialForm_entry_eq_zero (c := A i j) (fun y => by rw [ha y]) x v
  have he : b.differentialForm x ![v] = (a.mulSL g).differentialForm x ![v] := by
    rw [GaugeTransformation.differentialForm_apply, GaugeTransformation.differentialForm_apply,
      show b.toFun = (a.mulSL g).toFun from funext hb]
  rw [GaugeTransformation.maurerCartan_apply, GaugeTransformation.maurerCartan_apply, hb, he,
    GaugeTransformation.differentialForm_mulSL, hd, zero_mul, zero_add,
    GaugeTransformation.mulSL_apply, Matrix.adjugate_mul_distrib, mul_assoc,
    ← mul_assoc (a x).adjugate, a.adjugate_mul_self, one_mul]

/-- The integral of `trace (g⁻¹ dg)³` over smooth chains. -/
def cubicPeriod (g : GaugeTransformation I M (specialLinearMker n)) :
    (Manifold.SmoothSimplex I M 3 →₀ ℤ) →+ ℂ :=
  AddMonoidHom.mk'
    (fun c => ⟨Manifold.chainIntegral I (realCubicForm Complex.reCLM g) c,
      Manifold.chainIntegral I (realCubicForm Complex.imCLM g) c⟩)
    fun c d => Complex.ext (map_add _ c d) (map_add _ c d)

/-- Integrals with equal components are equal. -/
theorem cubicPeriod_congr {g : GaugeTransformation I M (specialLinearMker n)}
    {g' : GaugeTransformation J N (specialLinearMker n)} {c : Manifold.SmoothSimplex I M 3 →₀ ℤ}
    {d : Manifold.SmoothSimplex J N 3 →₀ ℤ}
    (h : ∀ L : ℂ →L[ℝ] ℝ, Manifold.chainIntegral I (realCubicForm L g) c =
      Manifold.chainIntegral J (realCubicForm L g') d) :
    cubicPeriod g c = cubicPeriod g' d :=
  Complex.ext (h _) (h _)

/-- **Naturality.** -/
theorem cubicPeriod_comap (g : GaugeTransformation J N (specialLinearMker n)) {f : M → N}
    (hf : ContMDiff I J ∞ f) (c : Manifold.SmoothSimplex I M 3 →₀ ℤ) :
    cubicPeriod (g.comap hf) c = cubicPeriod g (Manifold.pushChain hf 3 c) :=
  cubicPeriod_congr fun L => by rw [realCubicForm_comap, Manifold.chainIntegral_pushChain hf]

/-- The integrals vanish when the cubic form does. -/
theorem cubicPeriod_eq_zero {g : GaugeTransformation I M (specialLinearMker n)}
    (h : g.maurerCartan.cubicFormOf (traceCLM n) = 0) (c : Manifold.SmoothSimplex I M 3 →₀ ℤ) :
    cubicPeriod g c = 0 := by
  have h0 : ∀ L, realCubicForm L g = 0 := fun L => by
    funext x
    rw [realCubicForm, h]
    exact ContinuousAlternatingMap.ext fun v => map_zero L
  exact Complex.ext (by simp [cubicPeriod, h0, Manifold.chainIntegral_zero])
    (by simp [cubicPeriod, h0, Manifold.chainIntegral_zero])

/-- The integrals of a triangular map vanish. -/
theorem cubicPeriod_of_blockTriangular {α : Type*} [LinearOrder α] {b : Fin n → α}
    (hb : Function.Injective b) (g : GaugeTransformation I M (specialLinearMker n))
    (h : ∀ x, (g x).BlockTriangular b) (c : Manifold.SmoothSimplex I M 3 →₀ ℤ) :
    cubicPeriod g c = 0 :=
  cubicPeriod_eq_zero (g.cubicFormOf_maurerCartan_eq_zero_of_blockTriangular hb h) c

/-- **Additivity on cycles.** -/
theorem cubicPeriod_mulSL (g h : GaugeTransformation I M (specialLinearMker n))
    {z : Manifold.SmoothSimplex I M 3 →₀ ℤ} (hz : Manifold.chainBoundary 2 z = 0) :
    cubicPeriod (g.mulSL h) z = cubicPeriod g z + cubicPeriod h z := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, Manifold.chainIntegral I (realCubicForm L (g.mulSL h)) z =
      Manifold.chainIntegral I (realCubicForm L g) z +
        Manifold.chainIntegral I (realCubicForm L h) z := by
    intro L
    have he : ∀ x v, (g.mulSL h).maurerCartan x ![v] = h.act g.maurerCartan x ![v] := fun x v => by
      rw [GaugeTransformation.maurerCartan, GaugeTransformation.act_mulSL_apply]
      rfl
    set η := g.maurerCartan.pairForm h.invSL.maurerCartan
    have hη : Manifold.IsSmoothForm I η := g.maurerCartan.isSmoothForm_pairForm _
    have hLη : Manifold.IsSmoothForm I fun x => L.compContinuousAlternatingMap (η x) :=
      Manifold.IsSmoothForm.clm_comp (L := fun _ => L) contMDiff_const hη
    have hform : realCubicForm L (g.mulSL h) = (realCubicForm L g + realCubicForm L h) +
        (3 : ℝ) • Manifold.extDeriv I (fun x => L.compContinuousAlternatingMap (η x)) := by
      funext x
      refine ContinuousAlternatingMap.ext fun v => ?_
      have hc := congrArg (fun T : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ => L (T x v))
        (g.isFlat_maurerCartan.cubicFormOf_act h)
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply,
        Manifold.extDeriv_comp_continuousLinearMap L hη x]
      rw [realCubicForm_apply, he, he, he,
        ← traceCLM_apply,
        ← (h.act g.maurerCartan).cubicFormOf_apply traceCLM_mul_comm x (v 0) (v 1) (v 2),
        ← eq_vecCons_three v]
      refine hc.trans ?_
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, map_add, map_smul]
      rfl
    rw [hform, Manifold.chainIntegral_add ((isSmoothForm_realCubicForm L g).add
        (isSmoothForm_realCubicForm L h)) (hLη.extDeriv.const_smul (c := (3 : ℝ))),
      Manifold.chainIntegral_add (isSmoothForm_realCubicForm L g) (isSmoothForm_realCubicForm L h),
      Manifold.chainIntegral_const_smul, Manifold.chainIntegral_extDeriv_three hLη, hz, map_zero,
      mul_zero, add_zero]
  exact Complex.ext (key _) (key _)

end Gauge

end

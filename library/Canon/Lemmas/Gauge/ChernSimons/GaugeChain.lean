/-
The Chern–Simons form under gauge transformations on three-cycles.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods
import Canon.Lemmas.Gauge.ChernSimons.GaugeLaw

/-!
# The Chern–Simons form on three-cycles

The Chern–Simons form is natural, and on three-cycles it changes under a gauge transformation `g` by
a third of the cubic form of `g⁻¹ dg`.

## Main definitions

* `Gauge.Connection.comap`: the pull-back of a connection.

## Main results

* `Gauge.chainIntegral_csFormOf_act`: the transformation law on cycles.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A component of the Chern–Simons form is smooth. -/
theorem Connection.isSmoothForm_csFormOf_comp (L : ℂ →L[ℝ] ℝ)
    (A : Connection I M (specialLinearMker n)) (κ : ℝ) :
    Manifold.IsSmoothForm I (A.csFormOf (L.comp (traceCLM n)) κ) :=
  Manifold.IsSmoothForm.clm_comp (L := fun _ => L.comp (traceCLM n)) contMDiff_const
    ((A.smooth'.wedgeOne _ A.smooth'.extDeriv).add
      ((A.smooth'.wedgeOne _ (A.smooth'.wedgeOne _ A.smooth')).const_smul κ))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {f : M → N}

/-- The pull-back of a connection along a smooth map. -/
def Connection.comap {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    (A : Connection J N G) (hf : ContMDiff I J ∞ f) : Connection I M G where
  toFun := Manifold.pullback I J f A.toFun
  smooth' := A.smooth'.pullback hf
  mem_lieAlgebra' x _ := A.mem_lieAlgebra' (f x) _

/-- The Chern–Simons form is natural. -/
theorem Connection.csFormOf_comap (A : Connection J N (specialLinearMker n))
    (hf : ContMDiff I J ∞ f) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ) :
    (A.comap hf).csFormOf τ κ = Manifold.pullback I J f (A.csFormOf τ κ) := by
  set m := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)
  have h : (A.comap hf).toFun = Manifold.pullback I J f A.toFun := rfl
  have h1 : Manifold.wedgeOne I m (A.comap hf).toFun (Manifold.extDeriv I (A.comap hf).toFun) +
      κ • Manifold.wedgeOne I m (A.comap hf).toFun
        (Manifold.wedgeOne I m (A.comap hf).toFun (A.comap hf).toFun) = Manifold.pullback I J f
          (Manifold.wedgeOne J m A.toFun (Manifold.extDeriv J A.toFun) +
            κ • Manifold.wedgeOne J m A.toFun (Manifold.wedgeOne J m A.toFun A.toFun)) := by
    rw [h, Manifold.extDeriv_pullback A.smooth' hf, ← Manifold.pullback_wedgeOne,
      ← Manifold.pullback_wedgeOne, ← Manifold.pullback_wedgeOne]
    rfl
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (fun θ : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
    τ (θ x v)) h1

/-- **The transformation law of the Chern–Simons form on three-cycles.** -/
theorem chainIntegral_csFormOf_act (L : ℂ →L[ℝ] ℝ) (A : Connection I M (specialLinearMker n))
    (g : GaugeTransformation I M (specialLinearMker n)) {z : Manifold.SmoothSimplex I M 3 →₀ ℤ}
    (hz : Manifold.chainBoundary 2 z = 0) :
    Manifold.chainIntegral I ((g.act A).csFormOf (L.comp (traceCLM n)) (2 / 3)) z =
      Manifold.chainIntegral I (A.csFormOf (L.comp (traceCLM n)) (2 / 3)) z -
        1 / 3 * Manifold.chainIntegral I (realCubicForm L g) z := by
  set η := A.pairForm g.invSL.maurerCartan
  have hη : Manifold.IsSmoothForm I η := A.isSmoothForm_pairForm _
  have hLη : Manifold.IsSmoothForm I fun x => L.compContinuousAlternatingMap (η x) :=
    Manifold.IsSmoothForm.clm_comp (L := fun _ => L) contMDiff_const hη
  have hform : A.csFormOf (L.comp (traceCLM n)) (2 / 3) =
      (g.act A).csFormOf (L.comp (traceCLM n)) (2 / 3) + (1 / 3 : ℝ) • realCubicForm L g +
        Manifold.extDeriv I (fun x => L.compContinuousAlternatingMap (η x)) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hc := congrArg (fun T : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ => L (T x v))
      (A.csFormOf_act g)
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      map_sub, map_smul, Manifold.extDeriv_comp_continuousLinearMap L hη x] at hc ⊢
    exact (sub_eq_iff_eq_add.1 (sub_eq_iff_eq_add.1 hc.symm)).trans (add_right_comm _ _ _)
  rw [hform, Manifold.chainIntegral_add (((g.act A).isSmoothForm_csFormOf_comp L _).add
      ((isSmoothForm_realCubicForm L g).const_smul (c := (1 / 3 : ℝ)))) hLη.extDeriv,
    Manifold.chainIntegral_add ((g.act A).isSmoothForm_csFormOf_comp L _)
      ((isSmoothForm_realCubicForm L g).const_smul (c := (1 / 3 : ℝ))),
    Manifold.chainIntegral_const_smul, Manifold.chainIntegral_extDeriv_three hLη, hz, map_zero]
  ring

end Gauge

end

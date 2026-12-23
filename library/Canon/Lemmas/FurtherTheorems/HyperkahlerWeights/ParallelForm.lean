/-
A parallel complex two-form on a Kähler manifold is holomorphic and closed.
-/
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.ComplexConnection
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Parallel two-forms on Kähler manifolds

A real bilinear form `B` on a complex vector space is the real part of `B (u, v) - i B (u, i v)`,
which is complex linear in `v`.  If multiplication by `i` and a field of forms `B` are parallel for
a metric and these complex forms are those of a form of type `(2, 0)`, then this form is
holomorphic and closed.

## Main results

* `FurtherTheorems.HyperkahlerWeights.contDiffOn_twoFormInChart`: a form of type `(2, 0)` that is
  complex differentiable at the centre of every chart is holomorphic.
* `FurtherTheorems.HyperkahlerWeights.isHolomorphicSymplecticForm`: a nondegenerate parallel form is a
  holomorphic symplectic form.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Manifold Riemannian RozanskyWitten

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights

variable {m : ℕ}

section Local

variable {B : Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ} {c : Coord m}
  {C : Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- The form that is complex linear in the second argument and has the real part `B`. -/
def complexForm (B : Coord m →L[ℝ] Coord m →L[ℝ] ℝ) (u v : Coord m) : ℂ :=
  B u v - I * B u (I • v)

/-- The complex form of a parallel form is parallel. -/
theorem hasFDerivAt_complexForm (hB : DifferentiableAt ℝ B c)
    (hpar : ∀ w u v, fderiv ℝ B c w u v = B c (C w u) v + B c u (C w v)) (u v : Coord m) :
    ∃ D : Coord m →L[ℝ] ℂ, HasFDerivAt (fun z => complexForm (B z) u v) D c ∧
      ∀ w, D w = complexForm (B c) (C w u) v + complexForm (B c) u (C w v) := by
  have h1 := fun a : Coord m => (hB.hasFDerivAt.clm_apply (hasFDerivAt_const u c)).clm_apply
    (hasFDerivAt_const a c)
  refine ⟨_, (Complex.ofRealCLM.hasFDerivAt.comp c (h1 v)).sub
    ((Complex.ofRealCLM.hasFDerivAt.comp c (h1 (I • v))).const_smul I), fun w => ?_⟩
  simp [complexForm, hpar]
  ring

end Local

section Differentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function with values in two-forms is complex differentiable if its values are. -/
theorem differentiableAt_twoForm {f : E → Coord m [⋀^Fin 2]→L[ℂ] ℂ} {z : E}
    (h : ∀ u v, DifferentiableAt ℂ (fun y => f y ![u, v]) z) : DifferentiableAt ℂ f z := by
  let L : (Coord m [⋀^Fin 2]→L[ℂ] ℂ) →ₗ[ℂ] Fin m → Fin m → ℂ :=
    { toFun := fun s a b => twoFormMatrix s a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun s t hst => twoFormMatrix_injective hst)
  have h1 : f = fun y => R.toContinuousLinearMap (L (f y)) :=
    funext fun y => (LinearMap.congr_fun hR (f y)).symm
  rw [h1]
  exact R.toContinuousLinearMap.differentiableAt.comp z
    (differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => h _ _)

end Differentiability

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- A two-form that is complex differentiable at the centre of every chart is holomorphic. -/
theorem contDiffOn_twoFormInChart
    (h : ∀ x : X, DifferentiableAt ℂ (twoFormInChart x σ) (extChartAt 𝓘(ℂ, Coord m) x x)) (a : X) :
    ContDiffOn ℂ ω (twoFormInChart a σ) (extChartAt 𝓘(ℂ, Coord m) a).target := by
  refine StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn
    (isOpen_extChartAt_target a) fun z hz => DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨x, hx⟩ : ∃ x, (extChartAt 𝓘(ℂ, Coord m) a).symm z = x := ⟨_, rfl⟩
  have hax : z ∈ chartOverlap a x := hx ▸ mem_chartOverlap_self hz
  have hc : chartChange a x z = extChartAt 𝓘(ℂ, Coord m) x x := by
    show extChartAt 𝓘(ℂ, Coord m) x ((extChartAt 𝓘(ℂ, Coord m) a).symm z) = _
    rw [hx]
  have h1 : DifferentiableAt ℂ (fun y => twoFormInChart x σ (chartChange a x y)) z :=
    DifferentiableAt.comp (g := twoFormInChart x σ) z (by rw [hc]; exact h x)
      ((contDiffAt_chartChange hax).differentiableAt (by simp))
  have h2 := (contDiffAt_chartDeriv hax).differentiableAt (by simp)
  refine differentiableAt_twoForm fun u v => ?_
  refine DifferentiableAt.congr_of_eventuallyEq (f := fun y => ∑ p, ∑ q,
    chartChangeDeriv a x y u p * twoFormMatrix (twoFormInChart x σ (chartChange a x y)) p q *
      chartChangeDeriv a x y v q) ?_ ?_
  · have hu : ∀ (w : Coord m) (p : Fin m),
        DifferentiableAt ℂ (fun y => chartChangeDeriv a x y w p) z :=
      fun w p => (EuclideanSpace.proj p : Coord m →L[ℂ] ℂ).differentiableAt.comp z
        (h2.clm_apply (differentiableAt_const w))
    refine DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((hu u p).mul ?_).mul (hu v q)
    exact (ContinuousAlternatingMap.apply ℂ (Coord m) ℂ ![EuclideanSpace.single p (1 : ℂ),
      EuclideanSpace.single q (1 : ℂ)]).differentiableAt.comp z h1
  · refine Filter.eventually_of_mem ((isOpen_chartOverlap a x).mem_nhds hax) fun y hy => ?_
    refine (twoFormInChart_eq_chartChange hy _).trans (Eq.trans ?_ (twoForm_apply_eq _ _ _))
    congr 1
    funext i
    fin_cases i <;> rfl

variable {G B : X → Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ} (hG : IsChartMetric G)
  (hI : IsComplexParallel G)
  (hB : ∀ x : X, DifferentiableAt ℝ (B x) (extChartAt 𝓘(ℂ, Coord m) x x))
  (hpar : ∀ (x : X) (w u v : Coord m), fderiv ℝ (B x) (extChartAt 𝓘(ℂ, Coord m) x x) w u v =
    B x (extChartAt 𝓘(ℂ, Coord m) x x)
        (christoffel (G x) (extChartAt 𝓘(ℂ, Coord m) x x) w u) v +
      B x (extChartAt 𝓘(ℂ, Coord m) x x) u
        (christoffel (G x) (extChartAt 𝓘(ℂ, Coord m) x x) w v))
  (hσ : ∀ x : X, ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, Coord m) x x), ∀ u v,
    twoFormInChart x σ z ![u, v] = complexForm (B x z) u v)

include hG hI hB hpar hσ

/-- The derivative of a parallel form at the centre of a chart is complex linear. -/
theorem hasFDerivAt_twoForm (x : X) (u v : Coord m) :
    HasFDerivAt (fun z => twoFormInChart x σ z ![u, v])
      ((pairing (twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x))).flip v ∘L
          (symbols G x).flip u +
        pairing (twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x)) u ∘L (symbols G x).flip v)
      (extChartAt 𝓘(ℂ, Coord m) x x) := by
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_complexForm (C := symbols G x) (hB x)
    (fun w u v => by rw [hpar, hG.symbols_apply hI, hG.symbols_apply hI]) u v
  refine hasFDerivAt_of_restrictScalars ℝ
    (hD.congr_of_eventuallyEq ((hσ x).mono fun z hz => hz u v)) ?_
  ext w
  rw [hD', ← (hσ x).self_of_nhds, ← (hσ x).self_of_nhds]
  rfl

/-- A parallel form is complex differentiable at the centre of every chart. -/
theorem differentiableAt_twoFormInChart (x : X) :
    DifferentiableAt ℂ (twoFormInChart x σ) (extChartAt 𝓘(ℂ, Coord m) x x) :=
  differentiableAt_twoForm fun u v => (hasFDerivAt_twoForm hG hI hB hpar hσ x u v).differentiableAt

/-- The derivative of a parallel form is given by the symbols of the connection. -/
theorem fderiv_twoFormInChart (x : X) (w u v : Coord m) :
    fderiv ℂ (twoFormInChart x σ) (extChartAt 𝓘(ℂ, Coord m) x x) w ![u, v] =
      twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![symbols G x w u, v] +
        twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) ![u, symbols G x w v] := by
  have h1 := (ContinuousAlternatingMap.apply ℂ (Coord m) ℂ ![u, v]).hasFDerivAt.comp
    (extChartAt 𝓘(ℂ, Coord m) x x)
    (differentiableAt_twoFormInChart hG hI hB hpar hσ x).hasFDerivAt
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_twoForm hG hI hB hpar hσ x u v)) w

/-- **A nondegenerate parallel form of type `(2, 0)` is a holomorphic symplectic form.** -/
theorem isHolomorphicSymplecticForm
    (hnd : ∀ (x : X) (v : TangentSpace 𝓘(ℂ, Coord m) x), (∀ w, σ x ![v, w] = 0) → v = 0) :
    IsHolomorphicSymplecticForm σ := by
  refine ⟨⟨contDiffOn_twoFormInChart (differentiableAt_twoFormInChart hG hI hB hpar hσ), hnd⟩,
    fun x => ?_⟩
  have hD := fderiv_twoFormInChart hG hI hB hpar hσ x
  set s := twoFormInChart x σ (extChartAt 𝓘(ℂ, Coord m) x x) with hs
  have hsymm := hG.symbols_comm hI x
  have hskew : ∀ u v, s ![u, v] = -s ![v, u] := fun u v => by
    have h1 := s.toAlternatingMap.map_swap ![v, u] (show (0 : Fin 2) ≠ 1 by decide)
    refine Eq.trans (congrArg s ?_) h1
    funext i
    fin_cases i <;> simp
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have e0 : Fin.removeNth 0 v = ![v 1, v 2] := by funext i; fin_cases i <;> rfl
  have e1 : Fin.removeNth 1 v = ![v 0, v 2] := by funext i; fin_cases i <;> rfl
  have e2 : Fin.removeNth 2 v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, hD, hD, hD, hsymm (v 1) (v 0), hsymm (v 2) (v 0), hsymm (v 2) (v 1),
    hskew (v 1) (symbols G x (v 0) (v 2))]
  simp
  ring

end FurtherTheorems.HyperkahlerWeights

end

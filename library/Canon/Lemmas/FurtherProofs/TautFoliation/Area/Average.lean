/-
The integral along the lines of a cylinder of a function with a one-form.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TimeIntegral

/-!
# Averaged sections of a cylinder

Let `μ` be a one-form and `f` a function on the cylinder `S × ℝ`, with `f` zero at the time `-T` and
one at the time `T`.  The integral along the lines of `df ∧ μ` is a one-form on `S`, the mean of the
restrictions of `μ` to the levels of `f`.  Its exterior derivative is the integral along the lines
of `df ∧ dμ`, so it is non-negative where `f` grows in the direction of the kernel of `dμ`.

## Main definitions

* `FurtherProofs.TautFoliation.lineAverage f μ T`: the one-form.
* `FurtherProofs.TautFoliation.weightedAction f μ T`: the integral along the lines of `f μ`.

## Main results

* `FurtherProofs.TautFoliation.extDeriv_lineAverage`
* `FurtherProofs.TautFoliation.mfderiv_weightedAction`
-/

open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

open QuantisationTheory.BVBFV.SeamRegularisation (extDeriv_timeIntegral_add)

/-- The form `df ∧ μ` vanishes where the derivative of `f` does. -/
theorem differential_wedge_eq_zero {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {f : N → ℝ} {k : ℕ} {μ : (p : N) → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ} {p : N}
    (hf : HasMFDerivAt I 𝓘(ℝ) f p 0) :
    wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I f) μ p = 0 := by
  ext u
  rw [wedgeOne_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : differential I f p ![u i] = 0 := by
    rw [differential_apply hf.mdifferentiableAt, hf.mfderiv]
    rfl
  rw [h]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]

/-- The integral along the lines of the two-form `df ∧ μ`. -/
def lineAverage (f : S × ℝ → ℝ)
    (μ : (p : S × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) p [⋀^Fin 1]→L[ℝ] ℝ) (T : ℝ) :
    (x : S) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ :=
  timeIntegral (wedgeOne (𝓘(ℝ, E).prod 𝓘(ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
    (differential (𝓘(ℝ, E).prod 𝓘(ℝ)) f) μ) (-T) T

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- The integral along the lines of the one-form `f μ`. -/
def weightedAction (f : S × ℝ → ℝ)
    (μ : (p : S × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) p [⋀^Fin 1]→L[ℝ] ℝ) (T : ℝ) (x : S) : ℝ :=
  ∫ t in -T..T, f (x, t) * μ (x, t) fun _ => ((0, 1) : E × ℝ)

/-- The value of the integral along the lines of a two-form. -/
theorem timeIntegral_two {σ : (p : S × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : IsSmoothForm (𝓘(ℝ, E).prod 𝓘(ℝ)) σ) (a b : ℝ) (x : S) (v : E) :
    timeIntegral σ a b x (fun _ => v) =
      ∫ t in a..b, σ (x, t) ![((0, 1) : E × ℝ), ((v, 0) : E × ℝ)] := by
  refine (timeIntegral_apply (hσ.isSmoothFormOn (univ ×ˢ univ)) (mem_univ x) fun _ => v).trans
    (intervalIntegral.integral_congr fun t _ => congrArg (σ (x, t)) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- A two-form depends continuously on the time. -/
theorem continuous_two {σ : (p : S × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : IsSmoothForm (𝓘(ℝ, E).prod 𝓘(ℝ)) σ) (x : S) (v : E) :
    Continuous fun t : ℝ => σ (x, t) ![((0, 1) : E × ℝ), ((v, 0) : E × ℝ)] := by
  refine ((ContinuousAlternatingMap.apply ℝ E ℝ fun _ : Fin 1 => v).continuous.comp
    (continuous_timeInsertion (hσ.isSmoothFormOn (univ ×ˢ univ)) (mem_univ x))).congr fun t =>
      congrArg (σ (x, t)) (funext fun i => ?_)
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ E] {f : S × ℝ → ℝ}
  {μ : (p : S × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) p [⋀^Fin 1]→L[ℝ] ℝ} {T : ℝ}
  (hf : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f) (hμ : IsSmoothForm (𝓘(ℝ, E).prod 𝓘(ℝ)) μ)

include hf hμ

/-- The averaged form is smooth. -/
theorem isSmoothForm_lineAverage : IsSmoothForm 𝓘(ℝ, E) (lineAverage f μ T) :=
  (IsSmoothFormOn.timeIntegral isOpen_univ
    ((hμ.differential_wedge hf).isSmoothFormOn (univ ×ˢ univ)) (-T) T).isSmoothForm

omit [FiniteDimensional ℝ E] hμ in
/-- The function `1 - f` has the opposite averaged form. -/
theorem lineAverage_one_sub (x : S) :
    lineAverage (fun p => 1 - f p) μ T x = -lineAverage f μ T x := by
  rw [lineAverage, lineAverage, ← QuantisationTheory.BVBFV.SeamRegularisation.timeIntegral_neg]
  congr 1
  funext p
  ext v
  have hd : ∀ u, differential (𝓘(ℝ, E).prod 𝓘(ℝ)) (fun p => 1 - f p) p ![u] =
      -differential (𝓘(ℝ, E).prod 𝓘(ℝ)) f p ![u] := fun u => by
    have hfp := hf.mdifferentiable (by simp) p
    have h := (hasMFDerivAt_const (I := 𝓘(ℝ, E).prod 𝓘(ℝ)) (I' := 𝓘(ℝ)) (1 : ℝ) p).sub
      hfp.hasMFDerivAt
    rw [differential_apply hfp]
    refine (differential_apply h.mdifferentiableAt u).trans ?_
    exact (congrArg (fun L : E × ℝ →L[ℝ] ℝ => L u) h.mfderiv).trans (zero_sub (G := ℝ) _)
  rw [wedgeOne_apply, ContinuousAlternatingMap.neg_apply, wedgeOne_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd]
  simp

/-- **The exterior derivative of the averaged form** is the integral of `df ∧ dμ`. -/
theorem extDeriv_lineAverage {x : S}
    (h0 : HasMFDerivAt (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ) f (x, -T) 0)
    (h1 : HasMFDerivAt (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ) f (x, T) 0) :
    extDeriv 𝓘(ℝ, E) (lineAverage f μ T) x =
      timeIntegral (wedgeOne (𝓘(ℝ, E).prod 𝓘(ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
        (differential (𝓘(ℝ, E).prod 𝓘(ℝ)) f) (extDeriv (𝓘(ℝ, E).prod 𝓘(ℝ)) μ)) (-T) T x := by
  have h := extDeriv_timeIntegral_add (I := 𝓘(ℝ, E)) (a := -T) (b := T) isOpen_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    ((hμ.differential_wedge hf).isSmoothFormOn _) (mem_univ x)
  have hz : ∀ {t : ℝ}, HasMFDerivAt (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ) f (x, t) 0 →
      pullback 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ)) (fun y : S => (y, t))
        (wedgeOne (𝓘(ℝ, E).prod 𝓘(ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
          (differential (𝓘(ℝ, E).prod 𝓘(ℝ)) f) μ) x = 0 := fun {t} ht => by
    ext v
    rw [pullback_apply, differential_wedge_eq_zero ht]
    rfl
  rw [hz h0, hz h1, sub_zero, extDeriv_differential_wedge hf hμ, add_eq_zero_iff_eq_neg] at h
  refine h.trans ?_
  rw [← QuantisationTheory.BVBFV.SeamRegularisation.timeIntegral_neg]
  simp only [Pi.neg_apply, neg_neg]

omit [FiniteDimensional ℝ E] in
/-- The actions weighted by `1 - f` and by `f` add up to the integral along the line. -/
theorem weightedAction_add (x : S) :
    weightedAction (fun p => 1 - f p) μ T x + weightedAction f μ T x =
      ∫ t in -T..T, μ (x, t) fun _ => ((0, 1) : E × ℝ) := by
  have hfc : Continuous fun t : ℝ => f (x, t) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hμc : Continuous fun t : ℝ => μ (x, t) fun _ => ((0, 1) : E × ℝ) := by
    refine ((ContinuousAlternatingMap.apply ℝ E ℝ ![]).continuous.comp
      (continuous_timeInsertion (hμ.isSmoothFormOn (univ ×ˢ univ)) (mem_univ x))).congr fun t =>
        congrArg (μ (x, t)) (funext fun i => ?_)
    fin_cases i
    rfl
  refine (intervalIntegral.integral_add
    (((continuous_const.sub hfc).mul hμc).intervalIntegrable _ _)
    ((hfc.mul hμc).intervalIntegrable _ _)).symm.trans
      (intervalIntegral.integral_congr fun t _ => ?_)
  have key : ∀ a b : ℝ, (1 - a) * b + a * b = b := fun a b => by ring
  exact key _ _

omit [FiniteDimensional ℝ E] in
/-- The weighted action as a form of degree zero. -/
theorem functionForm_weightedAction :
    functionForm 𝓘(ℝ, E) (weightedAction f μ T) = timeIntegral (fun p => f p • μ p) (-T) T := by
  funext x
  ext v
  refine Eq.trans ?_ (timeIntegral_apply ((hμ.fun_smul hf).isSmoothFormOn (univ ×ˢ univ))
    (mem_univ x) v).symm
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun u => f (x, t) * μ (x, t) u) (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  rfl

/-- The weighted action is smooth. -/
theorem contMDiff_weightedAction : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (weightedAction f μ T) := by
  refine (isSmoothForm_constOfIsEmpty_iff (I := 𝓘(ℝ, E)) _).1 ?_
  have h := (IsSmoothFormOn.timeIntegral isOpen_univ
    ((hμ.fun_smul hf).isSmoothFormOn (univ ×ˢ univ)) (-T) T).isSmoothForm
  rwa [← functionForm_weightedAction hf hμ] at h

/-- **The derivative of the weighted action.** -/
theorem mfderiv_weightedAction (x : S) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (weightedAction f μ T) x v =
      f (x, T) * μ (x, T) (fun _ => ((v, 0) : E × ℝ)) -
        f (x, -T) * μ (x, -T) (fun _ => ((v, 0) : E × ℝ)) - lineAverage f μ T x (fun _ => v) -
          ∫ t in -T..T, f (x, t) *
            extDeriv (𝓘(ℝ, E).prod 𝓘(ℝ)) μ (x, t) ![((0, 1) : E × ℝ), ((v, 0) : E × ℝ)] := by
  have hs := hμ.fun_smul hf
  have hW := functionForm_weightedAction (T := T) hf hμ
  have h := extDeriv_timeIntegral_add (I := 𝓘(ℝ, E)) (a := -T) (b := T) isOpen_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (hs.isSmoothFormOn _) (mem_univ x)
  rw [← hW] at h
  have h1 := congrArg (fun η : E [⋀^Fin 1]→L[ℝ] ℝ => η fun _ => v) h
  have h2 : extDeriv 𝓘(ℝ, E) (functionForm 𝓘(ℝ, E) (weightedAction f μ T)) x (fun _ => v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (weightedAction f μ T) x v := by
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      (differential_apply ((contMDiff_weightedAction hf hμ).mdifferentiable (by simp) x) v)
    fin_cases i
    rfl
  have h3 : timeIntegral (extDeriv (𝓘(ℝ, E).prod 𝓘(ℝ)) fun p => f p • μ p) (-T) T x (fun _ => v) =
      lineAverage f μ T x (fun _ => v) + ∫ t in -T..T, f (x, t) *
        extDeriv (𝓘(ℝ, E).prod 𝓘(ℝ)) μ (x, t) ![((0, 1) : E × ℝ), ((v, 0) : E × ℝ)] := by
    have hfc : Continuous fun t : ℝ => f (x, t) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    refine (timeIntegral_two hs.extDeriv _ _ x v).trans (Eq.trans ?_ ((congrArg (· + _)
      (timeIntegral_two (hμ.differential_wedge hf) (-T) T x v).symm)))
    refine Eq.trans ?_ (intervalIntegral.integral_add
      ((continuous_two (hμ.differential_wedge hf) x v).intervalIntegrable _ _)
      ((hfc.mul (continuous_two hμ.extDeriv x v)).intervalIntegrable _ _))
    rw [extDeriv_fun_smul hf hμ]
    rfl
  have h4 : ∀ t, pullback 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ)) (fun y : S => (y, t)) (fun p => f p • μ p) x
      (fun _ => v) = f (x, t) * μ (x, t) fun _ => ((v, 0) : E × ℝ) := fun t =>
    pullback_slice_apply (fun p => f p • μ p) t x fun _ => v
  have key : ∀ {m l i a b : ℝ}, m + (l + i) = a - b → m = a - b - l - i := fun h => by linarith
  exact key ((congrArg₂ (· + ·) h2 h3).symm.trans (h1.trans (congrArg₂ (· - ·) (h4 T) (h4 (-T)))))

end FurtherProofs.TautFoliation

end

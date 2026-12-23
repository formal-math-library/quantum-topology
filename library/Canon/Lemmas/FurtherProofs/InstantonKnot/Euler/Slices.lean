/-
Inequalities of Poincaré and Hodge on closed three-manifolds.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended

/-!
# Inequalities and exactness on closed three-manifolds

On a closed Riemannian three-manifold the operator `(f, a) ↦ (div a, curl a - grad f)` on pairs of a
function and a one-form is symmetric and solvable.  Its kernel consists of the locally constant
functions and of the forms that are closed and coclosed.  So the curl and the gradient are bounded
below orthogonally to their kernels, and of the forms orthogonal to the closed and coclosed ones the
closed ones are gradients and the coclosed ones curls.

## Main results

* `FurtherProofs.InstantonKnot.exists_abs_integral_inner_curl_le`: the integral of `⟪a, curl a⟫`
  is bounded by that of `|curl a| ^ 2`.
* `FurtherProofs.InstantonKnot.exists_integral_sq_le`: the inequality of Poincaré.
* `FurtherProofs.InstantonKnot.exists_eq_gradient`: closed forms.
* `FurtherProofs.InstantonKnot.exists_eq_curl`: coclosed forms.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {f g : N → ℝ} {a b : N → PiLp 2 fun _ : Fin 3 => ℝ}

/-- A function whose gradient is zero is constant. -/
private theorem exists_eq_const [ConnectedSpace N] (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h : (trivial T ℝ).gradient f = 0) : ∃ r, f = fun _ => r := by
  have h1 (x : N) (j : Fin 3) : frameDeriv T.frame j f x = 0 :=
    (deriv_trivial j f x).symm.trans
      (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℝ => a j) (congrFun h x))
  have h2 (x : N) : mfderiv I 𝓘(ℝ) f x = 0 := by
    refine ContinuousLinearMap.coe_injective
      (((T.isLocalFrameOn _).toBasisAt (T.mem_source_index x)).ext fun i => ?_)
    rw [IsLocalFrameOn.toBasisAt_coe, ContinuousLinearMap.coe_coe, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    exact (congrArg (T.turn (T.index x) x i j * ·) (h1 x j)).trans (mul_zero _)
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  exact ⟨f x, funext fun y => eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ
    isPreconnected_univ (fun z _ => hf.mdifferentiable (by simp) z) (fun z _ => h2 z) (mem_univ y)
    (mem_univ x)⟩

/-- The curvature of the trivial bundle is zero. -/
private theorem curvatureMap_trivial (i j : Fin 3) (x : N) :
    (trivial T ℝ).curvatureMap i j x = 0 := by
  have h (k : T.Index) (i : Fin 3) : (trivial T ℝ).gaugeForm k i = fun _ => 0 := by
    funext y
    ext
    simp [gaugeForm_apply]
  have h1 (k : T.Index) (i j : Fin 3) : (trivial T ℝ).gaugeCurvature k i j x = 0 := by
    simp [gaugeCurvature, h, frameDeriv_fun_const, Ring.lie_def]
  ext
  simp [curvatureMap, h1]

variable [FiniteDimensional ℝ E]

/-- The divergence of a smooth form is smooth. -/
private theorem isSmooth_divergence (ha : (trivial T ℝ).forms.IsSmooth a) :
    (trivial T ℝ).IsSmooth ((trivial T ℝ).divergence a) :=
  (trivial T ℝ).isParallel_traceForm.isSmooth (isSmooth_gradient ha)

variable [I.Boundaryless]

/-- **The curl of a gradient is zero.** -/
theorem curl_gradient (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (trivial T ℝ).curl ((trivial T ℝ).gradient f) = 0 := by
  funext x
  ext i
  rw [curl_apply, extDeriv_gradient ((isSmooth_trivial.2 hf).isSmoothAt x), curvatureMap_trivial]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [T2Space N]

section Pairs

variable (T) in
/-- The smooth pairs of a function and a one-form. -/
private abbrev Pairs : Type _ := SmoothSection ((trivial T ℝ).prod (trivial T ℝ).forms)

variable (T) in
/-- The operator `(f, a) ↦ (div a, curl a - grad f)`. -/
private def pairOperator : Module.End ℝ (Pairs T) :=
  (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator

variable (T) in
private theorem isSymmetric_pairOperator : (pairOperator T).IsSymmetric :=
  (isParallelSymbol_hessianSymbol (trivial T ℝ)).isSymmetric_operator inner_hessianMap

variable (T) in
private theorem solvableOperator_pairOperator : SpectralFlow.SolvableOperator (pairOperator T) :=
  let ⟨_, _, h⟩ := (isParallelSymbol_hessianSymbol (trivial T ℝ)).exists_isDirac inner_hessianMap
    hessianMap_hessianMap (isSymmetric_pairOperator T) (Y := 0) fun _ _ => (add_zero _).symm
  h.solvableOperator

variable (hf : (trivial T ℝ).IsSmooth f) (hg : (trivial T ℝ).IsSmooth g)
  (ha : (trivial T ℝ).forms.IsSmooth a) (hb : (trivial T ℝ).forms.IsSmooth b)

/-- A pair of a smooth function and a smooth form. -/
private def pair : Pairs T :=
  .mk _ (fun x => WithLp.toLp 2 (f x, a x)) (isSmooth_prod.2 ⟨hf, ha⟩)

private theorem pairOperator_pair : pairOperator T (pair hf ha) =
    pair (isSmooth_divergence ha) ((isSmooth_curl ha).sub (isSmooth_gradient hf)) := by
  refine DFunLike.ext _ _ fun x => ?_
  have h := ((pair hf ha).isSmooth).isDiffAt x
  refine ((isParallelSymbol_hessianSymbol (trivial T ℝ)).operator_apply (pair hf ha) x).trans ?_
  exact WithLp.ofLp_injective 2 (Prod.ext (sum_hessianMap_fst h)
    (PiLp.ext fun j => sum_hessianMap_snd h j))

/-- A form as a pair. -/
private def ofForm : Pairs T := pair isSmooth_zero ha

private theorem eq_zero_of_inner (h : ⟪ofForm ha, ofForm ha⟫ = 0) : a = 0 :=
  funext fun x => congrArg (fun u : Pairs T => (u x).snd) (inner_self_eq_zero.1 h)

variable [MeasurableSpace N] [BorelSpace N]

private theorem inner_pair : ⟪pair hf ha, pair hg hb⟫ =
    ∫ x, (f x * g x + ⟪a x, b x⟫) ∂T.volume := by
  rw [SmoothSection.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show ⟪f x, g x⟫ + ⟪a x, b x⟫ = _
  simp [mul_comm]

private theorem inner_ofForm : ⟪ofForm ha, ofForm hb⟫ = ∫ x, ⟪a x, b x⟫ ∂T.volume := by
  simp [ofForm, inner_pair]

private theorem norm_ofForm_sq : ‖ofForm ha‖ ^ 2 = ∫ x, ‖a x‖ ^ 2 ∂T.volume := by
  rw [← real_inner_self_eq_norm_sq, inner_ofForm]
  simp only [real_inner_self_eq_norm_sq]

include ha hb in
/-- **The curl is symmetric.** -/
theorem integral_inner_curl : ∫ x, ⟪(trivial T ℝ).curl a x, b x⟫ ∂T.volume =
    ∫ x, ⟪a x, (trivial T ℝ).curl b x⟫ ∂T.volume := by
  have h := isSymmetric_pairOperator T (ofForm ha) (ofForm hb)
  have e : (trivial T ℝ).gradient (0 : N → ℝ) = 0 := by
    funext x
    ext i
    exact (deriv_trivial i 0 x).trans (frameDeriv_fun_const ..)
  rw [ofForm, ofForm, pairOperator_pair, pairOperator_pair, inner_pair, inner_pair] at h
  simpa [e] using h

/-- Gradients are orthogonal to curls. -/
private theorem inner_gradient_curl :
    ⟪ofForm (isSmooth_gradient hf), ofForm (isSmooth_curl ha)⟫ = 0 := by
  rw [inner_ofForm, ← integral_inner_curl (isSmooth_gradient hf) ha,
    curl_gradient (isSmooth_trivial.1 hf)]
  simp

/-- The kernel of the operator. -/
private theorem of_pairOperator_eq_zero (h : pairOperator T (pair hf ha) = 0) :
    (trivial T ℝ).gradient f = 0 ∧ (trivial T ℝ).curl a = 0 ∧ (trivial T ℝ).divergence a = 0 := by
  rw [pairOperator_pair] at h
  have h1 : (trivial T ℝ).curl a = (trivial T ℝ).gradient f :=
    funext fun x => sub_eq_zero.1 (congrArg (fun u : Pairs T => (u x).snd) h)
  have h2 := inner_gradient_curl hf ha
  simp only [h1] at h2
  have h3 := eq_zero_of_inner _ h2
  exact ⟨h3, h1.trans h3, funext fun x => congrArg (fun u : Pairs T => (u x).fst) h⟩

variable (T) in
/-- The equations `div c = f` and `curl c - grad g = a` have a solution bounded by the right hand
side, if this is orthogonal to the kernel. -/
private theorem exists_solution : ∃ m > 0, ∀ {f : N → ℝ} {a : N → PiLp 2 fun _ : Fin 3 => ℝ}
    (hf : (trivial T ℝ).IsSmooth f) (ha : (trivial T ℝ).forms.IsSmooth a),
    (∀ {g : N → ℝ} {b : N → PiLp 2 fun _ : Fin 3 => ℝ} (hg : (trivial T ℝ).IsSmooth g)
      (hb : (trivial T ℝ).forms.IsSmooth b), (trivial T ℝ).gradient g = 0 →
        (trivial T ℝ).curl b = 0 → (trivial T ℝ).divergence b = 0 →
          ⟪pair hf ha, pair hg hb⟫ = 0) →
    ∃ (g : N → ℝ) (c : N → PiLp 2 fun _ : Fin 3 => ℝ) (hg : (trivial T ℝ).IsSmooth g)
      (hc : (trivial T ℝ).forms.IsSmooth c), (trivial T ℝ).divergence c = f ∧
        (∀ x, (trivial T ℝ).curl c x - (trivial T ℝ).gradient g x = a x) ∧
          m * ‖pair hg hc‖ ≤ ‖pair hf ha‖ := by
  have hT := solvableOperator_pairOperator T
  obtain ⟨m, hm, hb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  refine ⟨m, hm, fun {f a} hf ha h => ?_⟩
  obtain ⟨u, hu, hu0⟩ := hT.exists_apply_sub_eq 0 (f := pair hf ha) fun z hz => by
    obtain ⟨hg, hb⟩ := isSmooth_prod.1 z.isSmooth
    rw [zero_smul] at hz
    obtain ⟨h1, h2, h3⟩ := of_pairOperator_eq_zero hg hb hz
    exact h hg hb h1 h2 h3
  obtain ⟨hg, hc⟩ := isSmooth_prod.1 u.isSmooth
  have h1 := hb u ((Submodule.mem_orthogonal' _ u).2 fun z hz =>
    hu0 z (SpectralFlow.mem_ker_sub_smul_iff.1 hz))
  rw [hu] at h1
  rw [zero_smul, sub_zero] at hu
  have h2 := (pairOperator_pair hg hc).symm.trans hu
  exact ⟨_, _, hg, hc, funext fun x => congrArg (fun u : Pairs T => (u x).fst) h2,
    fun x => congrArg (fun u : Pairs T => (u x).snd) h2, h1⟩

include hb in
/-- If the difference of a curl and a gradient is orthogonal to the gradient, this is zero. -/
private theorem gradient_eq_zero
    (h : ∀ x, (trivial T ℝ).curl b x - (trivial T ℝ).gradient f x = a x)
    (h0 : ⟪ofForm (isSmooth_gradient hf), ofForm ha⟫ = 0) : (trivial T ℝ).gradient f = 0 := by
  have e : ofForm ha = ofForm (isSmooth_curl hb) - ofForm (isSmooth_gradient hf) :=
    DFunLike.ext _ _ fun x => WithLp.ofLp_injective 2 (Prod.ext (sub_zero _).symm (h x).symm)
  rw [e, inner_sub_right, inner_gradient_curl hf hb, zero_sub, neg_eq_zero] at h0
  exact eq_zero_of_inner _ h0

end Pairs

variable [MeasurableSpace N] [BorelSpace N]

/-- **The curl is bounded below**: the integral of `⟪a, curl a⟫` is bounded by that of the square of
the curl. -/
theorem exists_abs_integral_inner_curl_le (T : MetricFrame I N 3) : ∃ C, ∀ a,
    (trivial T ℝ).forms.IsSmooth a → |∫ y, ⟪a y, (trivial T ℝ).curl a y⟫ ∂T.volume| ≤
      C * ∫ y, ‖(trivial T ℝ).curl a y‖ ^ 2 ∂T.volume := by
  obtain ⟨m, hm, h⟩ := exists_solution T
  refine ⟨m⁻¹, fun a ha => ?_⟩
  have hr := isSmooth_curl ha
  obtain ⟨g, c, hg, hc, -, hcg, hle⟩ := h isSmooth_zero hr fun hg hb _ h2 _ => by
    rw [inner_pair]
    simp only [Pi.zero_apply, zero_mul, zero_add]
    rw [integral_inner_curl ha hb, h2]
    simp
  have hg0 := gradient_eq_zero hg hr hc hcg (inner_gradient_curl hg ha)
  have hc' : (trivial T ℝ).curl c = (trivial T ℝ).curl a := funext fun x => by
    rw [← hcg x, hg0, Pi.zero_apply, sub_zero]
  have e : ∫ y, ⟪a y, (trivial T ℝ).curl a y⟫ ∂T.volume = ⟪ofForm hr, pair hg hc⟫ := by
    rw [ofForm, inner_pair, ← hc', ← integral_inner_curl ha hc]
    simp [hc']
  rw [e, ← norm_ofForm_sq hr]
  calc |⟪ofForm hr, pair hg hc⟫| ≤ ‖ofForm hr‖ * ‖pair hg hc‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ofForm hr‖ * (m⁻¹ * ‖ofForm hr‖) := by
      gcongr
      rwa [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
    _ = m⁻¹ * ‖ofForm hr‖ ^ 2 := by ring

/-- **The inequality of Poincaré** for functions with mean value zero. -/
theorem exists_integral_sq_le [ConnectedSpace N] (T : MetricFrame I N 3) : ∃ C, ∀ f : N → ℝ,
    ContMDiff I 𝓘(ℝ) ∞ f → ∫ y, f y ∂T.volume = 0 → ∫ y, f y ^ 2 ∂T.volume ≤
      C * ∫ y, ‖(trivial T ℝ).gradient f y‖ ^ 2 ∂T.volume := by
  obtain ⟨m, hm, h⟩ := exists_solution T
  refine ⟨m⁻¹ ^ 2, fun f hf h0 => ?_⟩
  have hf' := isSmooth_trivial (T := T).2 hf
  have hr := isSmooth_gradient hf'
  obtain ⟨g, c, hg, hc, hcf, -, hle⟩ := h hf' isSmooth_zero fun hg hb h1 _ _ => by
    obtain ⟨r, rfl⟩ := exists_eq_const (isSmooth_trivial.1 hg) h1
    rw [inner_pair]
    simp [integral_mul_const, h0]
  have e : ‖pair hf' isSmooth_zero‖ ^ 2 = ∫ y, f y ^ 2 ∂T.volume := by
    rw [← real_inner_self_eq_norm_sq, inner_pair]
    simp [sq]
  have e1 : ‖pair hf' isSmooth_zero‖ ^ 2 = -⟪ofForm hr, pair hg hc⟫ := by
    have h2 := integral_inner_divergence (trivial T ℝ) hf' hc
      (.inl (HasCompactSupport.of_compactSpace _))
    rw [hcf] at h2
    rw [e, ofForm, inner_pair]
    simpa [sq] using h2
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (ofForm hr) (pair hg hc))
  rw [← e, ← norm_ofForm_sq hr, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rcases (norm_nonneg (pair hf' isSmooth_zero)).eq_or_lt with h4 | h4
  · rw [← h4]
    positivity
  · rw [← div_eq_inv_mul, le_div_iff₀ hm]
    refine le_of_mul_le_mul_right ?_ h4
    nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg (ofForm hr))]

variable (ha : (trivial T ℝ).forms.IsSmooth a)
include ha

/-- **A closed form is a gradient** if it is orthogonal to the closed and coclosed ones. -/
theorem exists_eq_gradient (h0 : (trivial T ℝ).curl a = 0)
    (h : ∀ b, (trivial T ℝ).forms.IsSmooth b → (trivial T ℝ).curl b = 0 →
      (trivial T ℝ).divergence b = 0 → ∫ y, ⟪a y, b y⟫ ∂T.volume = 0) :
    ∃ f : N → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ a = (trivial T ℝ).gradient f := by
  obtain ⟨m, -, hs⟩ := exists_solution T
  obtain ⟨g, c, hg, hc, -, hcg, -⟩ := hs isSmooth_zero ha fun hg hb _ h2 h3 => by
    rw [inner_pair]
    simpa using h _ hb h2 h3
  have e : ofForm (isSmooth_curl hc) = ofForm ha + ofForm (isSmooth_gradient hg) :=
    DFunLike.ext _ _ fun x => WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm
      (sub_eq_iff_eq_add.1 (hcg x)))
  have h1 : (trivial T ℝ).curl c = 0 := by
    refine eq_zero_of_inner (isSmooth_curl hc) ?_
    nth_rewrite 2 [e]
    rw [inner_add_right, inner_ofForm, integral_inner_curl hc ha, h0,
      real_inner_comm (ofForm (isSmooth_gradient hg)), inner_gradient_curl hg hc]
    simp
  refine ⟨fun x => -g x, (isSmooth_trivial.1 hg).neg, funext fun x => ?_⟩
  rw [← hcg x, h1, Pi.zero_apply, zero_sub]
  ext i
  exact (deriv_neg (hg.isDiffAt x)).symm

/-- **A coclosed form is a curl** if it is orthogonal to the closed and coclosed ones. -/
theorem exists_eq_curl (h0 : (trivial T ℝ).divergence a = 0)
    (h : ∀ b, (trivial T ℝ).forms.IsSmooth b → (trivial T ℝ).curl b = 0 →
      (trivial T ℝ).divergence b = 0 → ∫ y, ⟪a y, b y⟫ ∂T.volume = 0) :
    ∃ b, (trivial T ℝ).forms.IsSmooth b ∧ a = (trivial T ℝ).curl b := by
  obtain ⟨m, -, hs⟩ := exists_solution T
  obtain ⟨g, c, hg, hc, -, hcg, -⟩ := hs isSmooth_zero ha fun hg hb _ h2 h3 => by
    rw [inner_pair]
    simpa using h _ hb h2 h3
  have hg0 := gradient_eq_zero hg ha hc hcg (by
    rw [inner_ofForm]
    have h2 := integral_inner_divergence (trivial T ℝ) hg ha
      (.inl (HasCompactSupport.of_compactSpace _))
    rw [h0] at h2
    simpa using h2.symm)
  exact ⟨c, hc, funext fun x => by rw [← hcg x, hg0, Pi.zero_apply, sub_zero]⟩

end FurtherProofs.InstantonKnot

end

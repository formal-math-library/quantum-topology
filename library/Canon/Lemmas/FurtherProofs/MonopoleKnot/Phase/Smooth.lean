/-
The phase of a gauge transformation is smooth.
-/
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Component
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.WeakJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalJetMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Basic

/-!
# Smoothness of the phase

The phase `ξ` of a gauge transformation `g = exp (i ξ)` to the slice through a pair solves an
equation `d*dξ + α cos ξ + β sin ξ = d*b` in the weak sense.  Its derivative and `g` together solve
a quadratic system of Dirac type, so they are smooth.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhase.exists_contMDiff`: the gauge transformation is smooth.
* `FurtherProofs.MonopoleKnot.exists_isGaugeBetween_of_isPhase`: it carries the pair to the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem adjoint_valueSymbol_component (i : Fin 4) (p : V) :
    ContinuousLinearMap.adjoint (valueSymbol V i) (valueComponent V 0 p) = valueComponent V i p :=
  ext_inner_right ℝ fun a => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_valueComponent, inner_valueComponent]
    refine congrArg _ ?_
    fin_cases i <;> simp [valueSymbol_apply, Fin.sum_univ_four, symbolMatrix]

private theorem sum_component (z : Fin 4 → V) :
    ∑ i, valueComponent V i (z i) = WithLp.toLp 2 z := by
  ext j : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [valueComponent_apply]

/-- The pairs of a one-form and a complex function, which is completed by a self-dual form. -/
private abbrev PhaseSpace : Type :=
  WithLp 2 ((PiLp 2 fun _ : Fin 4 => ℝ) × PiLp 2 fun _ : Fin 4 => ℂ)

/-- The complex function in a pair. -/
private def phaseFun : PhaseSpace →L[ℝ] ℂ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℂ) 0 ∘L WithLp.sndL 2 ℝ _ _

/-- The symbol of the system for the derivative of the phase and the gauge transformation. -/
private def phaseSymbol : Fin 4 → PhaseSpace →L[ℝ] PhaseSpace :=
  prodSymbol (valueSymbol ℝ) fun i => -ContinuousLinearMap.adjoint (valueSymbol ℂ i)

private theorem sum_phaseSymbol (p : Fin 4 → PiLp 2 fun _ : Fin 4 => ℝ)
    (q : Fin 4 → PiLp 2 fun _ : Fin 4 => ℂ) : ∑ i, phaseSymbol i (WithLp.toLp 2 (p i, q i)) =
      WithLp.toLp 2 (∑ i, valueSymbol ℝ i (p i),
        ∑ i, -ContinuousLinearMap.adjoint (valueSymbol ℂ i) (q i)) :=
  WithLp.ofLp_injective 2 (Prod.ext
    (map_sum (WithLp.fstL 2 ℝ _ _) (fun i => phaseSymbol i (WithLp.toLp 2 (p i, q i))) Finset.univ)
    (map_sum (WithLp.sndL 2 ℝ _ _) (fun i => phaseSymbol i (WithLp.toLp 2 (p i, q i))) Finset.univ))

/-- The quadratic part of the system. -/
private def phasePairing : PhaseSpace →ₗ[ℝ] PhaseSpace →ₗ[ℝ] PhaseSpace :=
  ((mapForm 4 ∘ₗ (LinearMap.lsmul ℝ ℂ).flip ∘ₗ LinearMap.mulLeft ℝ Complex.I ∘ₗ
    phaseFun.toLinearMap).flip ∘ₗ (WithLp.fstL 2 ℝ _ _).toLinearMap).flip.compr₂
      ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.prod 0 LinearMap.id)

private theorem phasePairing_apply (f f' : PhaseSpace) : phasePairing f f' =
    WithLp.toLp 2 (0, WithLp.toLp 2 fun j => f'.fst j • (Complex.I * phaseFun f)) := rfl

/-- A real function as a value of the system. -/
private def phaseValue : ℝ →L[ℝ] PhaseSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ _ _ ∘L valueComponent ℝ 0

private theorem phaseValue_apply (r : ℝ) :
    phaseValue r = WithLp.toLp 2 (valueComponent ℝ 0 r, 0) := rfl

private theorem phaseFun_toLp (γ : PiLp 2 fun _ : Fin 4 => ℝ) (z : ℂ) :
    phaseFun (WithLp.toLp 2 (γ, valueComponent ℂ 0 z)) = z := valueComponent_apply 0 0 z

/-- The algebra of the system. -/
private theorem phase_system {A : Fin 4 → PiLp 2 fun _ : Fin 4 => ℝ} {z : ℂ} {c r : ℝ}
    (γ : PiLp 2 fun _ : Fin 4 => ℝ) (h : ∑ i, valueSymbol ℝ i (A i) = valueComponent ℝ 0 (c + r)) :
    ∑ i, phaseSymbol i (WithLp.toLp 2 (A i, valueComponent ℂ 0 (γ i • (Complex.I * z)))) +
      -phaseValue r + phasePairing (WithLp.toLp 2 (γ, valueComponent ℂ 0 z))
        (WithLp.toLp 2 (γ, valueComponent ℂ 0 z)) = phaseValue c := by
  rw [sum_phaseSymbol, phasePairing_apply, phaseFun_toLp]
  simp only [adjoint_valueSymbol_component, Finset.sum_neg_distrib, sum_component]
  rw [h, phaseValue_apply, phaseValue_apply, map_add]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · show valueComponent ℝ 0 c + valueComponent ℝ 0 r + -valueComponent ℝ 0 r + 0 =
      valueComponent ℝ 0 c
    abel
  · show -WithLp.toLp 2 _ + -0 + WithLp.toLp 2 _ = (0 : PiLp 2 fun _ : Fin 4 => ℂ)
    rw [neg_zero, add_zero]
    exact neg_add_cancel _

/-- The part of a turned spinor along the orbit. -/
private theorem inner_phase_sub_one (φ ψ : ℍ[ℝ]) (z : ℂ) :
    ⟪phase Complex.I φ, phase (z - 1) φ + phase z ψ⟫ =
      ⟪phase Complex.I φ, ψ⟫ * z.re + (‖φ‖ ^ 2 + ⟪φ, ψ⟫) * z.im := by
  simp only [← real_inner_self_eq_norm_sq, phase_apply, Quaternion.inner_def]
  simp
  ring

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {w α ρ : M → ℝ}
  {b : M → PiLp 2 fun _ : Fin 4 => ℝ}

private theorem isParallel_phaseFun :
    IsParallel ((MetricBundle.trivial T ℝ).forms.prod (MetricBundle.trivial T ℂ).values)
      (MetricBundle.trivial T ℂ) phaseFun.toLinearMap :=
  (MetricBundle.trivial T ℂ).isParallel_values_proj.comp isParallel_sndL

private theorem isParallelPairing_phasePairing :
    IsParallelPairing ((MetricBundle.trivial T ℝ).forms.prod (MetricBundle.trivial T ℂ).values)
      ((MetricBundle.trivial T ℝ).forms.prod (MetricBundle.trivial T ℂ).values)
      ((MetricBundle.trivial T ℝ).values.prod (MetricBundle.trivial T ℂ).forms) phasePairing := by
  have h1 : IsParallel (MetricBundle.trivial T ℂ) (MetricBundle.trivial T ℂ)
      (LinearMap.mulLeft ℝ Complex.I) := ⟨fun _ _ => rfl, fun _ _ _ => (mul_zero _).symm⟩
  have h2 : IsParallel (MetricBundle.trivial T ℂ).forms (MetricBundle.trivial T ℝ).values 0 :=
    ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  have h3 : IsParallel (MetricBundle.trivial T ℂ).forms (MetricBundle.trivial T ℂ).forms
      LinearMap.id := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact (h2.toLp_prod h3).comp_pairing (((MetricBundle.trivial T ℂ).isParallelPairing_smul.flip.comp
    (h1.comp isParallel_phaseFun)).forms.flip.comp isParallel_fstL).flip

private theorem isParallel_phaseValue :
    IsParallel (MetricBundle.trivial T ℝ)
      ((MetricBundle.trivial T ℝ).values.prod (MetricBundle.trivial T ℂ).forms)
      phaseValue.toLinearMap := by
  have h : IsParallel (MetricBundle.trivial T ℝ) (MetricBundle.trivial T ℂ).forms 0 :=
    ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  exact (MetricBundle.trivial T ℝ).isParallel_valueComponent.toLp_prod h

/-- The divergence of a smooth form. -/
private theorem isSmooth_divergence (hb : (MetricBundle.trivial T ℝ).forms.IsSmooth b) :
    (MetricBundle.trivial T ℝ).IsSmooth ((MetricBundle.trivial T ℝ).divergence b) :=
  (congrArg (MetricBundle.trivial T ℝ).IsSmooth (funext fun _ => traceForm_apply _)).mp
    ((MetricBundle.trivial T ℝ).isParallel_traceForm.isSmooth (MetricBundle.isSmooth_gradient hb))

variable [BoundarylessManifold I M]

/-- The second derivatives of a function, under the symbol of `(d*, d⁺)`. -/
private theorem sum_valueSymbol_gradient {f : M → ℝ} (hf : (MetricBundle.trivial T ℝ).IsSmooth f)
    (x : M) : ∑ k, valueSymbol ℝ k
        ((MetricBundle.trivial T ℝ).forms.deriv k ((MetricBundle.trivial T ℝ).gradient f) x) =
      WithLp.toLp 2 (Fin.cons ((MetricBundle.trivial T ℝ).divergence
        ((MetricBundle.trivial T ℝ).gradient f) x) 0) := by
  rw [sum_valueSymbol]
  refine congrArg (fun a => WithLp.toLp 2 (Fin.cons _ a)) (funext fun i => ?_)
  have h (i j : Fin 4) :
      (MetricBundle.trivial T ℝ).forms.deriv i ((MetricBundle.trivial T ℝ).gradient f) x j -
        (MetricBundle.trivial T ℝ).forms.deriv j ((MetricBundle.trivial T ℝ).gradient f) x i =
          0 := by
    have h1 := MetricBundle.extDeriv_gradient (hf.isSmoothAt x) i j
    rwa [curvatureMap_trivial] at h1
  simp [PropertyP.selfDual, h]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {ξ : (MetricBundle.trivial T ℝ).jets} {S : SpincBundle T}
  {u v : M → PairSpace}

/-- **Derivatives of functions are closed**, in the weak sense. -/
private theorem integral_jetGradient (ξ : (MetricBundle.trivial T ℝ).jets)
    {ψ : M → PiLp 2 fun _ : Fin 4 => ℝ} (hψ : (MetricBundle.trivial T ℝ).values.IsSmooth ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, ∑ i, ⟪valueSymbol ℝ i ((MetricBundle.trivial T ℝ).jetGradient ξ x),
        (MetricBundle.trivial T ℝ).values.deriv i ψ x⟫ ∂T.volume =
      ∫ x, ⟪(MetricBundle.trivial T ℝ).jetGradient ξ x,
        (MetricBundle.trivial T ℝ).gradient (fun y => ψ y 0) x⟫ ∂T.volume := by
  have hψ0 : (MetricBundle.trivial T ℝ).IsSmooth fun y => ψ y 0 :=
    (MetricBundle.trivial T ℝ).isParallel_values_proj.isSmooth hψ
  have hc0 : HasCompactSupport fun y => ψ y 0 :=
    hc.comp_left (g := fun a : PiLp 2 fun _ : Fin 4 => ℝ => a 0) rfl
  set Ψ : M → PiLp 2 fun _ : Fin 4 => ℝ := fun x =>
    ∑ i, ContinuousLinearMap.adjoint (valueSymbol ℝ i)
      ((MetricBundle.trivial T ℝ).values.deriv i ψ x)
  have hΨ : MemLp Ψ 2 T.volume := memLp_finsetSum _ fun i _ =>
    (ContinuousLinearMap.adjoint (valueSymbol ℝ i)).comp_memLp' (hψ.memLp_deriv 2 hc i)
  have hD := hψ0.memLp_gradient hc0 2
  have key : ⟪(MetricBundle.trivial T ℝ).jetGradient ξ, hΨ.toLp⟫ =
      ⟪(MetricBundle.trivial T ℝ).jetGradient ξ, hD.toLp⟫ := by
    refine MetricBundle.jets_induction (isClosed_eq
      ((MetricBundle.trivial T ℝ).jetGradient.continuous.inner continuous_const)
      ((MetricBundle.trivial T ℝ).jetGradient.continuous.inner continuous_const))
        (fun J f hf hJ => ?_) ξ
    have h1 := hJ.isSmooth
    have h2 := MetricBundle.isSmooth_gradient h1
    have h3 := (MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol.integral_inner h2 hψ
      (.inr hc)
    have h4 := (MetricBundle.trivial T ℝ).integral_inner_divergence hψ0 h2 (.inl hc0)
    have h5 : ∫ x, ⟪(MetricBundle.trivial T ℝ).gradient f x, Ψ x⟫ ∂T.volume =
        ∫ x, ⟪(MetricBundle.trivial T ℝ).gradient f x,
          (MetricBundle.trivial T ℝ).gradient (fun y => ψ y 0) x⟫ ∂T.volume := by
      rw [← neg_inj, ← h3]
      simp only [sum_valueSymbol_gradient h1,
        real_inner_comm ((MetricBundle.trivial T ℝ).gradient (fun y => ψ y 0) _)]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h4
      simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]
    rw [L2.inner_def, L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (h5.trans (integral_congr_ae ?_))
    · filter_upwards [hJ.snd_ae_eq, hΨ.coeFn_toLp] with x h6 h7
      exact congrArg₂ _ h6 h7
    · filter_upwards [hJ.snd_ae_eq, hD.coeFn_toLp] with x h6 h7
      exact congrArg₂ _ h6.symm h7.symm
  rw [L2.inner_def, L2.inner_def] at key
  refine Eq.trans (integral_congr_ae ?_) (key.trans (integral_congr_ae ?_))
  · filter_upwards [hΨ.coeFn_toLp] with x hx
    rw [hx, inner_sum]
    exact Finset.sum_congr rfl fun i _ => (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  · filter_upwards [hD.coeFn_toLp] with x hx
    rw [hx]

/-- The equation of the phase in the weak form for its derivative. -/
private theorem isWeakSolution_of_isPhase (hα : ContMDiff I 𝓘(ℝ) ∞ α)
    (hρ : ContMDiff I 𝓘(ℝ) ∞ fun x => w x + ρ x) (hb : (MetricBundle.trivial T ℝ).forms.IsSmooth b)
    (hb2 : MemLp b 2 T.volume)
    (h : IsPhase (MetricBundle.trivial T ℝ).jetValue (MetricBundle.trivial T ℝ).jetGradient w α ρ
      (hb2.toLp b) ξ) : (MetricBundle.trivial T ℝ).values.IsWeakSolution (valueSymbol ℝ)
    ((MetricBundle.trivial T ℝ).jetGradient ξ) fun x =>
      valueComponent ℝ 0 ((MetricBundle.trivial T ℝ).divergence b x +
        (α x * Real.cos ((MetricBundle.trivial T ℝ).jetValue ξ x) +
          (w x + ρ x) * Real.sin ((MetricBundle.trivial T ℝ).jetValue ξ x))) := by
  intro ψ hψ hc
  have hψ0 : (MetricBundle.trivial T ℝ).IsSmooth fun y => ψ y 0 :=
    (MetricBundle.trivial T ℝ).isParallel_values_proj.isSmooth hψ
  have hc0 : HasCompactSupport fun y => ψ y 0 :=
    hc.comp_left (g := fun a : PiLp 2 fun _ : Fin 4 => ℝ => a 0) rfl
  obtain ⟨J, hJ⟩ := hψ0.exists_isJet hc0
  have hm := Lp.aestronglyMeasurable ((MetricBundle.trivial T ℝ).jetValue ξ)
  have hi {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) : Integrable (fun x => a x * ψ x 0) T.volume :=
    (ha.continuous.mul (MetricBundle.isSmooth_trivial.1 hψ0).continuous
      ).integrable_of_hasCompactSupport hc0.mul_left
  have h1 : Integrable (fun x => (α x * Real.cos ((MetricBundle.trivial T ℝ).jetValue ξ x) +
      (w x + ρ x) * Real.sin ((MetricBundle.trivial T ℝ).jetValue ξ x)) * ψ x 0) T.volume := by
    refine (((hi hα).bdd_mul (Real.continuous_cos.comp_aestronglyMeasurable hm)
      (ae_of_all _ fun x => Real.abs_cos_le_one _)).add
        ((hi hρ).bdd_mul (Real.continuous_sin.comp_aestronglyMeasurable hm)
          (ae_of_all _ fun x => Real.abs_sin_le_one _))).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have h2 := (MetricBundle.trivial T ℝ).integral_inner_divergence hψ0 hb (.inl hc0)
  have h3 := h J
  rw [L2.inner_def, L2.inner_def] at h3
  have h4 : ∫ x, ⟪(MetricBundle.trivial T ℝ).jetGradient ξ x,
        (MetricBundle.trivial T ℝ).jetGradient J x⟫ ∂T.volume =
      ∫ x, ⟪(MetricBundle.trivial T ℝ).jetGradient ξ x,
        (MetricBundle.trivial T ℝ).gradient (fun y => ψ y 0) x⟫ ∂T.volume :=
    integral_congr_ae (hJ.snd_ae_eq.mono fun x hx => congrArg _ hx)
  have h5 : ∫ x, ⟪hb2.toLp b x, (MetricBundle.trivial T ℝ).jetGradient J x⟫ ∂T.volume =
      ∫ x, ⟪(MetricBundle.trivial T ℝ).gradient (fun y => ψ y 0) x, b x⟫ ∂T.volume := by
    refine integral_congr_ae ?_
    filter_upwards [hJ.snd_ae_eq, hb2.coeFn_toLp] with x hx hx'
    rw [hx']
    exact (congrArg _ hx).trans (real_inner_comm _ _)
  have h6 : ∫ x, (α x * Real.cos ((MetricBundle.trivial T ℝ).jetValue ξ x) +
        (w x + ρ x) * Real.sin ((MetricBundle.trivial T ℝ).jetValue ξ x)) *
          (MetricBundle.trivial T ℝ).jetValue J x ∂T.volume =
      ∫ x, (α x * Real.cos ((MetricBundle.trivial T ℝ).jetValue ξ x) +
        (w x + ρ x) * Real.sin ((MetricBundle.trivial T ℝ).jetValue ξ x)) * ψ x 0 ∂T.volume :=
    integral_congr_ae (hJ.fst_ae_eq.mono fun x hx => congrArg _ hx)
  rw [integral_jetGradient ξ hψ hc]
  have h7 (x : M) (r : ℝ) :
      ⟪valueComponent ℝ 0 ((MetricBundle.trivial T ℝ).divergence b x + r), ψ x⟫ =
        ⟪ψ x 0, (MetricBundle.trivial T ℝ).divergence b x⟫ + r * ψ x 0 := by
    rw [inner_valueComponent, inner_add_left, real_inner_comm]
    exact congrArg _ (mul_comm _ _)
  have h8 : Integrable (fun x => ⟪ψ x 0, (MetricBundle.trivial T ℝ).divergence b x⟫) T.volume :=
    hi (MetricBundle.isSmooth_trivial.1 (isSmooth_divergence hb))
  simp only [h7]
  rw [integral_add h8 h1, h2, ← h6, ← h4, ← h5, ← h3]
  ring

/-- **The phase is smooth.** -/
theorem IsPhase.exists_contMDiff (hE : finrank ℝ E = 4) (hα : ContMDiff I 𝓘(ℝ) ∞ α)
    (hρ : ContMDiff I 𝓘(ℝ) ∞ fun x => w x + ρ x) (hb : (MetricBundle.trivial T ℝ).forms.IsSmooth b)
    (hb2 : MemLp b 2 T.volume)
    (h : IsPhase (MetricBundle.trivial T ℝ).jetValue (MetricBundle.trivial T ℝ).jetGradient w α ρ
      (hb2.toLp b) ξ) :
    ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, ‖g x‖ = 1) ∧
      (∀ᵐ x ∂T.volume, g x = Complex.exp ((MetricBundle.trivial T ℝ).jetValue ξ x * Complex.I)) ∧
      gaugeForm T g =ᵐ[T.volume] (MetricBundle.trivial T ℝ).jetGradient ξ ∧ ∀ x,
        (MetricBundle.trivial T ℝ).divergence (gaugeForm T g) x =
          (MetricBundle.trivial T ℝ).divergence b x +
            (α x * (g x).re + (w x + ρ x) * (g x).im) := by
  -- the derivative of the phase
  obtain ⟨a, ha, hae⟩ := (isWeakSolution_of_isPhase hα hρ hb hb2 h).exists_isLocalJet
    (MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol isDiracSymbol_valueSymbol
    (fun K _ => (Lp.memLp ((MetricBundle.trivial T ℝ).jetGradient ξ)).restrict K) fun K hK => by
      have hm := (Lp.aestronglyMeasurable ((MetricBundle.trivial T ℝ).jetValue ξ)).restrict (s := K)
      have h1 {c d : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c)
          (hd : AEStronglyMeasurable d (T.volume.restrict K)) (h1 : ∀ x, |d x| ≤ 1) :
          MemLp (fun x => c x * d x) 2 (T.volume.restrict K) :=
        have h2 := (MetricBundle.isSmooth_trivial (T := T).2 hc).memLp_restrict 2 hK
        h2.mono (h2.1.mul hd) (ae_of_all _ fun x => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (h1 x))
      exact (valueComponent ℝ 0).comp_memLp' (((isSmooth_divergence hb).memLp_restrict 2 hK).add
        ((h1 hα (Real.continuous_cos.comp_aestronglyMeasurable hm) fun _ =>
          Real.abs_cos_le_one _).add (h1 hρ (Real.continuous_sin.comp_aestronglyMeasurable hm)
            fun _ => Real.abs_sin_le_one _)))
  -- the gauge transformation
  set Ψ : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with hΨdef
  have hΨf (t s : ℝ) : fderiv ℝ Ψ t s = s • (Complex.I * Ψ t) := by
    have h1 : HasDerivAt Ψ (Complex.exp (t * Complex.I) * (1 * Complex.I)) t :=
      (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp
    rw [h1.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_mul, mul_comm]
  have hΨs : ContDiff ℝ ∞ Ψ := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hΨ : IsParallelMap (MetricBundle.trivial T ℝ) (MetricBundle.trivial T ℂ) Ψ :=
    ⟨hΨs.differentiable (by simp), fun _ _ _ => rfl, fun k i x p => map_zero (fderiv ℝ Ψ p)⟩
  have hΨ1 (t : ℝ) : ‖Ψ t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hg := ((MetricBundle.trivial T ℝ).isLocalJet_jet ξ).comp hΨ hΨs (C := 1) fun t =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by simp [hΨf, hΨ1]
  set Z : M → PhaseSpace →L[ℝ] PhaseSpace := fun x =>
    -(phaseValue ∘L (α x • Complex.reCLM + (w x + ρ x) • Complex.imCLM) ∘L phaseFun)
  have hZ (x : M) (u : M → PhaseSpace)
      (hu : ((MetricBundle.trivial T ℝ).forms.prod (MetricBundle.trivial T ℂ).values).IsSmoothAt
        u x) : ((MetricBundle.trivial T ℝ).values.prod (MetricBundle.trivial T ℂ).forms).IsSmoothAt
          (fun y => Z y (u y)) x := by
    have h1 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => phaseFun (u y)) x :=
      isParallel_phaseFun.isSmoothAt hu
    have h2 := isParallel_phaseValue.isSmoothAt (T := T) (MetricBundle.isSmoothAt_trivial.2
      (((hα x).mul (Complex.reCLM.contMDiff.contMDiffAt.comp x h1)).add
        ((hρ x).mul (Complex.imCLM.contMDiff.contMDiffAt.comp x h1))).neg)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact (map_neg phaseValue _).symm
  have hκ : ((MetricBundle.trivial T ℝ).values.prod (MetricBundle.trivial T ℂ).forms).IsSmooth
      fun x => phaseValue ((MetricBundle.trivial T ℝ).divergence b x) :=
    isParallel_phaseValue.isSmooth (isSmooth_divergence hb)
  obtain ⟨f, hf, hff⟩ := (ha.prod
    ((MetricBundle.trivial T ℂ).isParallel_valueComponent.isLocalJet hg)).exists_isSmooth
    (γ := phaseSymbol) hE
    ((MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol.prod
      (MetricBundle.trivial T ℂ).isParallelSymbol_valueSymbol.adjoint)
    (isDiracSymbol_prodSymbol isDiracSymbol_valueSymbol isDiracSymbol_valueSymbol.adjoint) hZ
    isParallelPairing_phasePairing
    (κ := fun x => phaseValue ((MetricBundle.trivial T ℝ).divergence b x)) (by
      filter_upwards [hae] with x hx
      have h1 : Z x (WithLp.toLp 2 ((MetricBundle.trivial T ℝ).jetGradient ξ x,
          valueComponent ℂ 0 (Ψ ((MetricBundle.trivial T ℝ).jetValue ξ x)))) =
          -phaseValue (α x * Real.cos ((MetricBundle.trivial T ℝ).jetValue ξ x) +
            (w x + ρ x) * Real.sin ((MetricBundle.trivial T ℝ).jetValue ξ x)) := by
        rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im]
        exact congrArg (fun z : ℂ => -phaseValue (α x * z.re + (w x + ρ x) * z.im))
          (phaseFun_toLp _ _)
      rw [h1]
      simp only [hΨf]
      exact phase_system ((MetricBundle.trivial T ℝ).jetGradient ξ x) hx) fun m _ => hκ.memLoc _
  have hgs : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => phaseFun (f x) :=
    MetricBundle.isSmooth_trivial.1 (isParallel_phaseFun.isSmooth hf)
  have hgae : (fun x => Ψ ((MetricBundle.trivial T ℝ).jetValue ξ x)) =ᵐ[T.volume] fun x =>
      phaseFun (f x) := by
    filter_upwards [hff] with x hx
    rw [← hx]
    exact (valueComponent_apply 0 0 (Ψ ((MetricBundle.trivial T ℝ).jetValue ξ x))).symm
  have hg1 (x : M) : ‖phaseFun (f x)‖ = 1 := congrFun ((hgs.continuous.norm.ae_eq_iff_eq T.volume
    continuous_const).1 (hgae.mono fun y hy => (congrArg norm hy.symm).trans (hΨ1 _))) x
  have hγ : gaugeForm T (fun x => phaseFun (f x)) =ᵐ[T.volume]
      (MetricBundle.trivial T ℝ).jetGradient ξ := by
    filter_upwards [(hg.congr hgae (ae_eq_refl _)).ae_eq
      (MetricBundle.isSmooth_trivial (T := T).2 hgs).isLocalJet, hgae] with x hx hx'
    ext i
    have h1 : fderiv ℝ Ψ ((MetricBundle.trivial T ℝ).jetValue ξ x)
          ((MetricBundle.trivial T ℝ).jetGradient ξ x i) =
        frameDeriv T.frame i (fun y => phaseFun (f y)) x :=
      (congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℂ => p i) hx).trans
        (MetricBundle.deriv_trivial _ _ _)
    have h2 : Ψ ((MetricBundle.trivial T ℝ).jetValue ξ x) ≠ 0 := Complex.exp_ne_zero _
    show ((phaseFun (f x))⁻¹ * frameDeriv T.frame i (fun y => phaseFun (f y)) x).im = _
    rw [← h1, hΨf, ← hx', mul_smul_comm, mul_left_comm, inv_mul_cancel₀ h2]
    simp
  have hθ := isSmooth_gaugeForm (T := T) hgs hg1
  refine ⟨_, hgs, hg1, hgae.symm, hγ,
    congrFun (g := fun x => (MetricBundle.trivial T ℝ).divergence b x +
        (α x * (phaseFun (f x)).re + (w x + ρ x) * (phaseFun (f x)).im))
      ((Continuous.ae_eq_iff_eq T.volume
        (MetricBundle.isSmooth_trivial.1 (isSmooth_divergence hθ)).continuous ?_).1 ?_)⟩
  · exact (MetricBundle.isSmooth_trivial.1 (isSmooth_divergence hb)).continuous.add
      ((hα.continuous.mul (Complex.continuous_re.comp hgs.continuous)).add
        (hρ.continuous.mul (Complex.continuous_im.comp hgs.continuous)))
  · filter_upwards [hae, (ha.congr hγ.symm (ae_eq_refl a)).ae_eq hθ.isLocalJet, hgae]
      with x hx hx1 hx2
    rw [hx1, sum_valueSymbol] at hx
    have h1 := congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℝ => p 0) hx
    have h2 : (phaseFun (f x)).re = Real.cos ((MetricBundle.trivial T ℝ).jetValue ξ x) :=
      (congrArg Complex.re hx2.symm).trans (Complex.exp_ofReal_mul_I_re _)
    have h3 : (phaseFun (f x)).im = Real.sin ((MetricBundle.trivial T ℝ).jetValue ξ x) :=
      (congrArg Complex.im hx2.symm).trans (Complex.exp_ofReal_mul_I_im _)
    rw [h2, h3]
    exact h1.trans (valueComponent_apply 0 0 _)

/-- **The gauge transformation of a phase** carries a pair to the slice. -/
theorem exists_isGaugeBetween_of_isPhase (hE : finrank ℝ E = 4) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) (hv2 : MemLp v 2 T.volume)
    (h : IsPhase (MetricBundle.trivial T ℝ).jetValue (MetricBundle.trivial T ℝ).jetGradient
      (fun x => ‖(u x).snd‖ ^ 2) (fun x => ⟪phase Complex.I (u x).snd, (v x).snd⟫)
      (fun x => ⟪(u x).snd, (v x).snd⟫) (((WithLp.fstL 2 ℝ _ _).comp_memLp' hv2).toLp _) ξ) :
    ∃ g w, IsGaugeBetween T u v w g ∧ SpincBundle.fixing T u w = 0 ∧
      (∀ᵐ x ∂T.volume, g x = Complex.exp ((MetricBundle.trivial T ℝ).jetValue ξ x * Complex.I)) ∧
      gaugeForm T g =ᵐ[T.volume] (MetricBundle.trivial T ℝ).jetGradient ξ := by
  obtain ⟨hu1, hu2⟩ := MetricBundle.isSmooth_prod.1 hu
  obtain ⟨hv1, hv2'⟩ := MetricBundle.isSmooth_prod.1 hv
  obtain ⟨g, hg, hg1, hgξ, hgd, hdiv⟩ := h.exists_contMDiff hE
    ((S.isParallel_plus.isSmooth hu2).contMDiff_inner hv2') (by
      simp only [← real_inner_self_eq_norm_sq]
      exact (hu2.contMDiff_inner hu2).add (hu2.contMDiff_inner hv2')) hv1
  have hw : IsGaugeBetween T u v (fun x => gauge T g (u + v) x - u x) g :=
    ⟨hg, hg1, funext fun x => (add_sub_cancel _ _).symm⟩
  refine ⟨g, _, hw, funext fun x => ?_, hgξ, hgd⟩
  have h1 : (MetricBundle.trivial T ℝ).divergence (fun y => (gauge T g (u + v) y - u y).fst) x =
      (MetricBundle.trivial T ℝ).divergence (fun y => (v y).fst) x -
        (MetricBundle.trivial T ℝ).divergence (gaugeForm T g) x := by
    simp only [hw.fst_eq, MetricBundle.divergence, MetricBundle.deriv_sub (hv1.isDiffAt x)
      ((isSmooth_gaugeForm hg hg1).isDiffAt x), PiLp.sub_apply, Finset.sum_sub_distrib]
  rw [SpincBundle.fixing, h1, hw.snd_eq, inner_phase_sub_one, hdiv, sub_add_cancel_left,
    neg_add_cancel]
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  exact Fin.cases rfl (fun _ => rfl) i

end FurtherProofs.MonopoleKnot

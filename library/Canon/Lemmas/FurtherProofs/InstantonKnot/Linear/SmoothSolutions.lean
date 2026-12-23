/-
Smoothness of solutions of systems of Dirac type on a manifold with a frame.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Smooth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# Smooth solutions of systems of Dirac type

On a manifold with a frame a square integrable weak solution of a system of Dirac type with smooth
coefficients is smooth if its right-hand side is.  If the frame is parallel, this holds for the
functions of class `L²_1` and the operators of Dirac type on them.

## Main results

* `FurtherProofs.InstantonKnot.exists_contMDiff_ae_eq_of_weakSolution`: weak solutions.
* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.exists_isJet`: functions of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol doubleSymbol doubleSymbol_skew doubleSymbol_anticomm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Weak solutions are smooth.** -/
theorem exists_contMDiff_ae_eq_of_weakSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {γ : ι → V →L[ℝ] W}
    (hγ : IsDiracSymbol γ) {B : M → W →L[ℝ] V} (hB : ContMDiff I 𝓘(ℝ, W →L[ℝ] V) ∞ B)
    {h : M → W} {k : M → V} (hh : MemLp h 2 (frameVolume e)) (hk : ContMDiff I 𝓘(ℝ, V) ∞ k)
    (hw : ∀ φ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ φ → HasCompactSupport φ →
      ∫ x, (⟪h x, ∑ i, γ i (frameDeriv e i φ x)⟫ + ⟪B x (h x), φ x⟫) ∂frameVolume e =
        ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) :
    ∃ h₀ : M → W, ContMDiff I 𝓘(ℝ, W) ∞ h₀ ∧ h =ᵐ[frameVolume e] h₀ := by
  set ε := WithLp.prodContinuousLinearEquiv 2 ℝ V W
  set L₁ : V →L[ℝ] WithLp 2 (V × W) := ε.symm.toContinuousLinearMap ∘L .inl ℝ V W
  set L₂ : W →L[ℝ] WithLp 2 (V × W) := ε.symm.toContinuousLinearMap ∘L .inr ℝ V W
  set P₁ : WithLp 2 (V × W) →L[ℝ] V := .fst ℝ V W ∘L ε.toContinuousLinearMap
  set P₂ : WithLp 2 (V × W) →L[ℝ] W := .snd ℝ V W ∘L ε.toContinuousLinearMap
  have h1 (v : V) (y : WithLp 2 (V × W)) : ⟪L₁ v, y⟫ = ⟪v, P₁ y⟫ := by
    rw [WithLp.prod_inner_apply]
    change ⟪v, _⟫ + ⟪(0 : W), _⟫ = _
    rw [inner_zero_left, add_zero]
    rfl
  have h2 (w : W) (y : WithLp 2 (V × W)) : ⟪L₂ w, y⟫ = ⟪w, P₂ y⟫ := by
    rw [WithLp.prod_inner_apply]
    change ⟪(0 : V), _⟫ + ⟪w, _⟫ = _
    rw [inner_zero_left, zero_add]
    rfl
  obtain ⟨q, hq, hhq⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he
    (doubleSymbol_skew γ) (doubleSymbol_anticomm hγ) (Z := fun x => L₁ ∘L B x ∘L P₂)
    (contMDiff_const.clm_comp (hB.clm_comp contMDiff_const)) (L₂.comp_memLp' hh)
    (L₁.contMDiff.comp hk) fun φ hφ hφc => by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) ((hw (fun x => P₁ (φ x))
        (P₁.contMDiff.comp hφ) (hφc.comp_left (map_zero P₁))).trans
          (integral_congr_ae (ae_of_all _ fun x => (h1 _ _).symm)))
      refine congrArg₂ (· + ·) ((h2 _ _).trans (congrArg _ ?_)) (h1 _ _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frameDeriv_clm_apply e i P₁ (hφ.mdifferentiableAt (by simp))]
      rfl
  exact ⟨_, P₂.contMDiff.comp hq, hhq.fun_comp P₂⟩

variable {n : ℕ} {T : MetricFrame I M n} {γ : Fin n → V →L[ℝ] W}

namespace MetricFrame.IsParallel

variable (hT : T.IsParallel)
include hT

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A parallel frame is smooth. -/
theorem isLocalFrameOn : IsLocalFrameOn I E ∞ T.frame univ := by
  have h (x : M) : ∃ U, IsOpen U ∧ x ∈ U ∧ IsLocalFrameOn I E ∞ T.frame U := by
    obtain ⟨k, hk⟩ := T.exists_mem_source x
    exact ⟨_, T.isOpen_source k, hk, (T.isLocalFrameOn k).congr fun i y hy => by
      simp [hT.turn hy, Matrix.one_apply]⟩
  choose U hU hx h using h
  exact ⟨fun {x} _ => (h x).linearIndependent (hx x), fun {x} _ => (h x).generating (hx x),
    fun i x _ => (((h x).contMDiffOn i).contMDiffAt ((hU x).mem_nhds (hx x))).contMDiffWithinAt⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] in
/-- Symbols with constant coefficients are parallel. -/
theorem isParallelSymbol (γ : Fin n → V →L[ℝ] W) :
    IsParallelSymbol (.trivial T V) (.trivial T W) γ where
  turn {k x} hk i p := by
    change γ i p = ∑ j, T.turn k x j i • γ j p
    simp [hT.turn hk, Matrix.one_apply]
  form {k x} hk i j p := by
    simp [hT.connection hk]

/-- **Functions of class `L²_1` with smooth images are smooth.** -/
theorem exists_isJet (hγ : IsDiracSymbol γ) {B : M → V →L[ℝ] W}
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) (hB' : MemLp B ∞ T.volume) {g : M → W}
    (hg : ContMDiff I 𝓘(ℝ, W) ∞ g) {K : (MetricBundle.trivial T V).jets}
    (hK : (MetricBundle.trivial T V).diracOperator γ (fieldMulL _ B hB') K =ᵐ[T.volume] g) :
    ∃ u, (MetricBundle.trivial T V).IsJet K.1 u := by
  let F := MetricBundle.trivial T V
  let F' := MetricBundle.trivial T W
  obtain ⟨u, hu, hKu⟩ := exists_contMDiff_ae_eq_of_weakSolution hT.isLocalFrameOn hγ.adjoint hB
    (Lp.memLp (F.jetValue K)) hg fun φ hφ hφc => by
      obtain ⟨J, hJ⟩ := (MetricBundle.isSmooth_trivial.2 hφ).exists_isJet hφc
      have h1 := (hT.isParallelSymbol γ).inner_diracOperator (B := fieldMulL _ B hB') K J
      rw [MetricBundle.formalAdjoint_eq_add, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def, L2.inner_def,
        ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at h1
      refine Eq.trans (integral_congr_ae ?_) (h1.symm.trans (integral_congr_ae ?_))
      · filter_upwards [hJ.coeFn_diracOperator fun i => -ContinuousLinearMap.adjoint (γ i),
          hJ.fst_ae_eq, coeFn_fieldMulL hB' (F.jetValue K)] with x h2 h3 h4
        have h5 : F'.jetValue J x = φ x := h3
        have h6 : F'.formalAdjoint γ 0 J = F'.diracOperator
            (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 J := by
          rw [MetricBundle.formalAdjoint, map_zero]
        rw [h4, h5, h6, h2]
        simp only [MetricBundle.deriv_trivial]
        rfl
      · filter_upwards [hK, hJ.fst_ae_eq] with x h2 h3
        rw [h2]
        exact congrArg _ h3
  have h1 : F.IsSmooth u := MetricBundle.isSmooth_trivial.2 hu
  exact ⟨u, h1, hKu, ((MetricBundle.isLocalJet_jet K).congr hKu (ae_eq_refl _)).ae_eq
    h1.isLocalJet⟩

end MetricFrame.IsParallel

end FurtherProofs.InstantonKnot

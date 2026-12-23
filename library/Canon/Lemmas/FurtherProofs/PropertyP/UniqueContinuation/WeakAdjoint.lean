/-
Unique continuation for functions orthogonal to the range of an operator of Dirac type.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Interior
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity

/-!
# Unique continuation for cokernels

Let `∑ i, γ i (e i ψ) + B ψ` be an operator of Dirac type with smooth coefficients on a connected
framed manifold.  A square integrable function orthogonal to its values on the smooth functions with
compact support is a smooth solution of the adjoint equation.  So it is zero if it vanishes on an
open set.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.ae_eq_zero_of_integral_eq_zero`.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {B : M → V →L[ℝ] W}

/-- Square integrable functions orthogonal to the range are smooth. -/
private theorem IsDiracSymbol.exists_contMDiff_ae_eq (he : IsLocalFrameOn I E ∞ e univ)
    (hγ : IsDiracSymbol γ) (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) {p : M → W}
    (hp : MemLp p 2 (frameVolume e))
    (h : ∀ ψ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪p x, ∑ i, γ i (frameDeriv e i ψ x) + B x (ψ x)⟫ ∂frameVolume e = 0) :
    ∃ u : M → W, ContMDiff I 𝓘(ℝ, W) ∞ u ∧ p =ᵐ[frameVolume e] u := by
  set c := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap
  set c' := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap
  set fst : WithLp 2 (V × W) →L[ℝ] V := ContinuousLinearMap.fst ℝ V W ∘L c
  set snd : WithLp 2 (V × W) →L[ℝ] W := ContinuousLinearMap.snd ℝ V W ∘L c
  set inl : V →L[ℝ] WithLp 2 (V × W) := c' ∘L ContinuousLinearMap.inl ℝ V W
  set inr : W →L[ℝ] WithLp 2 (V × W) := c' ∘L ContinuousLinearMap.inr ℝ V W
  have hinl : ∀ v φ, ⟪inl v, φ⟫ = ⟪v, fst φ⟫ := fun v φ => by
    rw [WithLp.prod_inner_apply]
    exact (congrArg (⟪v, fst φ⟫ + ·) (inner_zero_left _)).trans (add_zero _)
  have hinr : ∀ w φ, ⟪inr w, φ⟫ = ⟪w, snd φ⟫ := fun w φ => by
    rw [WithLp.prod_inner_apply]
    exact (congrArg (· + ⟪w, snd φ⟫) (inner_zero_left _)).trans (zero_add _)
  obtain ⟨h₀, h1, h2⟩ := exists_contMDiffOn_ae_eq_of_weakSolution he (doubleSymbol_skew γ)
    (doubleSymbol_anticomm hγ) isOpen_univ
    (Z := fun x => inl ∘L AngularForm.adjointCLM (B x) ∘L snd)
    (contMDiffOn_const.clm_comp ((AngularForm.adjointCLM.contDiff.comp_contMDiff
      hB).contMDiffOn.clm_comp contMDiffOn_const)) (h := fun x => inr (p x)) (inr.comp_memLp' hp)
    fun φ hφ hφc _ => by
      rw [← h (fun x => fst (φ x)) (fst.contMDiff.comp hφ) (hφc.comp_left (map_zero _))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      refine (congrArg₂ (· + ·) (hinr _ _)
        (hinl (ContinuousLinearMap.adjoint (B x) (p x)) (φ x))).trans ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ← inner_add_right, map_sum]
      refine congrArg (fun w => ⟪p x, w + B x (fst (φ x))⟫) (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg (γ i) (frameDeriv_clm_apply e i fst (hφ.mdifferentiableAt (by simp))).symm
  refine ⟨fun x => snd (h₀ x), snd.contMDiff.comp (contMDiffOn_univ.1 h1), ?_⟩
  filter_upwards [h2] with x hx
  exact congrArg snd (hx (mem_univ x))

omit [DecidableEq ι] in
/-- Smooth functions orthogonal to the range solve the adjoint equation. -/
private theorem exists_adjoint_eq (he : IsLocalFrameOn I E ∞ e univ)
    (hB : Continuous B) {u : M → W} (hu : ContMDiff I 𝓘(ℝ, W) ∞ u)
    (h : ∀ ψ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪u x, ∑ i, γ i (frameDeriv e i ψ x) + B x (ψ x)⟫ ∂frameVolume e = 0) :
    ∃ B' : M → W →L[ℝ] V, Continuous B' ∧
      ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (frameDeriv e i u x) + B' x (u x) = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have he' := contMDiff_totalSpace_of_isLocalFrameOn he
  set B' : M → W →L[ℝ] V := fun x => AngularForm.adjointCLM (B x) -
    ∑ i, frameDivergence he i x • AngularForm.adjointCLM (γ i)
  have hB' : Continuous B' := by
    refine Continuous.sub (AngularForm.adjointCLM.continuous.comp hB) ?_
    exact continuous_finsetSum _ fun i _ =>
      (continuous_frameDivergence he i).smul continuous_const
  set G : M → V := fun x => ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (frameDeriv e i u x) +
    B' x (u x)
  have hG : Continuous G := (continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp (contMDiff_frameDeriv (he' i) hu).continuous).add
      (hB'.clm_apply hu.continuous)
  refine ⟨B', hB', fun x => ?_⟩
  have h1 (ψ : M → V) (hψ : ContMDiff I 𝓘(ℝ, V) ∞ ψ) (hψc : HasCompactSupport ψ) :
      ∫ x, ⟪ψ x, G x⟫ ∂frameVolume e = 0 := by
    have hi {f g : M → V} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) :
        Integrable (fun x => ⟪f x, g x⟫) (frameVolume e) :=
      (hf.inner hg).integrable_of_hasCompactSupport
        (hfc.mono fun x hx h0 => hx ((congrArg (⟪·, g x⟫) h0).trans (inner_zero_left _)))
    set a : ι → M → V := fun i x => ContinuousLinearMap.adjoint (γ i) (u x)
    have ha (i : ι) : ContMDiff I 𝓘(ℝ, V) ∞ (a i) :=
      (ContinuousLinearMap.adjoint (γ i)).contMDiff.comp hu
    have hBu : Continuous fun x => ContinuousLinearMap.adjoint (B x) (u x) :=
      (AngularForm.adjointCLM.continuous.comp hB).clm_apply hu.continuous
    have h2 (i : ι) := FrameDiracType.integral_inner_frameDeriv he i hψ (ha i) hψc
    have h3 (i : ι) : Continuous fun x => frameDeriv e i (a i) x + frameDivergence he i x • a i x :=
      (contMDiff_frameDeriv (he' i) (ha i)).continuous.add
        ((continuous_frameDivergence he i).smul (ha i).continuous)
    have h4 (i : ι) : HasCompactSupport (frameDeriv e i ψ) :=
      HasCompactSupport.intro hψc fun x hx => frameDeriv_eq_zero_of_notMem_tsupport e i hx
    have h5 (x : M) : ⟪u x, ∑ i, γ i (frameDeriv e i ψ x) + B x (ψ x)⟫ =
        ∑ i, ⟪frameDeriv e i ψ x, a i x⟫ + ⟪ψ x, ContinuousLinearMap.adjoint (B x) (u x)⟫ := by
      simp only [a, inner_add_right, inner_sum, ContinuousLinearMap.adjoint_inner_right]
      rw [real_inner_comm]
      exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => real_inner_comm _ _)
    have h6 (x : M) : ⟪ψ x, G x⟫ = ⟪ψ x, ContinuousLinearMap.adjoint (B x) (u x)⟫ -
        ∑ i, ⟪ψ x, frameDeriv e i (a i) x + frameDivergence he i x • a i x⟫ := by
      have h7 (i : ι) : frameDeriv e i (a i) x = ContinuousLinearMap.adjoint (γ i)
          (frameDeriv e i u x) := frameDeriv_clm_apply e i _ (hu.mdifferentiableAt (by simp))
      have h8 : B' x (u x) = ContinuousLinearMap.adjoint (B x) (u x) -
          ∑ i, frameDivergence he i x • a i x := by
        simp only [B', sub_apply, sum_apply]
        rfl
      simp only [G, h7, h8, neg_apply, ← inner_sum, ← inner_sub_right, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      congr 1
      abel
    have h7 := h ψ hψ hψc
    simp only [h5] at h7
    rw [integral_add (integrable_finsetSum _ fun i _ =>
      hi (contMDiff_frameDeriv (he' i) hψ).continuous (h4 i) (ha i).continuous)
      (hi hψ.continuous hψc hBu), integral_finsetSum _ fun i _ =>
      hi (contMDiff_frameDeriv (he' i) hψ).continuous (h4 i) (ha i).continuous] at h7
    simp only [h6, h2] at h7 ⊢
    rw [integral_sub (hi hψ.continuous hψc hBu) (integrable_finsetSum _ fun i _ =>
      hi hψ.continuous hψc (h3 i)), integral_finsetSum _ fun i _ => hi hψ.continuous hψc (h3 i),
      sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    exact h7
  have h2 : ∀ᵐ x ∂frameVolume e, G x = 0 :=
    ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hG.locallyIntegrable fun g hg hgc => by
      have hi : Integrable (fun x => g x • G x) (frameVolume e) :=
        (hg.continuous.smul hG).integrable_of_hasCompactSupport hgc.smul_right
      refine ext_inner_left ℝ fun v => ?_
      rw [inner_zero_right, ← integral_inner hi, ← h1 (fun x => g x • v) (hg.smul contMDiff_const)
        hgc.smul_right]
      simp only [real_inner_smul_left, real_inner_smul_right]
  exact congrFun (Measure.eq_of_ae_eq h2 hG continuous_const) x

/-- **Unique continuation for the functions orthogonal to the range** of an operator of Dirac
type. -/
theorem IsDiracSymbol.ae_eq_zero_of_integral_eq_zero [PreconnectedSpace M] [Nonempty ι]
    (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ)
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) {p : M → W} (hp : MemLp p 2 (frameVolume e))
    (h : ∀ ψ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪p x, ∑ i, γ i (frameDeriv e i ψ x) + B x (ψ x)⟫ ∂frameVolume e = 0)
    {O : Set M} (hO : IsOpen O) (hne : O.Nonempty)
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ O → p x = 0) : p =ᵐ[frameVolume e] 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨u, hu, hpu⟩ := hγ.exists_contMDiff_ae_eq he hB hp h
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B', hB', h1⟩ := exists_adjoint_eq he hB.continuous hu fun ψ hψ hψc => by
    rw [← h ψ hψ hψc]
    refine integral_congr_ae ?_
    filter_upwards [hpu] with x hx
    rw [hx]
  have h3 : EqOn u 0 O := by
    refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) ?_ hO hu.continuous.continuousOn
      continuousOn_const
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [hpu, h0] with x h4 h5 hx
    rw [← h4, h5 hx, Pi.zero_apply]
  have h2 := hγ.adjoint.eqOn_zero_of_sum_add_eq_zero he isOpen_univ
    isPreconnected_univ (hu.of_le (m := 2) ENat.LEInfty.out).contMDiffOn hB'.continuousOn
    (fun x _ => h1 x) (mem_univ x₀) (eventually_of_mem (hO.mem_nhds hx₀) fun x hx => h3 hx)
  exact hpu.trans (.of_eq (funext fun x => h2 (mem_univ x)))

end FurtherProofs.PropertyP

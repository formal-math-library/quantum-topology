/-
The cokernel of the linearised monopole equations of a family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Functionals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation.Core
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OwnMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.SpinorContinuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearMetrics

/-!
# The cokernel of the monopole equations of a family

Consider a solution of the monopole equations of a family, whose spinor is not zero on any
component.  Sections orthogonal to the range of the linearised equations vanish, if they are
orthogonal to the self-dual forms with support in an open set outside the necks which meets each
component: they vanish on a part of this set, and so everywhere, by unique continuation.  Functions
are in the range.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem.exists_orthogonal`: the cokernel
  over the metric of the parameter.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem.eq_zero_of_forall_form`: self-dual
  forms detect the cokernel.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem.exists_apply_eq`: functions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Function
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {u : M → PairSpace}

private theorem memLp_toContinuousLinearMap {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (B : V →ₗ[ℝ] V →ₗ[ℝ] W) {f : X → V} (hf : MemLp f ∞ μ) :
    MemLp (fun x => (B (f x)).toContinuousLinearMap) ∞ μ :=
  B.toContinuousBilinearMap.comp_memLp' hf

/-- The first component of a Fredholm operator has closed range. -/
private theorem isClosed_map_fst {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : X →L[ℝ] V × W} (hA : A.IsFredholm) :
    IsClosed (A.range.map (LinearMap.fst ℝ V W) : Set V) := by
  have : FiniteDimensional ℝ ((V × W) ⧸ A.range) := hA.finite_coker
  have h1 : IsClosed ((A.range.map (LinearMap.fst ℝ V W)).comap (LinearMap.fst ℝ V W) :
      Set (V × W)) := by
    rw [Submodule.comap_map_eq]
    exact Submodule.isClosed_mono_of_finiteDimensional_quotient hA.isClosed_range le_sup_left
  exact h1.preimage (continuous_id.prodMk continuous_const : Continuous fun v : V => (v, (0 : W)))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Functionals on sections of class `L²_1` are determined by smooth sections. -/
private theorem apply_eq_zero {F : MetricBundle T PairSpace} (A : F.jets →L[ℝ] ℝ)
    (h : ∀ K w, HasCompactSupport w → F.IsJet K.1 w → A K = 0) (K : F.jets) : A K = 0 :=
  MetricBundle.jets_induction (P := fun K => A K = 0) (isClosed_eq A.continuous continuous_const)
    h K

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The centres are bounded. -/
theorem Family.IsCentre.exists_norm_le {P : S.Family Λ} (hu : P.IsCentre u) :
    ∃ C : ℝ≥0, ∀ x, ‖u x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hu.exists_orderSize_le 0
  refine ⟨C, fun x => ?_⟩
  have h := hC x
  rw [MetricBundle.orderSize_zero, enorm_eq_nnnorm] at h
  exact_mod_cast h

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Smooth values do not depend on the metric. -/
private theorem isSmooth_of_stretch {G : T.Stretch} {η : M → PairSpace}
    (h : (S.stretch G).targets.IsSmooth η) : S.targets.IsSmooth η := fun k => by
  have h1 : S.targets.turn k = (S.stretch G).targets.turn k := rfl
  unfold MetricBundle.read
  rw [h1]
  exact h k

omit [SigmaCompactSpace M] in
/-- Sections orthogonal to the range of an operator for another metric. -/
private theorem inner_diracOperator_eq_zero {G : T.Stretch}
    {A : Lp PairSpace 2 (T.stretch G).volume →L[ℝ] Lp PairSpace 2 (T.stretch G).volume}
    {L : S.pairs.jets → Lp PairSpace 2 T.volume}
    (hL : ∀ K K' w, S.pairs.IsJet K.1 w → (S.stretch G).pairs.IsJet K'.1 (stretchPair G w) →
      L K =ᵐ[T.volume] (S.stretch G).pairs.diracOperator pairSymbol A K')
    {p : Lp PairSpace 2 T.volume} (hp : ∀ K, ⟪p, L K⟫ = 0)
    {q : Lp PairSpace 2 (T.stretch G).volume} (hq : ∀ f : M → PairSpace,
      ∫ x, ⟪q x, f x⟫ ∂(T.stretch G).volume = ∫ x, ⟪p x, f x⟫ ∂T.volume)
    (K : (S.stretch G).pairs.jets) :
    ⟪q, (S.stretch G).pairs.diracOperator pairSymbol A K⟫ = 0 := by
  refine apply_eq_zero (innerSL ℝ q ∘L (S.stretch G).pairs.diracOperator pairSymbol A)
    (fun K w hw hK => ?_) K
  set v : M → PairSpace := fun x => (stretchEquiv G x).symm (w x)
  have hv : stretchPair G v = w := funext fun x => (stretchEquiv_apply G v x).symm.trans
    ((stretchEquiv G x).apply_symm_apply _)
  have hvs : S.pairs.IsSmooth v := by
    obtain ⟨h5, h6⟩ := MetricBundle.isSmooth_prod.1 (hv.symm ▸ hK.isSmooth)
    exact MetricBundle.isSmooth_prod.2 ⟨((MetricBundle.trivial T ℝ).isSmooth_components G).1 h5, h6⟩
  have hvc : HasCompactSupport v := hw.mono fun x hx h => hx (by simp [v, h])
  obtain ⟨K', hK'⟩ := hvs.exists_isJet hvc
  have h5 := hL K' K v hK' (hv.symm ▸ hK)
  refine (L2.inner_def _ _).trans ((hq _).trans ?_)
  rw [← hp K', L2.inner_def]
  exact integral_congr_ae (h5.mono fun x hx => congrArg _ hx.symm)

section Cokernel

variable {κ : Type*} {P : S.Family Λ} {l : Λ} {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M}
  {J : κ → Set ℝ} (hN : P.IsNeckSystem l Ω t N J) {Φ : Type*} [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {c : Λ → (M → PairSpace) → Φ}
include hN

variable (hu : P.IsCentre u) (h0 : (P.problem c).equation (l, u) = 0)
  {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
  (hL : (P.problem c).IsLinearization (l, u) L)
include hu h0 hL

/-- **The cokernel over the metric of the parameter.** -/
theorem Family.IsNeckSystem.exists_orthogonal {p : Lp PairSpace 2 T.volume}
    (hp : ∀ K, ⟪p, (L (0, K)).1⟫ = 0) :
    ∃ (B : Lp PairSpace 2 (T.stretch (P.metric l)).volume →L[ℝ]
        Lp PairSpace 2 (T.stretch (P.metric l)).volume)
      (hY : MemLp (fun x => (pairProduct (stretchPair (P.metric l) u x)).toContinuousLinearMap)
        ∞ (T.stretch (P.metric l)).volume) (q : Lp PairSpace 2 (T.stretch (P.metric l)).volume),
      (S.stretch (P.metric l)).pairs.IsSliced Ω t N B ∧
      (S.stretch (P.metric l)).IsLinearisedOn (stretchPair (P.metric l) u)
        (fieldMulL _ _ hY + B) Ω ∧
      (∀ K, ⟪q, (S.stretch (P.metric l)).pairs.diracOperator pairSymbol
        (fieldMulL _ _ hY + B) K⟫ = 0) ∧
      ∀ f : M → PairSpace,
        ∫ x, ⟪q x, f x⟫ ∂(T.stretch (P.metric l)).volume = ∫ x, ⟪p x, f x⟫ ∂T.volume := by
  have h1 : ∀ x ∉ P.core, (P.metric l).toFun x = 1 := fun x => P.metric_eq_one l
  obtain ⟨q, -, hq⟩ := (P.metric l).exists_integral_inner_eq P.isCompact_core h1 p
  obtain ⟨B, hB, h2⟩ := hN.exists_isSliced hu h0 hL
  generalize P.metric l = G at *
  have hu' := S.isSmooth_stretchPair G hu.isSmooth
  have hY : MemLp (fun x => (pairProduct (stretchPair G u x)).toContinuousLinearMap) ∞
      (T.stretch G).volume := by
    obtain ⟨C, hC⟩ := hu.exists_norm_le
    obtain ⟨C', hC'⟩ := G.exists_enorm_components_le ℝ P.isCompact_core h1
    refine memLp_toContinuousLinearMap _ (memLp_top_of_bound
      hu'.stronglyMeasurable.aestronglyMeasurable (C' * C + C) (ae_of_all _ fun x => ?_))
    have h4 : ‖G.components (fun y => (u y).fst) x‖ ≤ C' * ‖u x‖ := by
      have h5 := hC' (fun y => (u y).fst) x
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h5
      have h6 : ‖G.components (fun y => (u y).fst) x‖ ≤ C' * ‖(u x).fst‖ := by exact_mod_cast h5
      exact h6.trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ _) C'.2)
    have h5 : ‖(u x).snd‖ ≤ ‖u x‖ := WithLp.norm_snd_le _ _
    have h6 : ‖stretchPair G u x‖ ^ 2 = ‖G.components (fun y => (u y).fst) x‖ ^ 2 +
      ‖(u x).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h6.trans_le ?_)
    have h7 := h4.trans (mul_le_mul_of_nonneg_left (hC x) C'.2)
    nlinarith [norm_nonneg (G.components (fun y => (u y).fst) x), norm_nonneg (u x).snd,
      h5.trans (hC x), mul_nonneg C'.2 C.2]
  obtain ⟨h3, h4⟩ := h2 hY
  exact ⟨B, hY, q, hB, h3, inner_diracOperator_eq_zero h4 hp hq, hq⟩

variable {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {R : ℝ} (hR : S.targets.IsCurvatureBound R)
  (hM : ∀ V : Set M, IsClopen V → V.Nonempty → ∃ x ∈ V, (u x).snd ≠ 0)
include hτ hR hM

/-- **Self-dual forms detect the cokernel** of the linearised problem. -/
theorem Family.IsNeckSystem.eq_zero_of_forall_form {O : Set M} (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (hne : ∀ V : Set M, IsClopen V → V.Nonempty → (V ∩ O).Nonempty)
    {p : Lp PairSpace 2 T.volume} (hp : ∀ K, ⟪p, (L (0, K)).1⟫ = 0)
    (hη : ∀ η, S.IsForm η → tsupport η ⊆ O → ∫ x, ⟪p x, η x⟫ ∂T.volume = 0) : p = 0 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have h1 : ∀ x ∉ P.core, (P.metric l).toFun x = 1 := fun x => P.metric_eq_one l
  obtain ⟨B, hY, q, hB, h2, hq, hqp⟩ := hN.exists_orthogonal hu h0 hL hp
  have hP := (MetricFrame.isProductSystem_stretch (P.metric l)).2 hN.isProductSystem
  have hne' (x : M) : ∃ y ∈ connectedComponent x ∩ O, (u y).snd ≠ 0 := by
    have hC : IsClopen (connectedComponent x) := isClopen_connectedComponent
    obtain ⟨y, hy, hy0⟩ := hM _ hC ⟨x, mem_connectedComponent⟩
    exact hN.exists_ne_zero hu.isSmooth h0 hC.isOpen isPreconnected_connectedComponent hy hy0 hO
      ((hne _ hC ⟨x, mem_connectedComponent⟩).mono fun z hz => ⟨hz.1, hOΩ hz.2, hz.2⟩)
  generalize P.metric l = G at *
  obtain ⟨R', hR'⟩ := S.exists_isCurvatureBound_stretch h1 P.isCompact_core hR
  have hτ' := hτ.stretch P.isCompact_core h1
  have hu' := S.isSmooth_stretchPair G hu.isSmooth
  obtain ⟨C, hC⟩ := hu.exists_norm_le
  have h3 (x : M) : ‖(stretchPair G u x).snd‖ ≤ C := (WithLp.norm_snd_le _ (u x)).trans (hC x)
  have h4 : (S.stretch G).IsLinearisedOn (stretchPair G u) (fieldMulL _ _ hY + B) O :=
    ⟨fun f hf => h2.coeFn_of_support f (hf.mono fun x hx h => hx fun h' => h (hOΩ h')),
      h2.coeFn_gaugeDirection⟩
  have h5 := h4.ae_eq_zero hu' h3 hτ' hR' hO hq fun η h5 h6 h7 h8 =>
    (hqp η).trans (hη η ⟨isSmooth_of_stretch h5, h6, h8⟩ h7)
  have h6 : IsOpen (O ∩ {x | ‖(u x).snd‖ ≠ 0}) := hO.inter
    (isOpen_ne_fun (MetricBundle.isSmooth_prod.1 hu.isSmooth).2.continuous_norm continuous_const)
  have h7 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ univ → q x = 0 :=
    PropertyP.ae_eq_zero_of_forall_mem fun x _ => by
      obtain ⟨y, hy, hy0⟩ := hne' x
      exact ⟨_, isOpen_connectedComponent.mem_nhds mem_connectedComponent,
        hB.ae_eq_zero hP (S.stretch G).isParallelSymbol_pairSymbol isDiracSymbol_pairSymbol hτ' hR'
          hY hq (fun v hv => (S.stretch G).isParallelPairing_pairProduct.isSmooth hu' hv)
          isPreconnected_connectedComponent h6
          ⟨y, hy.1, hOΩ hy.2, hy.2, norm_ne_zero_iff.2 hy0⟩
          (h5.mono fun x h h' => h h'.1 (norm_ne_zero_iff.1 h'.2))⟩
  refine inner_self_eq_zero.1 ((L2.inner_def p p).trans ((hqp p).symm.trans
    (integral_eq_zero_of_ae ?_)))
  filter_upwards [h7] with x h8
  rw [h8 (mem_univ x)]
  exact inner_zero_left _

/-- **Functions are in the range** of the linearised problem at an irreducible solution. -/
theorem Family.IsNeckSystem.exists_apply_eq (hF : (L ∘L .inr ℝ Λ S.pairs.jets).IsFredholm)
    {f : Lp PairSpace 2 T.volume}
    (hf : ∀ᵐ x ∂T.volume, (∀ i : Fin 3, (f x).fst i.succ = 0) ∧ (f x).snd = 0) :
    ∃ K, (L (0, K)).1 = f := by
  set D := (L ∘L .inr ℝ Λ S.pairs.jets).range.map (LinearMap.fst ℝ (Lp PairSpace 2 T.volume) Φ)
  have : CompleteSpace D := (isClosed_map_fst hF).completeSpace_coe
  suffices h : f ∈ Dᗮᗮ by
    rw [D.orthogonal_orthogonal] at h
    obtain ⟨_, ⟨K, rfl⟩, hK⟩ := h
    exact ⟨K, hK⟩
  refine (Submodule.mem_orthogonal _ _).2 fun p hp => ?_
  have h1 : ∀ x ∉ P.core, (P.metric l).toFun x = 1 := fun x => P.metric_eq_one l
  obtain ⟨B, hY, q, hB, h2, hq, hqp⟩ := hN.exists_orthogonal hu h0 hL
    fun K => (Submodule.mem_orthogonal' _ _).1 hp _ ⟨_, ⟨K, rfl⟩, rfl⟩
  generalize P.metric l = G at *
  obtain ⟨R', hR'⟩ := S.exists_isCurvatureBound_stretch h1 P.isCompact_core hR
  obtain ⟨C, hC⟩ := hu.exists_norm_le
  have h3 (x : M) : ‖(stretchPair G u x).snd‖ ≤ C := (WithLp.norm_snd_le _ (u x)).trans (hC x)
  have h4 := h2.ae_fst_zero_eq_zero (S.isSmooth_stretchPair G hu.isSmooth) h3 hM
    (hτ.stretch P.isCompact_core h1) hR' hq
  obtain ⟨_, -, h5, -⟩ := G.exists_volume_le P.isCompact_core h1
  rw [L2.inner_def, ← hqp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h4, (Measure.absolutelyContinuous_of_le_smul h5).ae_le hf] with x h6 h7
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [h6, h7.1, h7.2]

end Cokernel

end FurtherProofs.MonopoleKnot.SpincBundle

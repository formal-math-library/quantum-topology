/-
The linearised problem of a family of monopole equations over the metric of the parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Cokernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SpinorIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Cokernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GaugeValues
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.BoundedSlices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.NeckOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces

/-!
# The linearised problem over its own metric

A family of Seiberg-Witten equations with varying metrics has all its fields over one metric.  Over
the metric of the parameter its linearisation at a solution is an operator of Dirac type.  The
derivative of the perturbations is a part of order zero, which acts along the slices of the necks.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem.exists_isSliced`.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MonopoleFloer Filter MeasureTheory WithLp
open FurtherProofs.PropertyP (coeFn_lpSmul lpSmul)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {u w : M → PairSpace} {G : T.Stretch} {P : S.Family Λ} {l : Λ}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The values of the linearised equations with a further term. -/
private theorem coeFn_diracOperator_add {K : S.pairs.jets} (hK : S.pairs.IsJet K.1 w)
    (hY : MemLp (fun x => (pairProduct (u x)).toContinuousLinearMap) ∞ T.volume)
    (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume) :
    S.pairs.diracOperator pairSymbol (fieldMulL _ _ hY + B) K =ᵐ[T.volume]
      fun x => S.linearisation u w x + B (S.pairs.jetValue K) x := by
  filter_upwards [hK.coeFn_diracOperator_fieldMulL pairSymbol hY B] with x hx
  exact hx.trans (add_assoc _ _ _).symm

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- Square-integrable functions for two metrics. -/
theorem exists_lpEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set M}
    (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) :
    (∀ p : M → Prop, (∀ᵐ x ∂(T.stretch G).volume, p x) ↔ ∀ᵐ x ∂T.volume, p x) ∧
      ∃ ι : Lp V 2 T.volume ≃L[ℝ] Lp V 2 (T.stretch G).volume,
        (∀ f, ι f =ᵐ[T.volume] f) ∧ ∀ f, ι.symm f =ᵐ[T.volume] f := by
  obtain ⟨C, hC, h1, h2⟩ := G.exists_volume_le hK hG
  have h3 := Measure.absolutelyContinuous_of_le_smul h2
  obtain ⟨ι, hι⟩ := PropertyP.exists_lpEquiv (W := V) h1 hC h2 hC
  refine ⟨fun p => ⟨fun h => h3.ae_le h,
    fun h => (Measure.absolutelyContinuous_of_le_smul h1).ae_le h⟩, ι, fun f => h3.ae_le (hι f),
      fun f => ?_⟩
  have h4 : ι (ι.symm f) =ᵐ[T.volume] ι.symm f := h3.ae_le (hι (ι.symm f))
  rw [ι.apply_symm_apply] at h4
  exact h4.symm

variable [T2Space M] {κ : Type*} {Ω : Set M} {t : κ → M → ℝ}
  {N : κ → Set M} {J : κ → Set ℝ} (hN : P.IsNeckSystem l Ω t N J) {Φ : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {c : Λ → (M → PairSpace) → Φ}
include hN

variable (hu : P.IsCentre u)
include hu

/-- **The derivative of the perturbations** of a family which act on disjoint necks. -/
private theorem Family.IsNeckSystem.exists_isTermDeriv :
    ∃ B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume, P.IsTermDeriv l u B ∧
      (∀ f, (∀ᵐ x ∂T.volume, ∀ k, x ∈ N k → x ∉ Ω → f x = 0) → B f = 0) ∧
      ∀ k (χ : ℝ → ℝ), ContMDiff I 𝓘(ℝ) ∞ ((N k).indicator fun x => χ (t k x)) →
        (∃ c, ∀ x, |(N k).indicator (fun x => χ (t k x)) x| ≤ c) →
          ∀ f f' : Lp PairSpace 2 T.volume,
            f' =ᵐ[T.volume] (fun x => (N k).indicator (fun x => χ (t k x)) x • f x) →
              B f' =ᵐ[T.volume] fun x => (N k).indicator (fun x => χ (t k x)) x • B f x := by
  obtain ⟨v, -, hv, -⟩ := hu.exists_isConstantFarOut
  choose C hC using fun m => (hv m).exists_fieldNorm_le hu.isSmooth hu.exists_orderSize_le
  choose B hB hB0 hBθ using fun m => (P.neckTerm m).exists_operator hu.isSmooth (hC m)
  have hsum (f : Lp PairSpace 2 T.volume) : (∑ m, P.coefficient m l • B m) f =ᵐ[T.volume]
      fun x => ∑ m, P.coefficient m l • B m f x := by
    have h2 : (∑ m, P.coefficient m l • B m) f = ∑ m, P.coefficient m l • B m f := by
      simp
    rw [h2]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun m => P.coefficient m l • B m f,
      ae_all_iff.2 fun m => Lp.coeFn_smul (P.coefficient m l) (B m f)] with x h3 h4
    rw [h3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => h4 m
  refine ⟨∑ m, P.coefficient m l • B m, fun J w hJ => ?_, fun f hf => ?_,
    fun k χ hχ hχ' f f' hf => ?_⟩
  · filter_upwards [hsum (S.pairs.jetValue J), ae_all_iff.2 fun m => hB m J w hJ] with x h2 h3
    rw [h2]
    exact (HasDerivAt.fun_sum fun m _ => (h3 m).const_smul (P.coefficient m l)).const_add _
  · rw [sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases hN.coefficient_eq_zero_or m with h2 | ⟨h2, k, h3, -⟩
    · rw [h2, zero_smul, zero_apply]
    · refine (congrArg (P.coefficient m l • ·) (hB0 m f ?_)).trans (smul_zero _)
      filter_upwards [hf] with x hx hxm
      exact hx k (h3 hxm) fun h => h2.le_bot ⟨h, hxm⟩
  · have h2 (m : P.Index) : P.coefficient m l = 0 ∨ B m f' =ᵐ[T.volume]
        fun x => (N k).indicator (fun x => χ (t k x)) x • B m f x := by
      refine (hN.coefficient_eq_zero_or m).imp_right fun ⟨_, k', h3, _, h4⟩ =>
        hBθ m _ hχ hχ' ?_ f f' hf
      by_cases hk : k' = k
      · subst hk
        exact ⟨χ, fun x hx => by rw [indicator_of_mem (h3 hx), h4 x (h3 hx)]⟩
      · exact ⟨0, fun x hx => indicator_of_notMem (fun h =>
          hk (hN.isProductSystem.eq_of_mem _ _ x (h3 hx) h)) _⟩
    have h3 : ∀ᵐ x ∂T.volume, ∀ m, P.coefficient m l • B m f' x =
        P.coefficient m l • (N k).indicator (fun x => χ (t k x)) x • B m f x :=
      ae_all_iff.2 fun m => (h2 m).elim (fun h => ae_of_all _ fun x => by
        rw [h, zero_smul, zero_smul]) fun h => h.mono fun x hx => congrArg _ hx
    filter_upwards [hsum f', hsum f, h3] with x h4 h5 h6
    rw [h4, h5, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => (h6 m).trans (smul_comm _ _ _)

/-- The derivative of the perturbations as an operator over the metric of the parameter. -/
private theorem Family.IsNeckSystem.exists_operator :
    ∃ (B' : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume)
      (B : Lp PairSpace 2 (T.stretch (P.metric l)).volume →L[ℝ]
        Lp PairSpace 2 (T.stretch (P.metric l)).volume),
      P.IsTermDeriv l u B' ∧ (S.stretch (P.metric l)).pairs.IsSliced Ω t N B ∧
      (∀ f, (∀ᵐ x ∂(T.stretch (P.metric l)).volume, x ∉ Ω → f x = 0) → B f = 0) ∧
      ∀ (K : S.pairs.jets) (K' : (S.stretch (P.metric l)).pairs.jets) w, S.pairs.IsJet K.1 w →
        (S.stretch (P.metric l)).pairs.IsJet K'.1 (stretchPair (P.metric l) w) →
          B ((S.stretch (P.metric l)).pairs.jetValue K') =ᵐ[T.volume] B' (S.pairs.jetValue K) := by
  obtain ⟨B', hB', hB0, hBθ⟩ := hN.exists_isTermDeriv hu
  obtain ⟨hμ, ι, hι, hι'⟩ := exists_lpEquiv (G := P.metric l) PairSpace P.isCompact_core
    fun x hx => P.metric_eq_one l hx
  obtain ⟨B, hB⟩ : ∃ B : Lp PairSpace 2 (T.stretch (P.metric l)).volume →L[ℝ]
      Lp PairSpace 2 (T.stretch (P.metric l)).volume, ∀ f, B f = ι (B' (ι.symm f)) :=
    ⟨ι.toContinuousLinearMap ∘L B' ∘L ι.symm.toContinuousLinearMap, fun f => rfl⟩
  have h1 (f) (hf : ∀ᵐ x ∂T.volume, ∀ k, x ∈ N k → x ∉ Ω → f x = 0) : B f = 0 := by
    rw [hB, hB0, map_zero]
    filter_upwards [hf, hι' f] with x h1 h2 k h3 h4
    exact h2.trans (h1 k h3 h4)
  refine ⟨B', B, hB', ⟨fun {K v} hK _ hv => h1 _ ?_, fun k χ hχ f => ?_⟩,
    fun f hf => h1 f (((hμ _).1 hf).mono fun x hx k _ h3 => hx h3), fun K K' w hK hK' => ?_⟩
  · refine ((hμ _).1 hK.fst_ae_eq).mono fun x hx k _ h3 => hx.trans ?_
    exact image_eq_zero_of_notMem_tsupport fun h => h3 (hv h)
  · obtain ⟨C, hC⟩ := hχ.exists_bound
    have h2 := hBθ k χ hχ.contMDiff ⟨C, fun x => (hC x).1⟩ (ι.symm f)
      (ι.symm (lpSmul PairSpace hχ f)) (by
        filter_upwards [hι' f, hι' (lpSmul PairSpace hχ f), (hμ _).1 (coeFn_lpSmul hχ f)]
          with x h2 h3 h4
        rw [h3, h4, h2])
    refine Lp.ext ((hμ _).2 ?_)
    filter_upwards [h2, hι (B' (ι.symm (lpSmul PairSpace hχ f))), hι (B' (ι.symm f)),
      (hμ _).1 (coeFn_lpSmul hχ (B f))] with x h2 h3 h4 h5
    rw [h5, hB, hB, h3, h2, h4]
  · have h2 : B ((S.stretch (P.metric l)).pairs.jetValue K') = ι (B' (S.pairs.jetValue K)) := by
      rw [← ι.symm_apply_apply (S.pairs.jetValue K), ← hB, ← sub_eq_zero, ← map_sub]
      refine h1 _ ?_
      filter_upwards [(hμ _).1 (Lp.coeFn_sub ((S.stretch (P.metric l)).pairs.jetValue K')
        (ι (S.pairs.jetValue K))), hι (S.pairs.jetValue K), hK.fst_ae_eq,
          (hμ _).1 hK'.fst_ae_eq] with x h2 h3 h4 h5 k h6 _
      have h7 : stretchPair (P.metric l) w x = w x := by
        rw [← matrixMap_apply, hN.metric_eq_one k h6, matrixMap_one, ContinuousLinearMap.id_apply]
      rw [h2, Pi.sub_apply, sub_eq_zero, h3]
      exact h5.trans (h7.trans h4.symm)
    rw [h2]
    exact hι _

variable (h0 : (P.problem c).equation (l, u) = 0)
  {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
  (hL : (P.problem c).IsLinearization (l, u) L)
include h0 hL

/-- **The linearised problem over its own metric** is an operator of Dirac type with a part of order
zero along the slices of the necks. -/
theorem Family.IsNeckSystem.exists_isSliced :
    ∃ B : Lp PairSpace 2 (T.stretch (P.metric l)).volume →L[ℝ]
        Lp PairSpace 2 (T.stretch (P.metric l)).volume,
      (S.stretch (P.metric l)).pairs.IsSliced Ω t N B ∧
      ∀ hY : MemLp (fun x => (pairProduct (stretchPair (P.metric l) u x)).toContinuousLinearMap)
          ∞ (T.stretch (P.metric l)).volume,
        (S.stretch (P.metric l)).IsLinearisedOn (stretchPair (P.metric l) u)
          (fieldMulL _ _ hY + B) Ω ∧
        ∀ (K : S.pairs.jets) (K' : (S.stretch (P.metric l)).pairs.jets) w, S.pairs.IsJet K.1 w →
          (S.stretch (P.metric l)).pairs.IsJet K'.1 (stretchPair (P.metric l) w) →
            (L (0, K)).1 =ᵐ[T.volume] (S.stretch (P.metric l)).pairs.diracOperator pairSymbol
              (fieldMulL _ _ hY + B) K' := by
  obtain ⟨B', B, hB', hB, hB0, hBB'⟩ := hN.exists_operator hu
  have hμ := (exists_lpEquiv (G := P.metric l) PairSpace P.isCompact_core
    fun x hx => P.metric_eq_one l hx).1
  refine ⟨B, hB, fun hY => ?_⟩
  have h1 (K : S.pairs.jets) (K' : (S.stretch (P.metric l)).pairs.jets) w
      (hK : S.pairs.IsJet K.1 w)
      (hK' : (S.stretch (P.metric l)).pairs.IsJet K'.1 (stretchPair (P.metric l) w)) :
      (S.stretch (P.metric l)).pairs.diracOperator pairSymbol (fieldMulL _ _ hY + B) K'
        =ᵐ[T.volume] fun x => (S.stretch (P.metric l)).linearisation (stretchPair (P.metric l) u)
          (stretchPair (P.metric l) w) x + B' (S.pairs.jetValue K) x := by
    filter_upwards [(hμ _).1 (coeFn_diracOperator_add hK' hY B), hBB' K K' w hK hK'] with x h1 h2
    rw [h1, h2]
  refine ⟨⟨fun f hf => ?_, fun ξ J hξ hξc hJ => ?_⟩, fun K K' w hK hK' => ?_⟩
  · rw [add_apply, hB0 f hf, add_zero]
    exact coeFn_fieldMulL hY f
  · obtain ⟨K, hK⟩ := (isSmooth_gaugeDirection hξ hu.isSmooth).exists_isJet
      (hasCompactSupport_gaugeDirection hξc)
    rw [← stretchPair_gaugeDirection] at hJ
    refine (hμ _).2 ?_
    filter_upwards [h1 K J _ hK hJ, hB' K _ hK] with x h2 h3
    rw [h2, h3.unique (P.hasDerivAt_term_gaugeDirection l hξ hu.isSmooth x)]
    exact P.linearisation_gaugeDirection_add hu.isSmooth h0 hξ x
  · filter_upwards [(hL 0 K w hK).1, hB' K w hK, h1 K K' w hK hK'] with x h2 h3 h4
    rw [h4]
    exact h2.unique (hasDerivAt_sliceEquation_zero (P := P.problem c) (z := (l, u)) hu.isSmooth
      hK.isSmooth h3)

end FurtherProofs.MonopoleKnot.SpincBundle

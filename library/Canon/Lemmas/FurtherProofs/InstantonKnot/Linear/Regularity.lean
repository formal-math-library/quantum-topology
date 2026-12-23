/-
Regularity of weak solutions of systems of Dirac type between metric bundles.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.WeakSolution

/-!
# Regularity of weak solutions

A weak solution `f` of a system `∑ i, γ i (∇ i f) = h` of Dirac type with a parallel symbol, where
`f` and `h` are square integrable on compact sets, is of class `L²_1` on compact sets: its product
with a smooth function with compact support is a section of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.exists_isWeakFrameDeriv_smul`: functions on a manifold with a
  frame.
* `FurtherProofs.InstantonKnot.MetricBundle.IsWeakSolution.exists_jet_smul`: sections.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter TopologicalSpace
open FurtherProofs.PropertyP (IsDiracSymbol doubleSymbol doubleSymbol_skew doubleSymbol_anticomm
  convergesInMean_field)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Products with a continuous field of linear maps with compact support. -/
theorem memLp_field {X V W : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [SecondCountableTopologyEither X (V →L[ℝ] W)]
    {L : X → V →L[ℝ] W} (hL : Continuous L) (hc : HasCompactSupport L) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {f : X → V} (hf : ∀ K : Set X, IsCompact K → MemLp f p (ν.restrict K)) :
    MemLp (fun x => L x (f x)) p ν := by
  have h0 : ∀ x ∉ tsupport L, L x (f x) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_apply]
  exact ((convergesInMean_field hL hc hp (.const (hf _ hc))).of_restrict
    (isClosed_tsupport L).measurableSet (fun _ => h0) h0).2.1

/-- Products with a continuous function with compact support. -/
theorem memLp_smul {X V : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SecondCountableTopologyEither X (V →L[ℝ] V)] {θ : X → ℝ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {f : X → V}
    (hf : ∀ K : Set X, IsCompact K → MemLp f p (ν.restrict K)) :
    MemLp (fun x => θ x • f x) p ν :=
  memLp_field (L := fun x => θ x • ContinuousLinearMap.id ℝ V) (hθ.smul continuous_const)
    hc.smul_right hp hf

/-- Products of square integrable functions are integrable. -/
theorem integrable_inner_of_memLp {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f g : X → V} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : Integrable (fun x => ⟪f x, g x⟫) ν :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr <| by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Regularity on a manifold with a frame** for systems of Dirac type between two spaces. -/
theorem exists_isWeakFrameDeriv_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {γ : ι → V →L[ℝ] W}
    (hγ : IsDiracSymbol γ) {h : M → W} {k : M → V} (hh : MemLp h 2 (frameVolume e))
    (hk : MemLp k 2 (frameVolume e))
    (hw : ∀ φ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪h x, ∑ i, γ i (frameDeriv e i φ x)⟫ ∂frameVolume e = ∫ x, ⟪k x, φ x⟫ ∂frameVolume e)
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) :
    ∃ (K : Set M) (g : ι → M → W), IsCompact K ∧ tsupport θ ⊆ K ∧
      (∀ i, MemLp (g i) 2 (frameVolume e)) ∧
      (∀ i, IsWeakFrameDeriv he i (fun x => θ x • h x) (g i)) ∧ ∀ i, ∀ x ∉ K, g i x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  set ε := WithLp.prodContinuousLinearEquiv 2 ℝ V W
  set L₁ : V →L[ℝ] WithLp 2 (V × W) := ε.symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ V W
  set L₂ : W →L[ℝ] WithLp 2 (V × W) := ε.symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ V W
  set P₁ : WithLp 2 (V × W) →L[ℝ] V := ContinuousLinearMap.fst ℝ V W ∘L ε.toContinuousLinearMap
  set P₂ : WithLp 2 (V × W) →L[ℝ] W := ContinuousLinearMap.snd ℝ V W ∘L ε.toContinuousLinearMap
  choose G hG hGw using fun i => FrameDiracType.exists_isWeakFrameDeriv_smul_of_weakSolution he
    (σ := doubleSymbol γ) (fun i p q => doubleSymbol_skew γ i p q)
    (fun i j p => doubleSymbol_anticomm hγ i j p) (L₂.comp_memLp' hh) (L₁.comp_memLp' hk)
    (fun φ hφ hφc => by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) ((hw (fun x => P₁ (φ x))
        (P₁.contMDiff.comp hφ) (hφc.comp_left (map_zero P₁))).trans
          (integral_congr_ae (ae_of_all _ fun x => ?_)))
      · simp only [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frameDeriv_clm_apply e i P₁ (hφ.mdifferentiableAt (by simp)), WithLp.prod_inner_apply]
        show ⟪(0 : V), _⟫ + ⟪h x, γ i (frameDeriv e i φ x).fst⟫ = _
        rw [inner_zero_left, zero_add]
        rfl
      · show _ = ⟪L₁ (k x), φ x⟫
        rw [WithLp.prod_inner_apply]
        show _ = ⟪k x, (φ x).fst⟫ + ⟪(0 : W), _⟫
        rw [inner_zero_left, add_zero]
        rfl) hθ hc i
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_testCutoff e hc.isCompact
  have hK : tsupport θ ⊆ tsupport χ := fun x hx => subset_tsupport χ (by simp [(hχ1 x hx).1])
  have hm : LocallyIntegrable (fun x => θ x • h x) (frameVolume e) :=
    (memLp_smul hθ.continuous hc ENNReal.ofNat_ne_top fun K _ => hh.restrict K).locallyIntegrable
      one_le_two
  refine ⟨tsupport χ, fun i x => χ x • P₂ (G i x), hχc, hK, fun i =>
    memLp_smul hχ.continuous hχc ENNReal.ofNat_ne_top fun K _ => (P₂.comp_memLp' (hG i)).restrict K,
    fun i => ?_, fun i x hx => by simp [image_eq_zero_of_notMem_tsupport hx]⟩
  refine (((hGw i).clm_comp P₂).congr (f' := fun x => θ x • h x) (ae_of_all _ fun x => ?_)
    (ae_eq_refl _)).smul_left hχ (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) hχ).continuous hm |>.congr
        (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact map_smul P₂ (θ x) (L₂ (h x))
  · by_cases hx : x ∈ tsupport θ
    · simp [(hχ1 x hx).1]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · by_cases hx : x ∈ tsupport θ
    · simp [(hχ1 x hx).2]
    · simp [image_eq_zero_of_notMem_tsupport hx]

variable {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {f : M → V} {h : M → W} {θ : M → ℝ}

namespace MetricBundle

/-- Sections which are square integrable on compact sets, in a gauge. -/
theorem memLp_read_restrict (F : MetricBundle T V) (k : T.Index)
    (hf : ∀ K : Set M, IsCompact K → MemLp f 2 (T.volume.restrict K)) {K : Set (T.piece k)}
    (hK : IsCompact K) :
    MemLp (fun x : T.piece k => F.read k f x) 2
      ((frameVolume (T.gaugeFrame k)).restrict K) := by
  have h1 := hK.image continuous_subtype_val
  have h2 := (memLp_indicator_iff_restrict h1.measurableSet).2 (hf _ h1)
  refine ((F.memLp_read k h2).restrict K).ae_eq ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [read, read, indicator_of_mem (mem_image_of_mem _ hx)]

/-- The system in a gauge. -/
private theorem integral_piece_read (hP : IsParallelSymbol F F' γ) (hw : F'.IsWeakSolution γ f h)
    {φ : T.piece k → W} (hφ : ContMDiff I 𝓘(ℝ, W) ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x : T.piece k, ⟪F'.read k h x, φ x⟫ ∂frameVolume (T.gaugeFrame k) =
      ∫ x : T.piece k, ⟪F.read k f x, symbolMap (fun i => -ContinuousLinearMap.adjoint (γ i))
        (F'.pieceGradient k x (φ x, fun i => frameDeriv (T.gaugeFrame k) i φ x))⟫
          ∂frameVolume (T.gaugeFrame k) := by
  set γ' : Fin n → W →L[ℝ] V := fun i => -ContinuousLinearMap.adjoint (γ i)
  have hψ := F'.isSmooth_ofPiece hφ hc
  have h1 := hw _ hψ (F'.hasCompactSupport_ofPiece hc)
  have h2 (x : M) : -∑ i, ⟪γ i (f x), F'.deriv i (F'.ofPiece k φ) x⟫ =
      ⟪f x, symbolMap γ' (F'.gradient (F'.ofPiece k φ) x)⟫ := by
    rw [symbolMap_apply, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [← integral_neg] at h1
  simp only [h2] at h1
  rw [← T.integral_piece k fun x hx => by rw [F'.ofPiece_eq_zero _ hx, inner_zero_right],
    ← T.integral_piece k fun x hx => by
      rw [F'.gradient_ofPiece hφ hc, F'.forms.ofPiece_eq_zero _ hx, map_zero, inner_zero_right]]
    at h1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h1.trans
    (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · rw [← (F'.turn k x).inner_map_map (h x), ofPiece_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  · have h3 := (isParallelSymbol_iff.1 hP.adjoint).turn x.2 (F'.gradient (F'.ofPiece k φ) x)
    refine ((F.turn k x).inner_map_map (f x) _).symm.trans (congrArg _ (h3.trans
      (congrArg (symbolMap γ') ?_)))
    rw [F'.gradient_ofPiece hφ hc, ofPiece_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The part of order zero of the system for the product with the function `χ`. -/
private def cutTerm (F' : MetricBundle T W) (γ : Fin n → W →L[ℝ] V) (χ : T.piece k → ℝ)
    (x : T.piece k) : W →L[ℝ] V :=
  ∑ i, γ i ∘L (frameDeriv (T.gaugeFrame k) i χ x • ContinuousLinearMap.id ℝ W +
    χ x • F'.piecePotential k i x)

private theorem exists_jet_smul_of_tsupport_subset (hP : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hw : F'.IsWeakSolution γ f h)
    (hf : ∀ K : Set M, IsCompact K → MemLp f 2 (T.volume.restrict K))
    (hh : ∀ K : Set M, IsCompact K → MemLp h 2 (T.volume.restrict K))
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) (hk : tsupport θ ⊆ T.source k) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] fun x => θ x • f x := by
  have he := T.isLocalFrameOn_gaugeFrame k
  have := T.sigmaCompactSpace_piece k
  have := isLocallyFiniteMeasure_frameVolume he
  set γ' : Fin n → W →L[ℝ] V := fun i => -ContinuousLinearMap.adjoint (γ i)
  set η : T.piece k → ℝ := fun x => θ x
  have hη : ContMDiff I 𝓘(ℝ) ∞ η := hθ.comp contMDiff_subtype_val
  have hηc : HasCompactSupport η := HasCompactSupport.intro
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by rw [Subtype.range_coe]; exact hk))
    fun x hx => image_eq_zero_of_notMem_tsupport (f := θ) hx
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_testCutoff (T.gaugeFrame k) hηc.isCompact
  set C := cutTerm F' γ' χ
  have he' := contMDiff_totalSpace_of_isLocalFrameOn he
  have hC : Continuous C := continuous_finsetSum _ fun i _ => continuous_const.clm_comp
    (((contMDiff_frameDeriv (he' i) hχ).continuous.smul continuous_const).add
      (hχ.continuous.smul (F'.contMDiff_piecePotential k i).continuous))
  have hCc : HasCompactSupport C := HasCompactSupport.intro hχc fun x hx => by
    simp [C, cutTerm, image_eq_zero_of_notMem_tsupport hx,
      frameDeriv_eq_zero_of_notMem_tsupport _ _ hx]
  have hf' := fun (K : Set (T.piece k)) hK => F.memLp_read_restrict k hf (K := K) hK
  have hh' := fun (K : Set (T.piece k)) hK => F'.memLp_read_restrict k hh (K := K) hK
  have h1 : MemLp (fun x : T.piece k => χ x • F.read k f x) 2 (frameVolume (T.gaugeFrame k)) :=
    memLp_smul hχ.continuous hχc ENNReal.ofNat_ne_top hf'
  have h2 : MemLp (fun x : T.piece k => χ x • F'.read k h x) 2 (frameVolume (T.gaugeFrame k)) :=
    memLp_smul hχ.continuous hχc ENNReal.ofNat_ne_top hh'
  have h3 : MemLp (fun x : T.piece k => ContinuousLinearMap.adjoint (C x) (F.read k f x)) 2
      (frameVolume (T.gaugeFrame k)) :=
    memLp_field ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hC)
      (hCc.comp_left (map_zero _)) ENNReal.ofNat_ne_top hf'
  have h4 (φ : T.piece k → W) (hφ : ContMDiff I 𝓘(ℝ, W) ∞ φ) (hφc : HasCompactSupport φ) :
      ∫ x : T.piece k, ⟪χ x • F.read k f x, ∑ i, γ' i (frameDeriv (T.gaugeFrame k) i φ x)⟫
        ∂frameVolume (T.gaugeFrame k) = ∫ x : T.piece k, ⟪χ x • F'.read k h x -
          ContinuousLinearMap.adjoint (C x) (F.read k f x), φ x⟫ ∂frameVolume (T.gaugeFrame k) := by
    have h5 := integral_piece_read hP hw (hχ.smul hφ) (hχc.smul_right (f' := φ))
    have h6 : MemLp φ 2 (frameVolume (T.gaugeFrame k)) :=
      hφ.continuous.memLp_of_hasCompactSupport hφc
    have h7 : MemLp (fun x => ∑ i, γ' i (frameDeriv (T.gaugeFrame k) i φ x)) 2
        (frameVolume (T.gaugeFrame k)) :=
      memLp_finsetSum _ fun i _ => (γ' i).comp_memLp'
        ((contMDiff_frameDeriv (he' i) hφ).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.intro hφc fun x hx => frameDeriv_eq_zero_of_notMem_tsupport _ i hx))
    simp only [inner_sub_left]
    rw [integral_sub (integrable_inner_of_memLp h2 h6) (integrable_inner_of_memLp h3 h6),
      eq_sub_iff_add_eq, ← integral_add (integrable_inner_of_memLp h1 h7)
        (integrable_inner_of_memLp h3 h6)]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h5.symm.trans
      (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · have h8 : symbolMap γ' (F'.pieceGradient k x (χ x • φ x,
          fun i => frameDeriv (T.gaugeFrame k) i (fun y => χ y • φ y) x)) =
          χ x • ∑ i, γ' i (frameDeriv (T.gaugeFrame k) i φ x) + C x (φ x) := by
        simp only [C, cutTerm, symbolMap_apply, pieceGradient_apply, Finset.smul_sum, sum_apply,
          frameDeriv_fun_smul _ _ (hχ.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← map_smul (γ' i), add_assoc, map_add]
        rfl
      refine Eq.trans ?_ (congrArg (inner ℝ (F.read k f x)) h8.symm)
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_left]
    · exact (real_inner_smul_right _ _ _).trans (real_inner_smul_left _ _ _).symm
  obtain ⟨K, g, hK, hηK, hg, hgw, hg0⟩ := exists_isWeakFrameDeriv_smul he hγ.adjoint h1 (h2.sub h3)
    h4 hη hηc
  have h5 (x : T.piece k) : η x • χ x • F.read k f x = η x • F.read k f x := by
    by_cases hx : x ∈ tsupport η
    · rw [(hχ1 x hx).1, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  obtain ⟨J, hJ, -⟩ := F.exists_jet_ofPiece hK
    (memLp_smul hη.continuous hηc ENNReal.ofNat_ne_top hf') hg
    (fun i => (hgw i).congr (ae_of_all _ h5) (ae_eq_refl _))
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx (hηK h), zero_smul]) hg0
  refine ⟨J, hJ.trans (EventuallyEq.of_eq ?_)⟩
  exact (congrArg (F.ofPiece k) (funext fun x => (map_smul (F.turn k x) (θ x) (f x)).symm)).trans
    (F.ofPiece_read (f := fun x => θ x • f x) fun x hx => hk (by_contra fun h =>
      hx (by simp [image_eq_zero_of_notMem_tsupport h])))

/-- **Weak solutions of systems of Dirac type are of class `L²_1`** on compact sets. -/
theorem IsWeakSolution.exists_jet_smul (hw : F'.IsWeakSolution γ f h) (hP : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hf : ∀ K : Set M, IsCompact K → MemLp f 2 (T.volume.restrict K))
    (hh : ∀ K : Set M, IsCompact K → MemLp h 2 (T.volume.restrict K))
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] fun x => θ x • f x := by
  obtain ⟨s, χ, hχ, hχc, hχk, hs⟩ := T.exists_sum_eq hθ hc
  choose J hJ using fun k =>
    exists_jet_smul_of_tsupport_subset hP hγ hw hf hh (hχ k) (hχc k) (hχk k)
  refine ⟨∑ k ∈ s, J k, ?_⟩
  have h1 : ∀ t : Finset T.Index, F.jetValue (∑ k ∈ t, J k) =ᵐ[T.volume]
      fun x => (∑ k ∈ t, χ k x) • f x := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, map_zero, zero_smul]
      exact Lp.coeFn_zero V 2 T.volume
    | cons k t hk ih =>
      simp only [Finset.sum_cons, map_add]
      filter_upwards [Lp.coeFn_add (F.jetValue (J k)) (F.jetValue (∑ k ∈ t, J k)), hJ k, ih]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, add_smul]
  exact (h1 s).trans (EventuallyEq.of_eq (funext fun x => by rw [hs]))

end MetricBundle

end FurtherProofs.InstantonKnot

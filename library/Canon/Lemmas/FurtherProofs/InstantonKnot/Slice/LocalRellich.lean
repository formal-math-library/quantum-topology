/-
Compactness of bounded sequences of sections of local class `L²_1`.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.BoundedJet

/-!
# Compactness on the compact sets of a manifold

A sequence of sections which is bounded on every compact set in square mean together with the
covariant derivatives has a subsequence that converges in square mean on every compact set and
almost everywhere.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.exists_jet_smul`: cut-offs of sections of
  local class `L²_1` are of class `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_subseq_convergesLocally`: the compactness.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : ℕ → M → V} {g : ℕ → M → PiLp 2 fun _ : Fin n => V}

/-- Limits of smooth sections with compact support are of class `L²_1`. -/
theorem exists_jet_of_convergesInMean {w : ℕ → M → V} (hw : ∀ k, F.IsSmooth (w k))
    (hc : ∀ k, HasCompactSupport (w k)) {f : M → V} {a : M → PiLp 2 fun _ : Fin n => V}
    (h1 : ConvergesInMean 2 T.volume w f)
    (h2 : ConvergesInMean 2 T.volume (fun k => F.gradient (w k)) a) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] f ∧ F.jetGradient J =ᵐ[T.volume] a := by
  choose J hJ using fun k => (hw k).exists_isJet (hc k)
  have hlim : Tendsto (fun k => (J k).1) atTop
      (𝓝 (WithLp.toLp 2 (h1.2.1.toLp f, h2.2.1.toLp a) : JetSpace T V)) := by
    refine tendsto_jetSpace ?_ ?_
    · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h1.2.2.congr fun k => eLpNorm_congr_ae ?_)
      exact ((hJ k).fst_ae_eq.sub h1.2.1.coeFn_toLp).symm
    · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h2.2.2.congr fun k => eLpNorm_congr_ae ?_)
      exact ((hJ k).snd_ae_eq.sub h2.2.1.coeFn_toLp).symm
  exact ⟨⟨_, (F.compactJets.isClosed_topologicalClosure).mem_of_tendsto hlim
    (Eventually.of_forall fun k => (J k).2)⟩, h1.2.1.coeFn_toLp, h2.2.1.coeFn_toLp⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem tensorDeriv_eq_zero {θ : M → ℝ} {x : M} (hx : x ∉ tsupport θ) (v : V) :
    T.tensorDeriv V θ x v = 0 := by
  ext i : 1
  rw [T.tensorDeriv_apply, frameDeriv_eq_zero_of_notMem_tsupport _ i hx, zero_smul]
  rfl

/-- **Cut-offs** are of class `L²_1`. -/
theorem IsLocalJet.exists_jet_smul {f : M → V} {a : M → PiLp 2 fun _ : Fin n => V}
    (h : F.IsLocalJet f a) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθc : HasCompactSupport θ) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] (fun x => θ x • f x) ∧
      F.jetGradient J =ᵐ[T.volume] fun x => θ x • a x + T.tensorDeriv V θ x (f x) := by
  obtain ⟨w, hw, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := convergesLocally_smul hw h1 h2 hθ
  have hK := hθc.isCompact
  have h0 : ∀ x ∉ tsupport θ, θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  refine exists_jet_of_convergesInMean (fun k => (hw k).smul hθ) (fun k => hθc.smul_right)
    (.of_restrict hK.measurableSet (h3 _ hK) (fun k x hx => by rw [h0 x hx, zero_smul])
      fun x hx => by rw [h0 x hx, zero_smul])
    (.of_restrict hK.measurableSet (convergesInMean_piLp fun i => ?_)
      (fun k x hx => gradient_eq_zero_of_notMem_tsupport fun h => hx ?_)
      fun x hx => by rw [h0 x hx, tensorDeriv_eq_zero hx, zero_smul, add_zero])
  · exact (h4 i _ hK).congr (fun _ => ae_eq_refl _) (ae_of_all _ fun x => by
      simp only [PiLp.add_apply, PiLp.smul_apply, T.tensorDeriv_apply, add_comm])
  · exact closure_mono (Function.support_smul_subset_left θ (w k)) h

variable (h : ∀ k, F.IsLocalJet (u k) (g k)) (hb : ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0, ∀ k,
  eLpNorm (u k) 2 (T.volume.restrict K) ≤ C ∧ eLpNorm (g k) 2 (T.volume.restrict K) ≤ C)
include h hb

/-- The cut-offs of a sequence of sections are bounded in `L²_1`. -/
private theorem exists_bounded_jets {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) : ∃ (J : ℕ → F.jets) (R : ℝ), (∀ k, ‖J k‖ ≤ R) ∧
      ∀ k, F.jetValue (J k) =ᵐ[T.volume] fun x => χ x • u k x := by
  choose J hJ hJ' using fun k => (h k).exists_jet_smul hχ hχc
  obtain ⟨C, hC⟩ := hb _ hχc.isCompact
  set L := tsupport χ
  have hL : MeasurableSet L := (isClosed_tsupport χ).measurableSet
  have h1 : ∀ k, MemLp (L.indicator (u k)) 2 T.volume := fun k =>
    (memLp_indicator_iff_restrict hL).2 ((h k).memLp hχc.isCompact)
  have h2 : ∀ k, MemLp (L.indicator (g k)) 2 T.volume := fun k =>
    (memLp_indicator_iff_restrict hL).2 ((h k).memLp_deriv hχc.isCompact)
  have hbc := isBoundedCutoff_of_hasCompactSupport T hχ hχc
  set P : ℕ → JetSpace T V := fun k => WithLp.toLp 2 ((h1 k).toLp _, (h2 k).toLp _)
  have hP : ∀ k, ‖P k‖ ≤ C + C := fun k => by
    have h3 : ‖(P k).fst‖ ≤ C := by
      refine (Lp.norm_toLp _ (h1 k)).trans_le (ENNReal.toReal_le_coe_of_le_coe ?_)
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hL]
      exact (hC k).1
    have h4 : ‖(P k).snd‖ ≤ C := by
      refine (Lp.norm_toLp _ (h2 k)).trans_le (ENNReal.toReal_le_coe_of_le_coe ?_)
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hL]
      exact (hC k).2
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (P k).fst, norm_nonneg (P k).snd, C.coe_nonneg]
  have hJP : ∀ k, (J k).1 = smulJet V hbc (P k) := fun k => by
    refine jetSpace_ext ?_ ?_
    · filter_upwards [hJ k, coeFn_smulJet_fst hbc (P k), (h1 k).coeFn_toLp] with x h3 h4 h5
      refine h3.trans (Eq.trans ?_ h4.symm)
      refine Eq.trans ?_ (congrArg (χ x • ·) h5.symm)
      by_cases hx : x ∈ L
      · rw [indicator_of_mem hx]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
    · filter_upwards [hJ' k, coeFn_smulJet_snd hbc (P k), (h1 k).coeFn_toLp, (h2 k).coeFn_toLp]
        with x h3 h4 h5 h6
      refine h3.trans (Eq.trans ?_ h4.symm)
      refine Eq.trans ?_ (congrArg₂ (fun a b => χ x • a + T.tensorDeriv V χ x b) h6.symm h5.symm)
      by_cases hx : x ∈ L
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul, tensorDeriv_eq_zero hx,
          tensorDeriv_eq_zero hx]
  refine ⟨J, ‖smulJet V hbc‖ * (C + C), fun k => ?_, hJ⟩
  refine (congrArg norm (hJP k)).trans_le (((smulJet V hbc).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hP k) (norm_nonneg _)))

variable [SigmaCompactSpace M]

/-- A subsequence which converges after cutting off by one function. -/
private theorem exists_subseq_cut {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hθc : HasCompactSupport θ) :
    ∃ (φ : ℕ → ℕ) (G : M → V), StrictMono φ ∧ MemLp G 2 T.volume ∧
      Tendsto (fun k => eLpNorm ((fun x => θ x • u (φ k) x) - G) 2 T.volume) atTop (𝓝 0) ∧
      ∀ᵐ x ∂T.volume, Tendsto (fun k => θ x • u (φ k) x) atTop (𝓝 (G x)) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hθL⟩ := exists_compact_superset hθc.isCompact
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (isClosed_tsupport θ) hθL
  obtain ⟨J, R, hR, hJ⟩ := exists_bounded_jets h hb χ.contMDiff (HasCompactSupport.intro hL hχ0)
  have hbc := isBoundedCutoff_of_hasCompactSupport T hθ hθc
  obtain ⟨G, -, φ, hφ, hG⟩ := ((F.isCompactOperator_jetValue_jetSmul hbc
    hθc).isCompact_closure_image_closedBall R).tendsto_subseq
      fun k => subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hR k)))
  have hval : ∀ k, (F.jetValue (F.jetSmul hbc (J k)) : M → V) =ᵐ[T.volume] fun x => θ x • u k x :=
    fun k => by
      filter_upwards [coeFn_jetValue_jetSmul hbc (J k), hJ k] with x h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ tsupport θ
      · rw [(hχ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  have hlim : Tendsto (fun k => eLpNorm ((fun x => θ x • u (φ k) x) - (G : M → V)) 2 T.volume)
      atTop (𝓝 0) := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hG).congr fun k =>
    eLpNorm_congr_ae ((hval (φ k)).sub (ae_eq_refl _))
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun k => (Lp.aestronglyMeasurable _).congr (hval (φ k))) (Lp.aestronglyMeasurable G)
      hlim).exists_seq_tendsto_ae
  exact ⟨φ ∘ ψ, G, hφ.comp hψ, Lp.memLp G, hlim.comp hψ.tendsto_atTop, hae⟩

/-- **Compactness on compact sets.** -/
theorem exists_subseq_convergesLocally :
    ∃ (φ : ℕ → ℕ) (f : M → V), StrictMono φ ∧ ConvergesLocally 2 T.volume (fun k => u (φ k)) f ∧
      ∀ᵐ x ∂T.volume, Tendsto (fun k => u (φ k) x) atTop (𝓝 (f x)) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  let K : CompactExhaustion M := default
  have hθ : ∀ m, ∃ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ ∧ HasCompactSupport θ ∧ ∀ x ∈ K m, θ x = 1 :=
    fun m => by
      obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
        (n := (⊤ : ℕ∞)) (K.isCompact m).isClosed (K.subset_interior_succ m)
      exact ⟨θ, θ.contMDiff, HasCompactSupport.intro (K.isCompact (m + 1)) hθ0, fun x hx =>
        (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds⟩
  choose θ hθs hθc hθ1 using hθ
  obtain ⟨φ, hφ, hall⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => ∃ G : M → V, MemLp G 2 T.volume ∧
      Tendsto (fun k => eLpNorm ((fun x => θ m x • u (φ k) x) - G) 2 T.volume) atTop (𝓝 0) ∧
      ∀ᵐ x ∂T.volume, Tendsto (fun k => θ m x • u (φ k) x) atTop (𝓝 (G x)))
    (fun m φ _ => by
      obtain ⟨ψ, G, hψ, h1⟩ := exists_subseq_cut (fun k => h (φ k))
        (fun K hK => (hb K hK).imp fun C hC k => hC (φ k)) (hθs m) (hθc m)
      exact ⟨ψ, hψ, G, h1⟩)
    (fun m φ φ' σ ⟨G, h1, h2, h3⟩ hσ heq => by
      refine ⟨G, h1, (h2.comp hσ).congr' ?_, h3.mono fun x hx => (hx.comp hσ).congr' ?_⟩
      · filter_upwards [heq] with k hk
        simp only [Function.comp_apply, hk]
      · filter_upwards [heq] with k hk
        simp only [Function.comp_apply, hk])
  choose G hG hlim hae using hall
  set f : M → V := fun x =>
    if h : ∃ y, Tendsto (fun k => u (φ k) x) atTop (𝓝 y) then h.choose else 0 with hf
  have hfx : ∀ {x y}, Tendsto (fun k => u (φ k) x) atTop (𝓝 y) → f x = y := fun {x y} hy => by
    have hex : ∃ y, Tendsto (fun k => u (φ k) x) atTop (𝓝 y) := ⟨y, hy⟩
    rw [hf]
    simp only [dif_pos hex]
    exact tendsto_nhds_unique hex.choose_spec hy
  have hKf : ∀ᵐ x ∂T.volume, ∀ m, x ∈ K m → f x = G m x ∧
      Tendsto (fun k => u (φ k) x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_all_iff.2 hae] with x hx m hxm
    have h1 := hx m
    simp only [hθ1 m x hxm, one_smul] at h1
    exact ⟨hfx h1, by rwa [hfx h1]⟩
  refine ⟨φ, f, hφ, fun L hL => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hL
    have heq : ∀ᵐ x ∂T.volume.restrict L, f x = G m x := by
      filter_upwards [ae_restrict_mem hL.measurableSet, ae_restrict_of_ae hKf] with x hx hx'
      exact (hx' m (hm hx)).1
    refine ⟨fun k => (h (φ k)).memLp hL, ((hG m).restrict L).ae_eq (heq.mono fun _ => Eq.symm), ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim m)
      (fun _ => zero_le) fun k => le_trans (le_of_eq (eLpNorm_congr_ae ?_))
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hL.measurableSet, heq] with x hx hx'
    rw [Pi.sub_apply, Pi.sub_apply, hx', hθ1 m x (hm hx), one_smul]
  · filter_upwards [hKf] with x hx
    obtain ⟨m, hm⟩ := K.exists_mem x
    exact (hx m hm).2

end FurtherProofs.InstantonKnot.MetricBundle

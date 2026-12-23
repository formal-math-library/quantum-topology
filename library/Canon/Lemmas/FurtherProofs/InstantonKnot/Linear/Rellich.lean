/-
The compactness of Rellich for sections of metric bundles.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Rellich's theorem on compact sets

The product of a section of class `L²_1` with a function of compact support depends compactly on the
section, as a square integrable section.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isCompactOperator_jetValue_jetSmul`: the compactness
  of Rellich.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A bounded operator is compact if bounded sequences in a dense set have images with convergent
subsequences. -/
theorem isCompactOperator_of_dense {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X →L[ℝ] Y} {D : Set X} (hD : Dense D)
    (h : ∀ u : ℕ → X, (∀ m, u m ∈ D ∧ ‖u m‖ ≤ 1) →
      ∃ (φ : ℕ → ℕ) (y : Y), StrictMono φ ∧ Tendsto (fun m => A (u (φ m))) atTop (𝓝 y)) :
    IsCompactOperator A := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball A.toLinearMap
    (zero_lt_one (α := ℝ))).2 (isCompact_iff_isSeqCompact.2 fun y hy => ?_)
  have hnear (m : ℕ) : ∃ u ∈ D, ‖u‖ < 1 ∧ dist (y m) (A u) < 1 / (m + 1) := by
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := Metric.mem_closure_iff.1 (hy m) _ Nat.one_div_pos_of_nat
    obtain ⟨v, hv, hvD⟩ := hD.inter_open_nonempty
      (Metric.ball 0 1 ∩ {u | dist (y m) (A u) < 1 / (m + 1)})
      (Metric.isOpen_ball.inter (isOpen_lt (continuous_const.dist A.continuous) continuous_const))
      ⟨u, hu, hyu⟩
    exact ⟨v, hvD, mem_ball_zero_iff.1 hv.1, hv.2⟩
  choose u hu hu1 huy using hnear
  obtain ⟨φ, z, hφ, hz⟩ := h u fun m => ⟨hu m, (hu1 m).le⟩
  refine ⟨z, mem_closure_of_tendsto hz (Eventually.of_forall fun m =>
    mem_image_of_mem _ (mem_ball_zero_iff.2 (hu1 (φ m)))), φ, hφ, (tendsto_iff_of_dist ?_).2 hz⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => (huy (φ m)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {θ : M → ℝ}

/-- The smooth sections with compact support are dense. -/
theorem dense_isJet (F : MetricBundle T V) :
    Dense {J : F.jets | ∃ w, HasCompactSupport w ∧ F.IsJet J.1 w} := fun J =>
  jets_induction (P := fun J => J ∈ closure {J : F.jets | ∃ w, HasCompactSupport w ∧ F.IsJet J.1 w})
    (by simp) (fun _ w hw hJ => subset_closure ⟨w, hw, hJ⟩) J

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The derivatives of the readings of sections with support in a compact set. -/
theorem exists_eLpNorm_frameDeriv_read_le (F : MetricBundle T V) {K : Set M} (hK : IsCompact K)
    (hKk : K ⊆ T.source k) : ∃ A : ℝ≥0, ∀ (J : JetSpace T V) (w : M → V), F.IsJet J w →
      tsupport w ⊆ K → ∀ i, eLpNorm (frameDeriv (T.gaugeFrame k) i fun x => F.read k w x) 2
        (frameVolume (T.gaugeFrame k)) ≤ A * ‖J‖ₑ := by
  obtain ⟨C, hC0, hC⟩ := F.exists_norm_form_le hK hKk
  refine ⟨(n * (1 + C)).toNNReal, fun J w hJ hwK i => ?_⟩
  have hw := hJ.isSmooth
  have h1 (x : T.piece k) : ‖frameDeriv (T.gaugeFrame k) i (fun x => F.read k w x) x‖ ≤
      ‖(n : ℝ) * (‖F.gradient w x‖ + C * ‖w x‖)‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : (x : M) ∈ K
    · refine (norm_frameDeriv_read_le_add (hw.isDiffAt _) i).trans
        ((Finset.sum_le_card_nsmul _ _ (‖F.gradient w x‖ + C * ‖w x‖) fun j _ => ?_).trans_eq
          (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      refine add_le_add (PiLp.norm_apply_le (F.gradient w x) j) ((hC x hx j _).trans_eq ?_)
      rw [read, LinearIsometryEquiv.norm_map]
    · have h : tsupport (fun x : T.piece k => F.read k w x) ⊆ Subtype.val ⁻¹' tsupport w :=
        closure_minimal (fun y hy => subset_tsupport w (mem_support.2 fun h0 => mem_support.1 hy
          ((congrArg (F.turn k y) h0).trans (map_zero _))))
          ((isClosed_tsupport w).preimage continuous_subtype_val)
      rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ fun h' => hx (hwK (h h')), norm_zero]
      positivity
  have h2 : eLpNorm w 2 T.volume ≤ ‖J‖ₑ := by
    rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ← Lp.enorm_def]
    exact WithLp.enorm_fst_le _ J
  have h3 : eLpNorm (F.gradient w) 2 T.volume ≤ ‖J‖ₑ := by
    rw [← eLpNorm_congr_ae hJ.snd_ae_eq, ← Lp.enorm_def]
    exact WithLp.enorm_snd_le _ J
  have h4 : support (fun x => (n : ℝ) * (‖F.gradient w x‖ + C * ‖w x‖)) ⊆ T.source k :=
    fun x hx => by_contra fun h => hx (by
      have h0 : x ∉ tsupport w := fun h' => h (hKk (hwK h'))
      simp [gradient_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport h0])
  refine (eLpNorm_mono h1).trans ((T.eLpNorm_comp_val h4 2).trans_le ?_)
  have h5 := eLpNorm_add_le (p := 2) (μ := T.volume) (g := C • fun x => ‖w x‖)
    hw.stronglyMeasurable_gradient.norm.aestronglyMeasurable
    (hw.stronglyMeasurable.norm.aestronglyMeasurable.const_smul C) one_le_two
  rw [eLpNorm_norm, eLpNorm_const_smul, eLpNorm_norm] at h5
  refine (eLpNorm_const_smul (n : ℝ) ((fun x => ‖F.gradient w x‖) + C • fun x => ‖w x‖) 2
    T.volume).trans_le ?_
  refine (mul_le_mul_right (h5.trans (add_le_add h3 (mul_le_mul_right h2 _))) _).trans_eq ?_
  rw [← one_add_mul, ← mul_assoc]
  rw [Real.enorm_eq_ofReal n.cast_nonneg, Real.enorm_eq_ofReal hC0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hC0, ← ENNReal.ofReal_mul n.cast_nonneg]
  rfl

variable [T2Space M]

/-- Rellich's theorem for functions with support in the domain of a gauge. -/
private theorem isCompactOperator_of_subset (hθ : IsBoundedCutoff T.frame θ)
    (hc : HasCompactSupport θ) (hk : tsupport θ ⊆ T.source k) :
    IsCompactOperator (F.jetValue ∘L F.jetSmul hθ) := by
  have := T.sigmaCompactSpace_piece k
  refine isCompactOperator_of_dense F.dense_isJet fun J hJ => ?_
  choose w hw hJw using fun m => (hJ m).1
  have hv (m : ℕ) : F.IsJet (F.jetSmul hθ (J m)).1 fun x => θ x • w m x := (hJw m).smulJet hθ
  have hvK (m : ℕ) : tsupport (fun x => θ x • w m x) ⊆ tsupport θ := tsupport_smul_subset_left θ _
  set f : ℕ → T.piece k → V := fun m x => F.read k (fun x => θ x • w m x) x
  obtain ⟨A, hA⟩ := F.exists_eLpNorm_frameDeriv_read_le hc hk
  have hf (m : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ (f m) := fun x =>
    contMDiffAt_subtype_iff.2 ((hv m).isSmooth.contMDiffAt x.2)
  have hK : IsCompact (Subtype.val ⁻¹' tsupport θ : Set (T.piece k)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (hk.trans_eq Subtype.range_val.symm)).2 hc
  have hf0 (m : ℕ) (x : T.piece k) (hx : x ∉ (Subtype.val ⁻¹' tsupport θ : Set (T.piece k))) :
      f m x = 0 := by
    show F.turn k x (θ x • w m x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, map_zero]
  have hfc (m : ℕ) : HasCompactSupport (f m) := HasCompactSupport.intro hK (hf0 m)
  have := isLocallyFiniteMeasure_frameVolume (T.isLocalFrameOn_gaugeFrame k)
  have hfm (m : ℕ) : MemLp (f m) 2 (frameVolume (T.gaugeFrame k)) :=
    (hf m).continuous.memLp_of_hasCompactSupport (hfc m)
  have hgm (m : ℕ) (i : Fin n) :
      MemLp (frameDeriv (T.gaugeFrame k) i (f m)) 2 (frameVolume (T.gaugeFrame k)) :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (T.isLocalFrameOn_gaugeFrame k) i).continuous (hf m) (by simp)).memLp_of_hasCompactSupport
        (hasCompactSupport_frameDeriv _ i (hfc m))
  have hS (m : ℕ) : ‖(F.jetSmul hθ (J m)).1‖ₑ ≤ ‖F.jetSmul hθ‖₊ :=
    enorm_le_coe.2 (((F.jetSmul hθ).le_opNNNorm (J m)).trans (mul_le_of_le_one_right' (hJ m).2))
  have hof (m : ℕ) : F.ofPiece k (f m) = fun x => θ x • w m x :=
    F.ofPiece_read ((support_smul_subset_left θ (w m)).trans ((subset_tsupport θ).trans hk))
  obtain ⟨φ, G, hφ, hG, hlim⟩ := SobolevEmbedding.exists_subseq_tendsto_eLpNorm_of_compact
    (T.isLocalFrameOn_gaugeFrame k) hK (f := f)
    (g := fun m i => frameDeriv (T.gaugeFrame k) i (f m)) hfm hgm (fun m i =>
      isWeakFrameDeriv_frameDeriv _ i ((hf m).of_le (by simp))) hf0
    (A := ‖F.jetSmul hθ‖₊ + n * (A * ‖F.jetSmul hθ‖₊)) fun m => by
      rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
      refine add_le_add ?_ ((Finset.sum_le_card_nsmul _ _ (A * ‖F.jetSmul hθ‖₊ : ℝ≥0∞)
        fun i _ => (hA _ _ (hv m) (hvK m) i).trans (mul_le_mul_right (hS m) _)).trans_eq (by simp))
      rw [← F.eLpNorm_ofPiece, hof, ← eLpNorm_congr_ae (hv m).fst_ae_eq, ← Lp.enorm_def]
      exact (WithLp.enorm_fst_le _ _).trans (hS m)
  refine ⟨φ, (F.memLp_ofPiece hG).toLp _, hφ, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun m => ?_
  rw [← F.eLpNorm_ofPiece]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hv (φ m)).fst_ae_eq, (F.memLp_ofPiece hG).coeFn_toLp] with x h1 h2
  rw [Pi.sub_apply, h2, F.ofPiece_sub, Pi.sub_apply, hof]
  exact congrArg (· - F.ofPiece k G x) h1.symm

/-- **The compactness of Rellich.** -/
theorem isCompactOperator_jetValue_jetSmul (F : MetricBundle T V) (hθ : IsBoundedCutoff T.frame θ)
    (hc : HasCompactSupport θ) : IsCompactOperator (F.jetValue ∘L F.jetSmul hθ) := by
  obtain ⟨s, χ, hχ, hχc, hχk, hsum⟩ := T.exists_sum_eq hθ.contMDiff hc
  have h (k : T.Index) := isBoundedCutoff_of_hasCompactSupport T (hχ k) (hχc k)
  have := T.countable_index
  have h1 : F.jetValue ∘L F.jetSmul hθ = ∑ k ∈ s, F.jetValue ∘L F.jetSmul (h k) := by
    refine ContinuousLinearMap.ext fun J => Lp.ext ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    filter_upwards [coeFn_jetValue_jetSmul hθ J, Lp.coeFn_finsetSum s fun k =>
      F.jetValue (F.jetSmul (h k) J), ae_all_iff.2 fun k => coeFn_jetValue_jetSmul (h k) J]
      with x h1 h2 h3
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [← hsum, Finset.sum_smul, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => (h3 k).symm
  rw [h1]
  exact Submodule.sum_mem (compactOperator (RingHom.id ℝ) _ _) fun k _ =>
    isCompactOperator_of_subset (h k) (hχc k) (hχk k)

end MetricBundle

end FurtherProofs.InstantonKnot

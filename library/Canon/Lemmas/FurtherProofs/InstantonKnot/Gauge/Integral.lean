/-
The divergence theorem for manifolds with frames that need not be continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Divergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist

/-!
# Integration by parts

The domain of a gauge is a manifold with a smooth frame, for which the divergence theorem is known.
A partition of unity carries it over to the whole manifold, and the Leibniz rule gives integration
by parts for the sections of a metric bundle.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.integral_piece`: integrals over the domain of a gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.integral_divergence_trivial`: the divergence theorem.
* `FurtherProofs.InstantonKnot.MetricBundle.integral_inner_divergence`: integration by parts.
-/

open Set Module MeasureTheory Manifold TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The divergence of a vector field on the domain of a gauge. -/
theorem MetricBundle.divergence_trivial_piece {T : MetricFrame I M n} {k : T.Index}
    {w : M → PiLp 2 fun _ : Fin n => ℝ} {x : T.piece k} (hw : (trivial T ℝ).forms.IsDiffAt w x) :
    (trivial T ℝ).divergence w x =
      ∑ i, (frameDeriv (T.gaugeFrame k) i (fun y => (trivial T ℝ).forms.read k w y i) x +
        frameDivergence (T.isLocalFrameOn_gaugeFrame k) i x •
          (trivial T ℝ).forms.read k w x i) := by
  have h := turn_divergence x.2 hw
  simp only [trivial_form, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, add_zero] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) ?_ ?_)
  · have hd : MDifferentiableAt I 𝓘(ℝ) (fun y => (trivial T ℝ).forms.read k w y i) (x : M) :=
      (PiLp.proj 2 (fun _ : Fin n => ℝ) i).mdifferentiableAt.comp _ ((isDiffAt_iff x.2).1 hw)
    rw [T.frameDeriv_gaugeFrame k hd]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
  · simp only [frameDivergence, T.structureFunction_gaugeFrame]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M]

namespace MetricFrame

variable (T : MetricFrame I M n) (k : T.Index)

/-- **Integrals over the domain of a gauge.** -/
theorem integral_piece {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    (hk : ∀ x ∉ T.source k, f x = 0) :
    ∫ x : T.piece k, f x ∂frameVolume (T.gaugeFrame k) = ∫ x, f x ∂T.volume := by
  have h : MeasurableEmbedding (Subtype.val : T.piece k → M) :=
    .subtype_coe (T.isOpen_source k).measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hk, ← T.map_frameVolume_gaugeFrame k,
    h.integral_map]

/-- Integrability over the domain of a gauge. -/
theorem integrable_piece_iff {W : Type*} [NormedAddCommGroup W] {f : M → W}
    (hk : ∀ x ∉ T.source k, f x = 0) :
    Integrable (fun x : T.piece k => f x) (frameVolume (T.gaugeFrame k)) ↔
      Integrable f T.volume := by
  have h : MeasurableEmbedding (Subtype.val : T.piece k → M) :=
    .subtype_coe (T.isOpen_source k).measurableSet
  have h1 := h.integrable_map_iff (μ := frameVolume (T.gaugeFrame k)) (g := f)
  rw [T.map_frameVolume_gaugeFrame k] at h1
  exact h1.symm.trans (integrableOn_iff_integrable_of_support_subset fun x hx =>
    by_contra fun h => hx (hk x h))

variable [T2Space M]

/-- The divergence theorem on the domain of a gauge. -/
theorem integral_piece_divergence {h : Fin n → M → ℝ}
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ) 1 (h i) (T.source k)) (hc : ∀ i, HasCompactSupport (h i))
    (hs : ∀ i, tsupport (h i) ⊆ T.source k) {d : M → ℝ} (hd0 : ∀ x ∉ T.source k, d x = 0)
    (hd : ∀ x : T.piece k, d x = ∑ i, (frameDeriv (T.gaugeFrame k) i (fun y => h i y) x +
      frameDivergence (T.isLocalFrameOn_gaugeFrame k) i x • h i x)) :
    Integrable d T.volume ∧ ∫ x, d x ∂T.volume = 0 := by
  have := T.sigmaCompactSpace_piece k
  have he := T.isLocalFrameOn_gaugeFrame k
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun y : T.piece k => h i y := fun i y =>
    ((hh i).contMDiffAt ((T.isOpen_source k).mem_nhds y.2)).comp y
      (contMDiff_subtype_val (n := 1)).contMDiffAt
  have h2 : ∀ i, IsCompact (Subtype.val ⁻¹' tsupport (h i) : Set (T.piece k)) := fun i =>
    Topology.IsInducing.subtypeVal.isCompact_preimage' (hc i)
      (by rw [Subtype.range_coe]; exact hs i)
  have h3 : ∀ i, Integrable (fun x : T.piece k => frameDeriv (T.gaugeFrame k) i (fun y => h i y) x +
      frameDivergence he i x • h i x) (frameVolume (T.gaugeFrame k)) := fun i => by
    have := isLocallyFiniteMeasure_frameVolume he
    refine Continuous.integrable_of_hasCompactSupport
      ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (h1 i)
        le_rfl).add ((continuous_frameDivergence he i).smul (h1 i).continuous))
      (HasCompactSupport.intro (h2 i) fun x hx => ?_)
    have h0 : frameDeriv (T.gaugeFrame k) i (fun y => h i y) x = 0 :=
      frameDeriv_eq_zero_of_notMem_tsupport _ i fun h' =>
        hx (tsupport_comp_subset_preimage (h i) continuous_subtype_val h')
    rw [h0, zero_add]
    exact smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)
  rw [← T.integrable_piece_iff k hd0, ← T.integral_piece k hd0]
  simp only [hd]
  exact ⟨integrable_finsetSum _ fun i _ => h3 i, by
    rw [integral_finsetSum _ fun i _ => h3 i]
    exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul he i (h1 i)
      (HasCompactSupport.intro (h2 i) fun x hx => image_eq_zero_of_notMem_tsupport hx)⟩

end MetricFrame

namespace MetricBundle

variable [T2Space M] {T : MetricFrame I M n}

/-- **The divergence theorem.** -/
theorem integral_divergence_trivial {w : M → PiLp 2 fun _ : Fin n => ℝ}
    (hw : (trivial T ℝ).forms.IsSmooth w) (hc : HasCompactSupport w) :
    Integrable ((trivial T ℝ).divergence w) T.volume ∧
      ∫ x, (trivial T ℝ).divergence w x ∂T.volume = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun k => T.source k) T.isOpen_source fun x _ => mem_iUnion.2 (T.exists_mem_source x)
  have hfin : {k | (Function.support (ρ k) ∩ tsupport w).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hc
  set F := hfin.toFinset
  have hsum : ∀ x, (∑ k ∈ F, ρ k x) • w x = w x := fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [← finsum_eq_sum_of_support_subset (fun k => ρ k x) fun k hk => by
        simp only [F, Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨x, hk, hx⟩, ρ.sum_eq_one (mem_univ x), one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have hD : ∀ k, Integrable ((trivial T ℝ).divergence fun x => ρ k x • w x) T.volume ∧
      ∫ x, (trivial T ℝ).divergence (fun x => ρ k x • w x) x ∂T.volume = 0 := fun k => by
    have h0 : (trivial T ℝ).forms.IsSmooth fun x => ρ k x • w x := hw.smul (ρ k).contMDiff
    have h1 : ∀ i, Function.support
        (fun x => (trivial T ℝ).forms.read k (fun x => ρ k x • w x) x i) ⊆
          Function.support fun x => ρ k x • w x := fun i x hx h => hx <| by
      have h : ρ k x • w x = 0 := h
      simp [MetricBundle.read, h]
    have hs : tsupport (fun x => ρ k x • w x) ⊆ T.source k :=
      (tsupport_smul_subset_left (ρ k) w).trans (hρ k)
    exact T.integral_piece_divergence k
      (fun i => ((PiLp.proj 2 (fun _ : Fin n => ℝ) i).contMDiff.comp_contMDiffOn (h0 k)).of_le
        (by simp)) (fun i => (hc.smul_left (f := ρ k)).mono (h1 i))
      (fun i => (closure_mono (h1 i)).trans hs) (fun x hx => Finset.sum_eq_zero fun i _ => by
        rw [deriv_eq_zero_of_notMem_tsupport _ fun h => hx (hs h)]; rfl)
      fun x => divergence_trivial_piece (h0.isDiffAt _)
  have hdsum : ∀ x, (trivial T ℝ).divergence w x =
      ∑ k ∈ F, (trivial T ℝ).divergence (fun x => ρ k x • w x) x := fun x => by
    have h1 : ∀ k, MDifferentiableAt I 𝓘(ℝ) (ρ k) x := fun k =>
      (ρ k).contMDiff.mdifferentiable (by simp) x
    have h2 := (trivial T ℝ).divergence_smul (φ := fun x => ∑ k ∈ F, ρ k x)
      (ContMDiff.mdifferentiableAt (n := 1) (ContMDiff.sum fun k _ =>
        (ρ k).contMDiff.of_le (by simp)) one_ne_zero) (hw.isDiffAt x)
    simp only [hsum] at h2
    rw [h2]
    simp only [(trivial T ℝ).divergence_smul (h1 _) (hw.isDiffAt x),
      frameDeriv_finsetSum _ _ F fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_smul]
    rw [Finset.sum_comm (s := F)]
  refine ⟨(funext hdsum : (trivial T ℝ).divergence w = _) ▸
    integrable_finsetSum _ fun k _ => (hD k).1, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hdsum),
    integral_finsetSum _ fun k _ => (hD k).1]
  exact Finset.sum_eq_zero fun k _ => (hD k).2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Integration by parts.** -/
theorem integral_inner_divergence (F : MetricBundle T V) {f : M → V}
    {a : M → PiLp 2 fun _ : Fin n => V} (hf : F.IsSmooth f) (ha : F.forms.IsSmooth a)
    (hc : HasCompactSupport f ∨ HasCompactSupport a) :
    ∫ x, ⟪f x, F.divergence a x⟫ ∂T.volume = -∫ x, ⟪F.gradient f x, a x⟫ ∂T.volume := by
  obtain ⟨K, hK, h0⟩ : ∃ K, IsCompact K ∧ ∀ x ∉ K, F.gradient f x = 0 ∧ f x = 0 ∨ a x = 0 :=
    hc.elim (fun h => ⟨_, h, fun x hx => .inl ⟨gradient_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport hx⟩⟩)
      fun h => ⟨_, h, fun x hx => .inr (image_eq_zero_of_notMem_tsupport hx)⟩
  have h := integral_divergence_trivial (F.isParallelPairing_innerForm.isSmooth hf ha)
    (HasCompactSupport.intro hK fun x hx => (h0 x hx).elim
      (fun h => by rw [h.2, map_zero, LinearMap.zero_apply]) fun h => by rw [h, map_zero])
  have hi : Integrable (fun x => ⟪F.gradient f x, a x⟫) T.volume :=
    Continuous.integrable_of_hasCompactSupport
      ((isSmooth_gradient hf).contMDiff_inner ha).continuous
      (HasCompactSupport.intro hK fun x hx => (h0 x hx).elim
        (fun h => by rw [h.1, inner_zero_left]) fun h => by rw [h, inner_zero_right])
  have e : ∀ x, ⟪f x, F.divergence a x⟫ =
      (trivial T ℝ).divergence (fun y => innerForm n V (f y) (a y)) x -
        ⟪F.gradient f x, a x⟫ := fun x => by
    rw [F.divergence_innerForm (hf.isDiffAt x) (ha.isDiffAt x)]
    exact (add_sub_cancel_left _ _).symm
  simp only [e]
  rw [integral_sub h.1 hi, h.2, zero_sub]

end MetricBundle

end FurtherProofs.InstantonKnot

end

/-
The inequality of Sobolev on compact sets of Riemannian manifolds of dimension four.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Compact

/-!
# The inequality of Sobolev on compact sets

In the domain of a gauge the inequality of Sobolev of dimension four is that of framed manifolds,
since the squares of the derivatives along the frame and along that of the gauge have the same sum.
Cut-offs give it on compact sets.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isMeasurableFrame`: derivatives of smooth functions are
  measurable.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_isSobolevPiece_of_isCompact`: the inequality on
  compact sets.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.isSobolevPiece`: pieces are carried
  along identifications.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Rotations preserve the sum of the squares. -/
theorem sum_norm_sq_turn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : MetricFrame I M n) (k : T.Index) (x : M) (v : Fin n → V) :
    ∑ i, ‖∑ j, T.turn k x i j • v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have h (j : Fin n) : ‖v j‖ ^ 2 =
      ∑ i, ⟪∑ l, T.turn k x i l • v l, T.turn k x i j • v j⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [← T.sum_turn_smul_sum k x v j]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← inner_sum, real_inner_self_eq_norm_sq]

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]

/-- **Derivatives of smooth functions along the frame are measurable.** -/
theorem isMeasurableFrame (T : MetricFrame I M n) : IsMeasurableFrame I T.frame := fun i f hf => by
  have h : (MetricBundle.trivial T ℝ).deriv i f = frameDeriv T.frame i f :=
    funext (MetricBundle.deriv_trivial i f)
  rw [← h]
  exact ((MetricBundle.isSmooth_trivial.2 hf).stronglyMeasurable_deriv i).measurable

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The energy of a function with support in the domain of a gauge. -/
theorem frameEnergy_gaugeFrame (T : MetricFrame I M n) {k : T.Index} {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hk : tsupport w ⊆ T.source k) :
    frameEnergy (T.gaugeFrame k) (fun x => w x) = frameEnergy T.frame w := by
  have h0 : (T.source k).indicator (fun x => ‖w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv T.frame i w x‖ₑ ^ 2) =
      fun x => ‖w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv T.frame i w x‖ₑ ^ 2 :=
    indicator_eq_self.2 fun x hx => by_contra fun h => hx <| by
      have h1 : x ∉ tsupport w := fun h' => h (hk h')
      simp [image_eq_zero_of_notMem_tsupport h1, frameDeriv_eq_zero_of_notMem_tsupport _ _ h1]
  have h2 {m : ℕ} (a : Fin m → ℝ) : ∑ i, ‖a i‖ₑ ^ 2 = ENNReal.ofReal (∑ i, ‖a i‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  unfold frameEnergy
  rw [← h0, lintegral_indicator (T.isOpen_source k).measurableSet]
  refine Eq.trans ?_ (congrArg (fun μ => ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv T.frame i w x‖ₑ ^ 2)
    ∂μ) (T.map_frameVolume_gaugeFrame k))
  rw [(T.measurableEmbedding_val k).lintegral_map]
  refine lintegral_congr fun x => congrArg (‖w x‖ₑ ^ 2 + ·) ?_
  rw [h2, h2, ← T.sum_norm_sq_turn k x fun j => frameDeriv T.frame j w x]
  exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => by
    rw [T.frameDeriv_gaugeFrame k (hw.mdifferentiableAt (by simp))])

variable [T2Space M]

/-- Compact sets in the domain of a gauge are pieces. -/
private theorem exists_isSobolevPiece_of_subset_source (T : MetricFrame I M 4) {k : T.Index}
    {L : Set M} (hL : IsCompact L) (hk : L ⊆ T.source k) :
    ∃ C : ℝ≥0, IsSobolevPiece I T.frame L C := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, fun w _ _ hs => ?_⟩
    have h : w = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hs)
    simp [h]
  have hE : finrank ℝ E = 4 := by
    let b : Basis (Fin 4) ℝ E := (T.isLocalFrameOn k).toBasisAt (hk hx₀)
    simpa using finrank_eq_card_basis b
  have hK : IsCompact (Subtype.val ⁻¹' L : Set (T.piece k)) :=
    (T.isOpen_source k).isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
      (by simpa using hk) |>.2 hL
  obtain ⟨C, hC⟩ := PropertyP.exists_isSobolevPiece_of_isCompact hE
    (T.isLocalFrameOn_gaugeFrame k) hK
  refine ⟨C, fun w hw hc hs => ?_⟩
  have h1 : tsupport (fun x : T.piece k => w x) ⊆ Subtype.val ⁻¹' tsupport w :=
    tsupport_comp_subset_preimage w continuous_subtype_val
  have h2 := hC (fun x => w x) (hw.comp contMDiff_subtype_val)
    (hK.of_isClosed_subset (isClosed_tsupport _) (h1.trans (preimage_mono hs)))
    (h1.trans (preimage_mono hs))
  rw [T.frameEnergy_gaugeFrame hw (hs.trans hk)] at h2
  refine le_of_eq_of_le ?_ h2
  have h3 := T.eLpNorm_comp_val (k := k) (f := w) ((subset_tsupport w).trans (hs.trans hk)) 4
  exact (eLpNorm_pow_eq_lintegral w T.volume 4).symm.trans
    ((congrArg (· ^ 4) h3).symm.trans (eLpNorm_pow_eq_lintegral _ _ 4))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- **Finitely many pieces together.** -/
theorem exists_isSobolevPiece_of_cutoffs (T : MetricFrame I M n) {κ : Type*} [Finite κ]
    {χ : κ → M → ℝ} (hχ : ∀ k, IsBoundedCutoff T.frame (χ k)) {S : Set M}
    (h1 : ∀ x ∈ S, ∃ k, χ k x = 1)
    (h : ∀ k, ∃ C : ℝ≥0, IsSobolevPiece I T.frame (tsupport (χ k)) C) :
    ∃ C : ℝ≥0, IsSobolevPiece I T.frame S C := by
  have := Fintype.ofFinite κ
  choose C hC using h
  choose B hB using fun k => (hχ k).exists_bound
  have hle {a b : ℝ} (h : |a| ≤ b) : ‖a‖ₑ ^ 2 ≤ (b.toNNReal ^ 2 : ℝ≥0) := by
    rw [ENNReal.coe_pow]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨_, IsSobolevPiece.of_cutoffs T.isMeasurableFrame (C := ∑ k, C k)
    (K := ∑ k, ((B k).toNNReal ^ 2 + n * (B k).toNNReal ^ 2)) (fun k => (hχ k).contMDiff) h1
    (fun x => ?_) (fun k => inter_subset_right) fun k => (hC k).mono subset_rfl
      (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ k))⟩
  rw [tsum_fintype, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.coe_add]
  exact add_le_add (hle (hB k x).1) ((Finset.sum_le_sum fun i _ => hle ((hB k x).2 i)).trans
    (le_of_eq (by simp)))

/-- **The inequality of Sobolev on compact sets.** -/
theorem exists_isSobolevPiece_of_isCompact (T : MetricFrame I M 4) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, IsSobolevPiece I T.frame K C := by
  choose f _ hf using fun x => (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    ((T.isOpen_source (T.index x)).mem_nhds (T.mem_source_index x))
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {y | f x y = 1})
    fun x _ => (f x).eventuallyEq_one
  refine T.exists_isSobolevPiece_of_cutoffs (χ := fun x : t => f x)
    (fun x => MetricBundle.isBoundedCutoff_of_hasCompactSupport T (f x).contMDiff
      (f x).hasCompactSupport) (fun x hx => ?_)
    fun x => T.exists_isSobolevPiece_of_subset_source (f x).hasCompactSupport.isCompact (hf x)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨⟨y, hy⟩, hxy⟩

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- **Pieces are carried along identifications.** -/
theorem IsIdentification.isSobolevPiece {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
    [SigmaCompactSpace N] {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    {j : OpenPartialHomeomorph N M} (h : T'.IsIdentification T j) {S : Set M} {C : ℝ≥0}
    (hS : IsSobolevPiece I T.frame S C) :
    IsSobolevPiece I' T'.frame (j.source ∩ j ⁻¹' S) C :=
  hS.comp_of_lintegral T.isMeasurableFrame h.contMDiffOn_symm
    (fun i _ hx _ hf => h.frameDeriv_comp hx i (hf.mdifferentiableAt (by simp)))
    fun _ hf => h.lintegral_comp hf.aemeasurable

end FurtherProofs.InstantonKnot.MetricFrame

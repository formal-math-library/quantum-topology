/-
Operators of Dirac type gain one derivative.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.LocalEstimate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Symbol
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Operators of Dirac type gain one derivative

An operator `D u = ∑ i, γ i (∇ i u)` of Dirac type bounds the covariant derivatives of a smooth
section `u` up to the order `m + 1` on a compact set by those of `u` and of `D u` up to the order
`m` on a larger one.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_field_le`: derivatives of images
  under smooth fields of linear maps.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_eLpNorm_orderSize_succ_le`: the gain.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {K K' : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- Derivatives of images under a field of linear maps, in a gauge. -/
private theorem exists_orderSize_piece_le {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {k : T.Index} {L : Set (T.piece k)}
    (hL : IsCompact L) (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ L,
      F'.orderSize m (fun y => Y y (u y)) x ≤ C * F.orderSize m u x := by
  set Φ : T.piece k → V →L[ℝ] W := fun x =>
    (F'.turn k x).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y x ∘L
      (F.turn k x).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hΦ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Φ := fun x => contMDiffAt_clm_of_apply fun p =>
    contMDiffAt_subtype_iff.2 ((MetricBundle.contMDiffOn_turn_comp
      (Y := fun x => (Y x : V →ₗ[ℝ] W)) hY k p).contMDiffAt ((T.isOpen_source k).mem_nhds x.2))
  obtain ⟨C, hC⟩ := F.exists_enorm_foldr_read_le hL m
  obtain ⟨D, hD⟩ := exists_enorm_foldr_field_le (T.isLocalFrameOn_gaugeFrame k) hL m hΦ
  obtain ⟨P, hP⟩ := F'.exists_orderSize_le_of_read hL m
  refine ⟨P * (D * C), fun u hu x hx => ?_⟩
  have h1 := hD _ (fun y => contMDiffAt_subtype_iff.2 (hu.contMDiffAt y.2)) x hx _ (hC u hu x hx)
  have h2 (y : T.piece k) : Φ y (F.read k u y) = F'.read k (fun y => Y y (u y)) y := by
    simp [Φ, MetricBundle.read]
  simp only [h2] at h1
  rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  exact hP _ (hY u hu) x hx _ h1

/-- **Derivatives of images** under a smooth field of linear maps, on a compact set. -/
theorem MetricBundle.exists_orderSize_field_le {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F'.orderSize m (fun y => Y y (u y)) x ≤ C * F.orderSize m u x := by
  have h1 {C C' : ℝ≥0} (h : C ≤ C') {a b : ℝ≥0∞} (h' : a ≤ C * b) : a ≤ C' * b :=
    h'.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 h) _)
  refine hK.induction_on (p := fun K => ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F'.orderSize m (fun y => Y y (u y)) x ≤ C * F.orderSize m u x)
    ⟨0, fun _ _ _ hx => hx.elim⟩ (fun s t h ⟨C, hC⟩ => ⟨C, fun u hu x hx => hC u hu x (h hx)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun u hu x hx => hx.elim
      (fun h => h1 (le_max_left _ _) (hC u hu x h))
      fun h => h1 (le_max_right _ _) (hC' u hu x h)⟩) fun x _ => ?_
  have : LocallyCompactSpace (T.piece (T.index x)) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds (⟨x, T.mem_source_index x⟩ : T.piece (T.index x))
  obtain ⟨C, hC⟩ := exists_orderSize_piece_le hY hL m
  refine ⟨Subtype.val '' L, mem_nhdsWithin_of_mem_nhds
    ((T.isOpen_source _).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx), C, ?_⟩
  rintro u hu _ ⟨y, hy, rfl⟩
  exact hC u hu y hy

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] {γ : Fin n → V →L[ℝ] W}

namespace IsParallelSymbol

variable (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
include h hγ

/-- Sections with support in a compact set. -/
private theorem exists_eLpNorm_gradient_le_of_tsupport_subset (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ w,
    F.IsSmooth w → tsupport w ⊆ K → eLpNorm (F.gradient w) 2 T.volume ≤
      C * (eLpNorm (fun x => ∑ i, γ i (F.deriv i w x)) 2 T.volume + eLpNorm w 2 T.volume) := by
  obtain ⟨θ, hθ, hc, hθ1⟩ := T.exists_isBoundedCutoff hK
  obtain ⟨C, hC⟩ := h.exists_norm_jetSmul_le hγ hθ hc
  refine ⟨C.toNNReal, fun w hw hwK => ?_⟩
  obtain ⟨J, hJ⟩ := hw.exists_isJet (hK.of_isClosed_subset (isClosed_tsupport w) hwK)
  have h1 := hC J
  rw [MetricBundle.jetSmul_eq_self hθ hθ1 (hJ.mem_supportedJets hwK)] at h1
  have e1 : ‖F.jetValue J‖ₑ = eLpNorm w 2 T.volume :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae hJ.fst_ae_eq)
  have e2 : ‖F.jetGradient J‖ₑ = eLpNorm (F.gradient w) 2 T.volume :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae hJ.snd_ae_eq)
  have e3 : ‖F.diracOperator γ 0 J‖ₑ = eLpNorm (fun x => ∑ i, γ i (F.deriv i w x)) 2 T.volume :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (hJ.coeFn_diracOperator γ))
  rw [← e1, ← e2, ← e3, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add
    (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal, ← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((WithLp.norm_snd_le _ J.1).trans h1)

/-- The gain for the section itself. -/
private theorem exists_eLpNorm_gradient_le (hK : IsCompact K) (hK' : IsCompact K')
    (hKK : K ⊆ interior K') : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u →
      eLpNorm (F.gradient u) 2 (T.volume.restrict K) ≤
        C * (eLpNorm u 2 (T.volume.restrict K') +
          eLpNorm (fun x => ∑ i, γ i (F.deriv i u x)) 2 (T.volume.restrict K')) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_gradient_le_of_tsupport_subset hγ hK'
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKK
  obtain ⟨-, B, hB⟩ := MetricBundle.isBoundedCutoff_of_hasCompactSupport T θ.contMDiff
    (HasCompactSupport.intro hK' hθ0)
  have hD {v : M → V} (hv : F.IsSmooth v) : F'.IsSmooth fun x => ∑ i, γ i (F.deriv i v x) :=
    (congrArg F'.IsSmooth (funext fun x => symbolMap_apply _ _)).mp
      ((isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hv))
  refine ⟨C * (B.toNNReal * (n + 1)), fun u hu => ?_⟩
  set w : M → V := fun x => θ x • u x
  have hw : F.IsSmooth w := hu.smul θ.contMDiff
  have hwK : tsupport w ⊆ K' := closure_minimal (fun x hx => by
    by_contra h0
    exact hx (by simp [w, hθ0 x h0])) hK'.isClosed
  have h0 (x : M) : ‖θ x‖₊ ≤ B.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hB x).1.trans (le_max_left _ _)
  have h1 : eLpNorm (F.gradient u) 2 (T.volume.restrict K) ≤ eLpNorm (F.gradient w) 2 T.volume := by
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    refine (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx => PiLp.ext fun i =>
      MetricBundle.deriv_congr_of_eventuallyEq ?_ i)
    filter_upwards [hθ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [w, hy]
  have h2 : eLpNorm w 2 T.volume ≤ B.toNNReal * eLpNorm u 2 (T.volume.restrict K') := by
    rw [← eLpNorm_restrict_eq_of_support_subset ((subset_tsupport w).trans hwK)]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    exact (nnnorm_smul_le _ _).trans (mul_le_mul_left (h0 x) _)
  have h3 : eLpNorm (fun x => ∑ i, γ i (F.deriv i w x)) 2 T.volume ≤ B.toNNReal *
      (eLpNorm (fun x => ∑ i, γ i (F.deriv i u x)) 2 (T.volume.restrict K') +
        n * eLpNorm u 2 (T.volume.restrict K')) := by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := K') fun x hx => by
      by_contra h1
      exact hx (Finset.sum_eq_zero fun i _ => by
        rw [MetricBundle.deriv_eq_zero_of_notMem_tsupport i fun h2 => h1 (hwK h2), map_zero])]
    have h4 (x : M) : ‖∑ i, γ i (F.deriv i w x)‖₊ ≤
        B.toNNReal * ‖‖∑ i, γ i (F.deriv i u x)‖ + ‖(n : ℝ) • u x‖‖₊ := by
      have h5 : ∑ i, γ i (F.deriv i w x) =
          θ x • ∑ i, γ i (F.deriv i u x) + ∑ i, frameDeriv T.frame i θ x • γ i (u x) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MetricBundle.deriv_smul (θ.contMDiff.mdifferentiableAt (by simp)) (hu.isDiffAt x),
          map_add, map_smul, map_smul, add_comm]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, h5,
        Real.norm_of_nonneg (by positivity), mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg _)
      · refine (Finset.sum_le_card_nsmul _ _ (B.toNNReal * ‖u x‖) fun i _ => ?_).trans_eq ?_
        · rw [norm_smul, hγ.norm_map]
          exact mul_le_mul_of_nonneg_right (((hB x).2 i).trans (le_max_left _ _)) (norm_nonneg _)
        · simp [norm_smul]
          exact mul_left_comm _ _ _
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ h4) 2).trans ?_
    refine mul_le_mul_right ((eLpNorm_add_le (hD hu).stronglyMeasurable.norm.aestronglyMeasurable
      (hu.const_smul (n : ℝ)).stronglyMeasurable.norm.aestronglyMeasurable one_le_two).trans ?_) _
    rw [eLpNorm_norm, eLpNorm_norm]
    refine add_le_add le_rfl ((eLpNorm_const_smul (n : ℝ) u 2 _).trans_le ?_)
    simp
  refine h1.trans ((hC w hw hwK).trans ?_)
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((add_le_add h3 h2).trans ?_) _
  rw [← mul_add, add_assoc, ← add_one_mul, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  push_cast
  rw [mul_add, add_comm]
  exact add_le_add le_rfl (le_mul_of_one_le_left zero_le le_add_self)

/-- **An operator of Dirac type gains one derivative.** -/
theorem exists_eLpNorm_orderSize_succ_le (hK : IsCompact K) (hK' : IsCompact K')
    (hKK : K ⊆ interior K') (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u →
      eLpNorm (F.orderSize (m + 1) u) 2 (T.volume.restrict K) ≤
        C * (eLpNorm (F.orderSize m u) 2 (T.volume.restrict K') +
          eLpNorm (F'.orderSize m fun x => ∑ i, γ i (F.deriv i u x)) 2 (T.volume.restrict K')) := by
  have hle (μ : Measure M) : μ.restrict K ≤ μ.restrict K' :=
    Measure.restrict_mono (hKK.trans interior_subset) le_rfl
  have hs {X : Type _} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
      {G : MetricBundle T X} {f : M → X} (hf : G.IsSmooth f) (m : ℕ) :
      eLpNorm (G.orderSize (m + 1) f) 2 (T.volume.restrict K) ≤
        eLpNorm (G.orderSize m f) 2 (T.volume.restrict K') +
          eLpNorm (G.forms.orderSize m (G.gradient f)) 2 (T.volume.restrict K) := by
    refine (eLpNorm_add_le hf.stronglyMeasurable.enorm.aestronglyMeasurable
      (MetricBundle.measurable_orderSize m (MetricBundle.isSmooth_gradient hf)).aestronglyMeasurable
        one_le_two).trans (add_le_add ((eLpNorm_mono_measure _ (hle _)).trans ?_) le_rfl)
    exact eLpNorm_mono_enorm fun x => G.enorm_le_orderSize m f x
  induction m generalizing V W with
  | zero =>
    obtain ⟨C, hC⟩ := h.exists_eLpNorm_gradient_le hγ hK hK' hKK
    refine ⟨1 + C, fun u hu => (hs hu 0).trans ?_⟩
    have h1 := hC u hu
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine add_le_add le_self_add (le_trans (le_of_eq ?_) (h1.trans_eq ?_))
    · exact eLpNorm_enorm _
    · exact congrArg ((C : ℝ≥0∞) * ·)
        (congrArg₂ (· + ·) (eLpNorm_enorm _).symm (eLpNorm_enorm _).symm)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih h.forms (isDiracSymbol_formsSymbol hγ)
    have hγu (u : M → V) : (fun x => symbolMap γ (F.gradient u x)) =
        fun x => ∑ i, γ i (F.deriv i u x) := funext fun x => symbolMap_apply _ _
    have hD {u : M → V} (hu : F.IsSmooth u) : F'.IsSmooth fun x => symbolMap γ (F.gradient u x) :=
      (isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hu)
    have hY (u : M → V) (hu : F.IsSmooth u) :
        F'.forms.IsSmooth fun x => F.symbolCurvature γ x (u x) := by
      refine (congrArg F'.forms.IsSmooth (funext fun x => ?_)).mp
        (((isParallelSymbol_iff.1 h.forms).isSmooth (MetricBundle.isSmooth_gradient
          (MetricBundle.isSmooth_gradient hu))).sub (MetricBundle.isSmooth_gradient (hD hu)))
      exact sub_eq_of_eq_add' (h.symbolMap_gradient_gradient hu x)
    obtain ⟨D, hD'⟩ := MetricBundle.exists_orderSize_field_le hY hK' m
    refine ⟨1 + C * (1 + D), fun u hu => (hs hu (m + 1)).trans ?_⟩
    have hg := MetricBundle.isSmooth_gradient hu
    set A := eLpNorm (F.orderSize (m + 1) u) 2 (T.volume.restrict K')
    have h1 : eLpNorm (F'.forms.orderSize m fun x => ∑ i, formsSymbol γ i
        (F.forms.deriv i (F.gradient u) x)) 2 (T.volume.restrict K') ≤
          eLpNorm (F'.orderSize (m + 1) fun x => ∑ i, γ i (F.deriv i u x)) 2
            (T.volume.restrict K') + D * A := by
      have h2 : (fun x => ∑ i, formsSymbol γ i (F.forms.deriv i (F.gradient u) x)) = fun x =>
          F'.gradient (fun y => symbolMap γ (F.gradient u y)) x + F.symbolCurvature γ x (u x) :=
        funext fun x => (symbolMap_apply _ _).symm.trans (h.symbolMap_gradient_gradient hu x)
      have hg' := MetricBundle.isSmooth_gradient (hD hu)
      rw [h2, ← hγu]
      refine (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_add_le m hg' (hY u hu) x).trans
        ((eLpNorm_add_le (MetricBundle.measurable_orderSize m hg').aestronglyMeasurable
          (MetricBundle.measurable_orderSize m (hY u hu)).aestronglyMeasurable one_le_two).trans
            (add_le_add (eLpNorm_mono_enorm fun x => le_add_self) ?_))
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := F.orderSize m u)
        ((ae_restrict_iff' hK'.measurableSet).2 (ae_of_all _ fun x hx => hD' u hu x hx)) 2).trans
          (mul_le_mul_right ?_ _)
      exact eLpNorm_mono_enorm fun x => MetricBundle.orderSize_le_orderSize m.le_succ
    have h3 : eLpNorm (F.forms.orderSize m (F.gradient u)) 2 (T.volume.restrict K') ≤ A :=
      eLpNorm_mono_enorm fun x => le_add_self
    refine (add_le_add le_rfl ((hC _ hg).trans (mul_le_mul_right (add_le_add h3 h1) _))).trans ?_
    push_cast
    rw [add_mul, one_mul, mul_assoc]
    refine add_le_add le_self_add (mul_le_mul_right ?_ _)
    rw [add_mul, one_mul, ← add_assoc]
    exact add_le_add le_rfl (mul_le_mul_right le_self_add _)

end IsParallelSymbol

end FurtherProofs.InstantonKnot

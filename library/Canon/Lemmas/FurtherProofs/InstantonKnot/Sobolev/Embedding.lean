/-
Sections of class `L²_1` in dimension four lie in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Kato
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Powers

/-!
# Sections of class `L²_1` in dimension four

By the inequality of Kato the length of a section changes at most as fast as the section.  So the
inequality of Sobolev for real functions gives it for smooth sections with compact support, and it
passes to limits in `L²_1`.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsEmbedded`: the sections of class `L²_1` lie in `L⁴`.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEmbedded.value`: the embedding.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isEmbedded`: the inequality of Sobolev for sections.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_le_of_four`: smooth sections with
  derivatives in `L⁴` lie in all Lebesgue spaces of finite exponent.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

instance fact_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : M → V}

private theorem abs_change_le (hw : F.IsSmooth w) (i : Fin n) (x : M) :
    |frameDeriv T.frame i (fun y => ‖w y‖ ^ 2) x| ≤
      2 * ‖w x‖ * |(fun (i : Fin n) (x : M) => ‖F.deriv i w x‖) i x| :=
  hw.abs_frameDeriv_norm_sq_le (g := fun i x => ‖F.deriv i w x‖) (fun i x => by
    rw [abs_norm]
    exact abs_real_inner_le_norm _ _) i x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {S : Set M} {C : ℝ≥0}

/-- **From `L²` to `L⁴`**, for smooth sections. -/
theorem IsSmooth.eLpNorm_four_le (hw : F.IsSmooth w) (h : IsSobolevPiece I T.frame S C)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ S) : eLpNorm w 4 T.volume ≤
      (C + 1) * (eLpNorm w 2 T.volume + ∑ i, eLpNorm (F.deriv i w) 2 T.volume) := by
  simpa only [eLpNorm_norm] using h.eLpNorm_four_le_of_sq T.isMeasurableFrame hw.contMDiff_norm_sq
    hc hs (abs_change_le hw)

/-- **From `L⁴` to higher exponents**, for smooth sections. -/
theorem exists_eLpNorm_le_of_four (F : MetricBundle T V) (h : IsSobolevPiece I T.frame S C)
    (m : ℕ) : ∃ D : ℝ≥0, ∀ w, F.IsSmooth w → HasCompactSupport w → tsupport w ⊆ S →
      eLpNorm w (4 * (m + 1) : ℕ) T.volume ≤
        D * (eLpNorm w 4 T.volume + ∑ i, eLpNorm (F.deriv i w) 4 T.volume) := by
  obtain ⟨D, hD⟩ := h.exists_eLpNorm_le_of_sq (V := V) T.isMeasurableFrame m
  refine ⟨D, fun w hw hc hs => ?_⟩
  simpa only [eLpNorm_norm] using hD w _ hw.contMDiff_norm_sq hc hs (abs_change_le hw)

/-- The inequality for the pair of a smooth section. -/
theorem IsJet.eLpNorm_four_le {J : JetSpace T V} (hJ : F.IsJet J w)
    (h : IsSobolevPiece I T.frame S C) (hc : HasCompactSupport w) (hs : tsupport w ⊆ S) :
    eLpNorm w 4 T.volume ≤ (C + 1 : ℝ≥0) * ‖J‖ₑ := by
  have hw := hJ.isSmooth
  have h1 : ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖‖F.deriv i w x‖‖ₑ ^ 2) ∂T.volume = ‖J‖ₑ ^ 2 := by
    have h2 : ‖J‖ₑ ^ 2 = ‖J.fst‖ₑ ^ 2 + ‖J.snd‖ₑ ^ 2 := by
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have h3 : ‖J.fst‖ₑ ^ 2 = ∫⁻ x, ‖w x‖ₑ ^ 2 ∂T.volume := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hJ.fst_ae_eq]
      exact eLpNorm_pow_eq_lintegral w _ 2
    have h4 : ‖J.snd‖ₑ ^ 2 = ∫⁻ x, ∑ i, ‖‖F.deriv i w x‖‖ₑ ^ 2 ∂T.volume := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hJ.snd_ae_eq]
      refine (eLpNorm_pow_eq_lintegral (F.gradient w) _ 2).trans (lintegral_congr fun x => ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun i _ => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_norm, gradient_apply]
    rw [h2, h3, h4, lintegral_add_left (hw.stronglyMeasurable.enorm.pow_const 2)]
  refine (ENNReal.pow_le_pow_left_iff four_ne_zero).1 ?_
  calc eLpNorm w 4 T.volume ^ 4
      = ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume := eLpNorm_pow_eq_lintegral w _ 4
    _ ≤ C * (‖J‖ₑ ^ 2) ^ 2 := by
        rw [← h1]
        exact h.lintegral_pow_four_le_of_sq hw.contMDiff_norm_sq hc hs (abs_change_le hw)
    _ ≤ (C + 1 : ℝ≥0) ^ 4 * ‖J‖ₑ ^ 4 := by
        rw [← pow_mul]
        gcongr
        exact_mod_cast (le_self_add : C ≤ C + 1).trans (le_self_pow₀ le_add_self four_ne_zero)
    _ = _ := (mul_pow _ _ _).symm

/-- Bounds in `L⁴` pass to limits. -/
theorem isClosed_setOf_eLpNorm_four_le (F : MetricBundle T V) (c : ℝ≥0) :
    IsClosed {J : F.jets | eLpNorm (F.jetValue J) 4 T.volume ≤ c * ‖J‖ₑ} := by
  refine isSeqClosed_iff_isClosed.1 fun J K hJ hK => ?_
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.jetValue.continuous.tendsto K).comp hK)).exists_seq_tendsto_ae
  have h2 : Tendsto (fun k => (c : ℝ≥0∞) * ‖J (φ k)‖ₑ) atTop (𝓝 (c * ‖K‖ₑ)) :=
    ENNReal.Tendsto.const_mul (hK.comp hφ.tendsto_atTop).enorm (Or.inr ENNReal.coe_ne_top)
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => Lp.aestronglyMeasurable _) _ hlim).trans
    ((liminf_le_liminf (Eventually.of_forall fun k => hJ (φ k))).trans_eq h2.liminf_eq)

/-- **The inequality of Sobolev for sections with compact support.** -/
theorem eLpNorm_jetValue_le_of_supported [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (h : IsSobolevPiece I T.frame S C) {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ interior S) {J : F.jets} (hJ : J ∈ F.supportedJets K) :
    eLpNorm (F.jetValue J) 4 T.volume ≤ (C + 1 : ℝ≥0) * ‖J‖ₑ := by
  obtain ⟨L, w, hL, hc, hs, hlim⟩ := exists_seq_isJet_tendsto isOpen_interior hK hKS hJ
  refine (F.isClosed_setOf_eLpNorm_four_le (C + 1)).mem_of_tendsto hlim
    (Eventually.of_forall fun k => ?_)
  exact (eLpNorm_congr_ae (hL k).fst_ae_eq).trans_le
    ((hL k).eLpNorm_four_le h (hc k) ((hs k).trans interior_subset))

/-- The sections of class `L²_1` lie in `L⁴`, with the constant `C`. -/
def IsEmbedded (F : MetricBundle T V) (C : ℝ≥0) : Prop :=
  ∀ J : F.jets, eLpNorm (F.jetValue J) 4 T.volume ≤ C * ‖J‖ₑ

/-- **The inequality of Sobolev for sections of class `L²_1`.** -/
theorem isEmbedded (F : MetricBundle T V) (h : IsSobolevPiece I T.frame univ C) :
    F.IsEmbedded (C + 1) :=
  jets_induction (F.isClosed_setOf_eLpNorm_four_le (C + 1)) fun _ _ hc hJ =>
    (eLpNorm_congr_ae hJ.fst_ae_eq).trans_le (hJ.eLpNorm_four_le h hc (subset_univ _))

namespace IsEmbedded

variable (h : F.IsEmbedded C)
include h

private theorem memLp_jetValue (J : F.jets) : MemLp (F.jetValue J) 4 T.volume :=
  ⟨Lp.aestronglyMeasurable _,
    (h J).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩

private theorem norm_toLp_le (J : F.jets) : ‖(h.memLp_jetValue J).toLp _‖ ≤ C * ‖J‖ := by
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top)
    (h J)).trans_eq ?_
  rw [ENNReal.toReal_mul, toReal_enorm, ENNReal.coe_toReal]

/-- **The embedding of `L²_1` in `L⁴`.** -/
def value : F.jets →L[ℝ] Lp V 4 T.volume :=
  LinearMap.mkContinuous
    { toFun := fun J => (h.memLp_jetValue J).toLp _
      map_add' := fun J K => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add (F.jetValue J) (F.jetValue K))
      map_smul' := fun c J => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c (F.jetValue J)) }
    C h.norm_toLp_le

theorem coeFn_value (J : F.jets) : h.value J =ᵐ[T.volume] F.jetValue J :=
  (h.memLp_jetValue J).coeFn_toLp

theorem norm_value_le : ‖h.value‖ ≤ C := LinearMap.mkContinuous_norm_le _ C.2 _

end IsEmbedded

end MetricBundle

end FurtherProofs.InstantonKnot

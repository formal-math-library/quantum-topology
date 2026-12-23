/-
Sections of class `L²_1` over orbifolds of dimension four lie in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Kato
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Piece

/-!
# Sections of class `L²_1` over orbifolds of dimension four

By the inequality of Kato the length of a section changes at most as fast as the section.  So the
inequality of Sobolev for functions gives it for smooth sections with compact support, and it passes
to limits in `L²_1`.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsEmbedded`: the sections of class `L²_1` lie in `L⁴`.
* `FurtherProofs.Orbifold.MetricBundle.IsEmbedded.value`: the embedding.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isEmbedded`: the inequality of Sobolev for sections.
-/

open scoped ContDiff Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (eLpNorm_pow_eq_lintegral)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {T : MetricFrame I X n} {S : Set X} {C : ℝ≥0}

/-- **The inequality of Sobolev and Kato**: for a vector valued function the derivatives may be
replaced by any functions which bound the change of its length. -/
theorem MetricFrame.IsSobolevPiece.lintegral_pow_four_le_of_sq {V : Type*} [NormedAddCommGroup V]
    {w : X → V} (h : T.IsSobolevPiece S C) (hw : IsSmoothFunction I fun x => ‖w x‖ ^ 2)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ S) {g : Fin n → X → ℝ}
    (hg : ∀ i x, |T.frameDeriv i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x|) :
    ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume ≤
      C * (∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖g i x‖ₑ ^ 2) ∂T.volume) ^ 2 := by
  obtain ⟨f, hf, hfw, hfg, hlim⟩ := MetricFrame.exists_seq_tendsto_norm_of_sq hw hg
  have hf0 (m : ℕ) : Function.support (f m) ⊆ Function.support w := fun x hx hx0 =>
    hx (abs_nonpos_iff.1 ((hfw m x).trans_eq (by rw [hx0, norm_zero])))
  have hb (m : ℕ) : ∫⁻ x, ‖f m x‖ₑ ^ 4 ∂T.volume ≤
      C * (∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖g i x‖ₑ ^ 2) ∂T.volume) ^ 2 := by
    refine (h (f m) (hf m) (hc.mono (hf0 m)) ((closure_mono (hf0 m)).trans hs)).trans ?_
    unfold MetricFrame.energy
    gcongr with x i
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hfw m x)
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hfg m i x)
  calc ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume
      = ∫⁻ x, liminf (fun m => ‖f m x‖ₑ ^ 4) atTop ∂T.volume := by
        refine lintegral_congr fun x => (Tendsto.liminf_eq ?_).symm
        have h1 := ENNReal.Tendsto.pow (n := 4) (hlim x).enorm
        rwa [enorm_norm] at h1
    _ ≤ liminf (fun m => ∫⁻ x, ‖f m x‖ₑ ^ 4 ∂T.volume) atTop :=
        lintegral_liminf_le fun m => (hf m).continuous.measurable.enorm.pow_const 4
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
        obtain ⟨m, hm⟩ := hb'.exists
        exact hm.trans (hb m)

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : X → V}

/-- **The inequality of Sobolev for smooth sections.** -/
theorem IsSmooth.lintegral_pow_four_le (hw : F.IsSmooth w) (h : T.IsSobolevPiece S C)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ S) : ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume ≤
      C * (∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖F.deriv i w x‖ₑ ^ 2) ∂T.volume) ^ 2 := by
  simpa using h.lintegral_pow_four_le_of_sq hw.contMDiff_norm_sq hc hs
    (hw.abs_frameDeriv_norm_sq_le (g := fun i x => ‖F.deriv i w x‖) fun i x => by
      rw [abs_norm]
      exact abs_real_inner_le_norm _ _)

/-- The inequality for the pair of a smooth section. -/
theorem IsJet.eLpNorm_four_le {J : JetSpace T V} (hJ : F.IsJet J w) (h : T.IsSobolevPiece S C)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ S) :
    eLpNorm w 4 T.volume ≤ (C + 1 : ℝ≥0) * ‖J‖ₑ := by
  have hw := hJ.isSmooth
  have h1 : ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖F.deriv i w x‖ₑ ^ 2) ∂T.volume = ‖J‖ₑ ^ 2 := by
    have h2 : ‖J‖ₑ ^ 2 = ‖J.fst‖ₑ ^ 2 + ‖J.snd‖ₑ ^ 2 := by
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have h3 : ‖J.fst‖ₑ ^ 2 = ∫⁻ x, ‖w x‖ₑ ^ 2 ∂T.volume := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hJ.fst_ae_eq]
      exact eLpNorm_pow_eq_lintegral w _ 2
    have h4 : ‖J.snd‖ₑ ^ 2 = ∫⁻ x, ∑ i, ‖F.deriv i w x‖ₑ ^ 2 ∂T.volume := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hJ.snd_ae_eq]
      refine (eLpNorm_pow_eq_lintegral (F.gradient w) _ 2).trans (lintegral_congr fun x => ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun i _ => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, gradient_apply]
    rw [h2, h3, h4, lintegral_add_left (hw.stronglyMeasurable.enorm.pow_const 2)]
  refine (ENNReal.pow_le_pow_left_iff four_ne_zero).1 ?_
  calc eLpNorm w 4 T.volume ^ 4
      = ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume := eLpNorm_pow_eq_lintegral w _ 4
    _ ≤ C * (‖J‖ₑ ^ 2) ^ 2 := by
        rw [← h1]
        exact hw.lintegral_pow_four_le h hc hs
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

/-- The sections of class `L²_1` lie in `L⁴`, with the constant `C`. -/
def IsEmbedded (F : MetricBundle T V) (C : ℝ≥0) : Prop :=
  ∀ J : F.jets, eLpNorm (F.jetValue J) 4 T.volume ≤ C * ‖J‖ₑ

/-- **The inequality of Sobolev for sections of class `L²_1`.** -/
theorem isEmbedded (F : MetricBundle T V) (h : T.IsSobolevPiece univ C) : F.IsEmbedded (C + 1) :=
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

end FurtherProofs.Orbifold

/-
The compactness of Rellich for sections over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalRellich
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Rellich's theorem on compact sets of orbifolds

The product of a section of class `L²_1` with a function of compact support depends compactly on the
section, as a square integrable section.  This follows from the same fact on the manifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isCompactOperator_jetValue_jetSmul`: the compactness of
  Rellich.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {θ : X → ℝ}

/-- **The compactness of Rellich.** -/
theorem isCompactOperator_jetValue_jetSmul (F : MetricBundle T V) (hθ : T.IsBoundedCutoff θ)
    (hc : HasCompactSupport θ) : IsCompactOperator (F.jetValue ∘L F.jetSmul hθ) := by
  refine InstantonKnot.isCompactOperator_of_dense dense_univ fun J hJ => ?_
  -- the sections on the manifold have a convergent subsequence
  obtain ⟨φ, f, hφ, hlim, -⟩ := InstantonKnot.MetricBundle.exists_subseq_convergesLocally
    (fun k => (isLocalJet_jet (J k)).comp_proj) fun L hL => by
      obtain ⟨C, hC1, hC⟩ := T.exists_map_restrict_le hL
      have key {Z : Type _} [NormedAddCommGroup Z] (a : Lp Z 2 T.volume) (ha : ‖a‖ₑ ≤ 1) :
          eLpNorm (a ∘ proj) 2 (T.cover.volume.restrict L) ≤ C := by
        refine (MetricFrame.eLpNorm_comp_proj_le hC1 hC one_le_two
          (Lp.aestronglyMeasurable a).restrict).trans ((mul_le_mul_right
            ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_) _).trans_eq (mul_one _))
        rwa [← Lp.enorm_def]
      have h1 (k : ℕ) : ‖(J k).1‖ₑ ≤ 1 := by
        rw [← ENNReal.coe_one, enorm_le_coe]
        exact (hJ k).2
      exact ⟨C, fun k => ⟨key _ ((WithLp.enorm_fst_le _ _).trans (h1 k)),
        key _ ((WithLp.enorm_snd_le _ _).trans (h1 k))⟩⟩
  obtain ⟨L, -, hL, -, -, -, -, hKL, -⟩ :=
    T.exists_compact_pair hc.isCompact (K' := univ) (by simp)
  obtain ⟨B, hB⟩ := hθ.exists_bound
  set e : ℕ → ℝ≥0∞ := fun m =>
    eLpNorm (F.jetValue (J (φ m)) ∘ proj - f) 2 (T.cover.volume.restrict L)
  have he : Tendsto e atTop (𝓝 0) := (hlim L hL).2.2
  have h1 : CauchySeq fun m => (F.jetValue ∘L F.jetSmul hθ) (J (φ m)) := by
    refine (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm _).2 ?_
    have h2 : Tendsto (fun m : ℕ × ℕ => ENNReal.ofReal B * (e m.1 + e m.2)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using ENNReal.Tendsto.const_mul ((he.comp tendsto_fst).add (he.comp tendsto_snd))
        (.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun m => ?_
    set a := F.jetValue (J (φ m.1))
    set b := F.jetValue (J (φ m.2))
    have h3 : AEStronglyMeasurable (a - b : X → V) T.volume :=
      (Lp.aestronglyMeasurable a).sub (Lp.aestronglyMeasurable b)
    calc eLpNorm ((F.jetValue ∘L F.jetSmul hθ) (J (φ m.1)) -
          (F.jetValue ∘L F.jetSmul hθ) (J (φ m.2)) : X → V) 2 T.volume
        = eLpNorm (fun x => θ x • (a x - b x)) 2 T.volume := eLpNorm_congr_ae (by
          filter_upwards [coeFn_jetValue_jetSmul hθ (J (φ m.1)),
            coeFn_jetValue_jetSmul hθ (J (φ m.2))] with x h4 h5
          exact (congrArg₂ (fun p q => p - q) h4 h5).trans (smul_sub _ _ _).symm)
      _ = eLpNorm (fun x => θ x • (a x - b x)) 2 (T.volume.restrict (tsupport θ)) :=
          (eLpNorm_restrict_eq_of_support_subset ((Function.support_smul_subset_left _ _).trans
            (subset_tsupport θ))).symm
      _ ≤ ENNReal.ofReal B * eLpNorm (a - b : X → V) 2 (T.volume.restrict (tsupport θ)) :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)) 2
      _ ≤ ENNReal.ofReal B * (e m.1 + e m.2) := mul_le_mul_right ?_ _
    refine (MetricFrame.eLpNorm_le_eLpNorm_comp_proj hKL h3).trans ?_
    have h4 (k : ℕ) := ((hlim L hL).1 k).1.sub (hlim L hL).2.1.1
    refine (eLpNorm_sub_le (h4 m.1) (h4 m.2) one_le_two).trans_eq' (congrArg (eLpNorm · _ _) ?_)
    exact sub_sub_sub_cancel_right _ _ f
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h1
  exact ⟨φ, y, hφ, hy⟩

end FurtherProofs.Orbifold.MetricBundle

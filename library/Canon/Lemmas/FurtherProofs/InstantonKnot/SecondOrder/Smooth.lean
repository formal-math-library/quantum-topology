/-
Smooth sections of class `L²_2` of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product

/-!
# Smooth sections of class `L²_2`

On a manifold with an exhaustion a smooth section is of class `L²_1` if it is square integrable with
its covariant derivative, and of class `L²_2` if this also holds for the second derivative.  So in
dimension four the inequality of Sobolev holds for all smooth sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSecondJet_of_memLp`: smooth sections of class
  `L²_2`.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.eLpNorm_four_le_of_isExhaustion`: the
  inequality of Sobolev for smooth sections.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsExhaustion IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {w : M → V} {C : ℝ≥0} {τ : M → ℝ}

/-- The norm of a pair is at most the sum of those of its parts. -/
theorem enorm_le_add {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (x : WithLp 2 (X × Y)) : ‖x‖ₑ ≤ ‖x.fst‖ₑ + ‖x.snd‖ₑ := by
  simp only [enorm_eq_nnnorm]
  exact_mod_cast norm_le_norm_fst_add_norm_snd x

theorem IsJet.enorm_le {J : JetSpace T V} (hJ : F.IsJet J w) :
    ‖J‖ₑ ≤ eLpNorm w 2 T.volume + eLpNorm (F.gradient w) 2 T.volume := by
  refine (enorm_le_add J).trans_eq ?_
  rw [Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hJ.fst_ae_eq, eLpNorm_congr_ae hJ.snd_ae_eq]

variable [FiniteDimensional ℝ V]

theorem IsSecondJet.enorm_le {J : SecondJetSpace T V} (hJ : F.IsSecondJet J w) :
    ‖J‖ₑ ≤ eLpNorm w 2 T.volume + eLpNorm (F.gradient w) 2 T.volume +
      (eLpNorm (F.gradient w) 2 T.volume + eLpNorm (F.forms.gradient (F.gradient w)) 2 T.volume) :=
  (enorm_le_add J).trans (add_le_add hJ.fst.enorm_le hJ.snd.enorm_le)

section SecondJets

variable {J : F.secondJets}

theorem IsSecondJet.eLpNorm_two_le (hJ : F.IsSecondJet J.1 w) : eLpNorm w 2 T.volume ≤ ‖J‖ₑ ∧
    eLpNorm (F.gradient w) 2 T.volume ≤ ‖J‖ₑ ∧
      eLpNorm (F.forms.gradient (F.gradient w)) 2 T.volume ≤ ‖J‖ₑ := by
  have h1 : ‖J.1.fst‖ₑ ≤ ‖J‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1)
  have h2 : ‖J.1.snd‖ₑ ≤ ‖J‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_snd_le _ J.1)
  have h3 : ‖J.1.fst.fst‖ₑ ≤ ‖J.1.fst‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1.fst)
  have h4 : ‖J.1.fst.snd‖ₑ ≤ ‖J.1.fst‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_snd_le _ J.1.fst)
  have h5 : ‖J.1.snd.snd‖ₑ ≤ ‖J.1.snd‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_snd_le _ J.1.snd)
  rw [Lp.enorm_def, eLpNorm_congr_ae hJ.fst.fst_ae_eq] at h3
  rw [Lp.enorm_def, eLpNorm_congr_ae hJ.fst.snd_ae_eq] at h4
  rw [Lp.enorm_def, eLpNorm_congr_ae hJ.snd.snd_ae_eq] at h5
  exact ⟨h3.trans h1, h4.trans h1, h5.trans h2⟩

theorem IsSecondJet.eLpNorm_four_le (hJ : F.IsSecondJet J.1 w)
    (hS : IsSobolevPiece I T.frame univ C) : eLpNorm w 4 T.volume ≤ (C + 1) * ‖J‖ₑ ∧
      eLpNorm (F.gradient w) 4 T.volume ≤ (C + 1) * ‖J‖ₑ := by
  have h1 : ‖F.toJet J‖ₑ ≤ ‖J‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1)
  have h2 : ‖F.gradientJet J‖ₑ ≤ ‖J‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_snd_le _ J.1)
  have h3 := F.isEmbedded hS (F.toJet J)
  have h4 := F.forms.isEmbedded hS (F.gradientJet J)
  have h5 : F.jetValue (F.toJet J) =ᵐ[T.volume] w := hJ.fst.fst_ae_eq
  have h6 : F.forms.jetValue (F.gradientJet J) =ᵐ[T.volume] F.gradient w := hJ.snd.fst_ae_eq
  rw [eLpNorm_congr_ae h5] at h3
  rw [eLpNorm_congr_ae h6] at h4
  push_cast at h3 h4
  exact ⟨h3.trans (mul_le_mul_right h1 _), h4.trans (mul_le_mul_right h2 _)⟩

/-- The square of the length of a section of class `L²_2`. -/
theorem IsSecondJet.eLpNorm_norm_sq_le (hJ : F.IsSecondJet J.1 w)
    (hS : IsSobolevPiece I T.frame univ C) (h1 : ‖J‖ ≤ 1) :
    eLpNorm (fun x => ‖w x‖ ^ 2) 4 T.volume ≤ 3 * (C + 1) ^ 3 := by
  have hB := F.isParallelPairing_inner
  have h2 := (trivial T ℝ).isEmbedded hS (secondProduct hS hB J J)
  have h3 := norm_secondProduct_le hS hB (b := 1) (fun p q => by
    simpa using norm_inner_le_norm (𝕜 := ℝ) p q) J J
  have h4 : (trivial T ℝ).jetValue (secondProduct hS hB J J) =ᵐ[T.volume] fun x => ‖w x‖ ^ 2 := by
    have h5 : F.jetValue (F.toJet J) =ᵐ[T.volume] w := hJ.fst.fst_ae_eq
    filter_upwards [coeFn_jetValue_secondProduct hS hB J J, h5] with x h6 h7
    rw [h6, h7]
    exact real_inner_self_eq_norm_sq (w x)
  rw [eLpNorm_congr_ae h4] at h2
  have h5 : ‖secondProduct hS hB J J‖₊ ≤ 3 * (C + 1) ^ 2 := by
    refine NNReal.coe_le_coe.1 (h3.trans ?_)
    push_cast
    rw [mul_one]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ h1 (norm_nonneg _) h1)
  refine h2.trans ((mul_le_mul_right (ENNReal.coe_le_coe.2 h5) _).trans_eq ?_)
  push_cast
  ring

end SecondJets

variable [T2Space M]

/-- **The inequality of Sobolev** for smooth sections on a manifold with an exhaustion. -/
theorem IsSmooth.eLpNorm_four_le_of_isExhaustion (hw : F.IsSmooth w) (hτ : IsExhaustion T.frame τ)
    (hS : IsSobolevPiece I T.frame univ C) : eLpNorm w 4 T.volume ≤
      (C + 1) * (eLpNorm w 2 T.volume + eLpNorm (F.gradient w) 2 T.volume) := by
  by_cases h : eLpNorm w 2 T.volume + eLpNorm (F.gradient w) 2 T.volume = ⊤
  · rw [h, ENNReal.mul_top (by simp)]
    exact le_top
  · obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 h
    obtain ⟨J, hJ⟩ := exists_isJet_of_memLp hτ hw
      ⟨hw.stronglyMeasurable.aestronglyMeasurable, h0.lt_top⟩
      ⟨hw.stronglyMeasurable_gradient.aestronglyMeasurable, h1.lt_top⟩
    refine (eLpNorm_congr_ae hJ.fst_ae_eq).symm.trans_le ((F.isEmbedded hS J).trans ?_)
    exact mul_le_mul_right hJ.enorm_le _

/-- **From `L⁴` to `L⁸`**, for smooth sections on a manifold with an exhaustion. -/
theorem IsSmooth.eLpNorm_inner_self_le (hw : F.IsSmooth w) (hτ : IsExhaustion T.frame τ)
    (hS : IsSobolevPiece I T.frame univ C) : eLpNorm (fun x => ⟪w x, w x⟫) 4 T.volume ≤
      (C + 1) * (eLpNorm w 4 T.volume *
        (eLpNorm w 4 T.volume + 2 * eLpNorm (F.gradient w) 4 T.volume)) := by
  have := SeibergWitten.holderTriple_four
  have hB := F.isParallelPairing_inner
  refine ((hB.isSmooth hw hw).eLpNorm_four_le_of_isExhaustion hτ hS).trans
    (mul_le_mul_right ?_ _)
  have hm := hw.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2) hm hm
    (fun p q => ⟪p, q⟫) 1 (ae_of_all _ fun x => by
      rw [one_mul]
      exact norm_inner_le_norm (𝕜 := ℝ) _ _)
  have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2) hm
    hw.stronglyMeasurable_gradient.aestronglyMeasurable
    (fun p a => mapForm n (innerₗ V p) a + mapForm n ((innerₗ V).flip p) a) 2
    (ae_of_all _ fun x => by
      have h3 := norm_mapForm_le_mul (L := innerₗ V (w x)) (norm_nonneg _)
        (fun q => norm_inner_le_norm _ _) (F.gradient w x)
      have h4 := norm_mapForm_le_mul (L := (innerₗ V).flip (w x)) (norm_nonneg _)
        (fun q => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)) (F.gradient w x)
      exact (norm_add_le_of_le h3 h4).trans_eq
        (by ring : _ = (2 : ℝ) * ‖w x‖ * ‖F.gradient w x‖))
  have h5 : (trivial T ℝ).gradient (fun x => ⟪w x, w x⟫) = fun x =>
      mapForm n (innerₗ V (w x)) (F.gradient w x) +
        mapForm n ((innerₗ V).flip (w x)) (F.gradient w x) :=
    funext fun x => hB.gradient (hw.isDiffAt x) (hw.isDiffAt x)
  refine (add_le_add h1 ((congrArg (eLpNorm · 2 T.volume) h5).trans_le h2)).trans_eq ?_
  push_cast
  ring

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Smooth sections of class `L²_2`** on a manifold with an exhaustion. -/
theorem exists_isSecondJet_of_memLp (hτ : IsSecondExhaustion T τ) (hw : F.IsSmooth w)
    (h0 : MemLp w 2 T.volume) (h1 : MemLp (F.gradient w) 2 T.volume)
    (h2 : MemLp (F.forms.gradient (F.gradient w)) 2 T.volume) :
    ∃ J : F.secondJets, F.IsSecondJet J.1 w := by
  obtain ⟨J, hJ⟩ := exists_isJet_of_memLp hτ.toIsExhaustion hw h0 h1
  obtain ⟨K, hK⟩ := exists_isJet_of_memLp hτ.toIsExhaustion (isSmooth_gradient hw) h1 h2
  have h : WithLp.toLp 2 (J.1, K.1) ∈ F.secondJets := by
    rw [secondJets_eq_secondPairs hτ]
    exact ⟨J.2, K.2, Lp.ext (hK.fst_ae_eq.trans hJ.snd_ae_eq.symm)⟩
  exact ⟨⟨_, h⟩, hJ, hK⟩

end FurtherProofs.InstantonKnot.MetricBundle

/-
Pairs for Riemannian metrics near a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Conditions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.FamilyCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Basic

/-!
# Pairs for near metrics

Let the metrics of a smooth family be equal to the given one off a compact set.  For parameters near
a given one the spaces of pairs of class `L²_2` are the same, with equivalent norms, and a spinor
with a gap for the given metric has a gap for the others, with one constant.

## Main definition

* `FurtherProofs.MonopoleKnot.stretchEquiv`: a pair at a point in the frames of another metric.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isFamilyEquiv_pairs`: the bundles of pairs for the
  metrics of a smooth family.
* `FurtherProofs.MonopoleKnot.exists_isSecondJet_stretchPair`: pairs of class `L²_2`.
* `FurtherProofs.MonopoleKnot.HasPhaseGap.of_isJetField`,
  `FurtherProofs.MonopoleKnot.HasPhaseGap.exists_stretch`: the gap.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory WithLp Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- A pair at a point in the frames of another metric. -/
def stretchEquiv (G : T.Stretch) (x : M) : PairSpace ≃L[ℝ] PairSpace :=
  ((prodContinuousLinearEquiv 2 ℝ _ ℍ[ℝ]).trans ((G.formEquiv (fun _ => .refl ℝ ℝ) x).prodCongr
    (.refl ℝ ℍ[ℝ]))).trans (prodContinuousLinearEquiv 2 ℝ _ ℍ[ℝ]).symm

theorem stretchEquiv_apply (G : T.Stretch) (u : M → PairSpace) (x : M) :
    stretchEquiv G x (u x) = stretchPair G u x := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  exact (G.formEquiv_apply (fun _ => .refl ℝ ℝ) x _ i).trans
    (G.components_apply (fun y => (u y).fst) x i).symm

variable [FiniteDimensional ℝ E] {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {K : Set M}

/-- The positive spinors for the metrics of a smooth family. -/
theorem SpincBundle.isFamilyEquiv_plus (S : SpincBundle T) (hG : MetricFrame.IsSmoothFamily G)
    (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) :
    IsFamilyEquiv K S.plus (fun l => (S.stretch (G l)).plus) fun _ _ => .refl ℝ ℍ[ℝ] where
  isFamily := S.contMDiffOn_gaugeForm_stretch hG
  contMDiffOn k p := contMDiffOn_const.congr fun z _ => (S.plus.turn k z.2).apply_symm_apply p
  eq_refl _ _ _ := rfl
  isIdentification l hK := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    refine isIdentification_of_gauge
      ((trivial T ℝ).isIdentification_stretch hK.isOpen_compl (h1 l)).toIsIdentification id
        (fun k x _ hk => hk) (fun k x hx => rfl) fun k i x hx => ?_
    show ∑ q, (G l).toFun x i q • S.plus.form k q x + (S.plus.turn k x).toLinearEquiv.conj
      (-(LinearMap.mul ℝ ℍ[ℝ] (leftPart (stretchForm (G l) i x)))) = S.plus.form k i x
    rw [stretchForm_eq_zero (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) (h1 l)), h1 l x hx]
    simp [Matrix.one_apply]

/-- **Pairs for the metrics of a smooth family.** -/
theorem SpincBundle.isFamilyEquiv_pairs (S : SpincBundle T) (hG : MetricFrame.IsSmoothFamily G)
    (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) :
    IsFamilyEquiv K S.pairs (fun l => (S.stretch (G l)).pairs) fun l => stretchEquiv (G l) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ((isFamilyEquiv_trivial h1).forms hG h1).prod (S.isFamilyEquiv_plus hG h1)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M]

/-- **Pairs of class `L²_2` for near metrics.** -/
theorem exists_isSecondJet_stretchPair [SigmaCompactSpace M] (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) : ∃ C : ℝ, ∀ᶠ l in 𝓝 l₀,
      (∀ (J : S.pairs.secondJets) v, S.pairs.IsSecondJet J.1 v →
        ∃ J' : (S.stretch (G l)).pairs.secondJets,
          (S.stretch (G l)).pairs.IsSecondJet J'.1 (stretchPair (G l) v) ∧ ‖J'‖ ≤ C * ‖J‖) ∧
      ∀ (J' : (S.stretch (G l)).pairs.secondJets) v,
        (S.stretch (G l)).pairs.IsSecondJet J'.1 (stretchPair (G l) v) →
          ∃ J : S.pairs.secondJets, S.pairs.IsSecondJet J.1 v ∧ ‖J‖ ≤ C * ‖J'‖ := by
  obtain ⟨C, hC⟩ := (S.isFamilyEquiv_pairs hG h1).exists_isSecondJetField hG hK h1 l₀
  refine ⟨12 * C ^ 2, hC.mono fun l hl => ⟨fun J v hJ => ?_, fun J v hJ => ?_⟩⟩
  · obtain ⟨Φ, hΦ, hΦ'⟩ := hl.1.exists_secondJetMap
    exact ⟨Φ J, (funext fun x => stretchEquiv_apply (G l) v x) ▸ hΦ' J v hJ, hΦ J⟩
  · obtain ⟨Φ, hΦ, hΦ'⟩ := hl.2.exists_secondJetMap
    refine ⟨Φ J, ?_, hΦ J⟩
    have h2 := hΦ' J _ hJ
    have h3 : (fun x => (stretchEquiv (G l) x).symm (stretchPair (G l) v x)) = v :=
      funext fun x => (stretchEquiv (G l) x).symm_apply_eq.2 (stretchEquiv_apply (G l) v x).symm
    exact h3 ▸ h2

section Gap

variable {T' : MetricFrame I M 4} {C B : ℝ≥0} {φ : M → ℍ[ℝ]}

/-- **The gap for another metric.** -/
theorem HasPhaseGap.of_isJetField (hC : HasPhaseGap T φ C)
    (h : IsJetField (trivial T ℝ) (trivial T' ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) B)
    (h' : IsJetField (trivial T' ℝ) (trivial T ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) B) :
    HasPhaseGap T' φ (16 * B ^ 8 * (1 + C)) := by
  obtain ⟨Φ, h1, h2, -, h3, h4⟩ := h.exists_jetEquiv h' (fun _ _ => rfl) fun _ _ => rfl
  have hB : (1 : ℝ) ≤ B := h.one_le
  have hg (J : (trivial T' ℝ).jets) : ‖(trivial T ℝ).jetGradient (Φ.symm J)‖ ≤
      B ^ 2 * ‖(trivial T' ℝ).jetGradient J‖ := by
    refine jets_induction (P := fun J => ‖(trivial T ℝ).jetGradient (Φ.symm J)‖ ≤
      B ^ 2 * ‖(trivial T' ℝ).jetGradient J‖) (isClosed_le (by fun_prop) (by fun_prop))
        (fun J f hf hJ => ?_) J
    have h5 : eLpNorm ((trivial T ℝ).gradient f) 2 T.volume ≤
        B * (B * eLpNorm ((trivial T' ℝ).gradient f) 2 T'.volume) :=
      (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x =>
        h'.norm_gradient_trivial_le (isSmooth_trivial.1 hJ.isSmooth) x) 2).trans (mul_le_mul_right
          (PropertyP.eLpNorm_le_mul_of_le_smul h'.volume_le h'.one_le one_le_two _) _)
    have h6 : eLpNorm ((trivial T' ℝ).gradient f) 2 T'.volume ≠ ⊤ :=
      eLpNorm_congr_ae hJ.snd_ae_eq ▸ Lp.eLpNorm_ne_top _
    have h7 := ENNReal.toReal_mono (by finiteness) h5
    have h8 : (trivial T ℝ).IsJet (Φ.symm J).1 f := h3 J f hJ
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← mul_assoc, ← sq,
      ← eLpNorm_congr_ae h8.snd_ae_eq, ← eLpNorm_congr_ae hJ.snd_ae_eq] at h7
  have hv (J : (trivial T' ℝ).jets) : (trivial T' ℝ).jetValue J =ᵐ[T'.volume]
      (trivial T ℝ).jetValue (Φ.symm J) := by
    have h5 := h4 (Φ.symm J)
    rwa [Φ.apply_symm_apply] at h5
  refine ⟨hC.aestronglyMeasurable.mono_ac h.absolutelyContinuous, hC.nonneg, fun x =>
    (hC.le x).trans ?_, fun J => ⟨norm_fst_le _ J.1, norm_snd_le _ J.1⟩, fun J => ?_, fun J => ?_⟩
  · calc (C : ℝ) ≤ 1 * (1 + C) := by linarith
      _ ≤ 16 * B ^ 8 * (1 + C) := by
        gcongr
        linarith [one_le_pow₀ hB (n := 8)]
  · refine (eLpNorm_congr_ae (hv J)).trans_le ((PropertyP.eLpNorm_le_mul_of_le_smul h.volume_le
      h.one_le (by norm_num) _).trans ((mul_le_mul_right (hC.eLpNorm_le (Φ.symm J)) _).trans ?_))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ← ENNReal.ofReal_mul B.coe_nonneg, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (B : ℝ) * (C * ‖Φ.symm J‖) ≤ B * ((1 + C) * (4 * B ^ 2 * ‖J‖)) := by
          gcongr
          · linarith
          · exact h2 J
      _ = 4 * B ^ 3 * (1 + C) * ‖J‖ := by ring
      _ ≤ 16 * B ^ 8 * (1 + C) * ‖J‖ := by
          gcongr
          · norm_num
          · norm_num
  · have h5 : ∫ x, ‖φ x‖ ^ 2 * (trivial T ℝ).jetValue (Φ.symm J) x ^ 2 ∂T.volume ≤
        B * ∫ x, ‖φ x‖ ^ 2 * (trivial T' ℝ).jetValue J x ^ 2 ∂T'.volume := by
      have h6 : Integrable (fun x => ‖φ x‖ ^ 2 * (trivial T' ℝ).jetValue J x ^ 2) T'.volume :=
        (Lp.memLp _).integrable_sq.bdd_mul (c := C)
          (hC.aestronglyMeasurable.mono_ac h.absolutelyContinuous)
            (ae_of_all _ fun x => (Real.norm_of_nonneg (hC.nonneg x)).trans_le (hC.le x))
      have h7 := integral_mono_measure h'.volume_le (ae_of_all _ fun x => by positivity)
        (h6.smul_measure ENNReal.coe_ne_top)
      rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at h7
      refine le_trans (le_of_eq (integral_congr_ae ?_)) h7
      filter_upwards [h'.absolutelyContinuous.ae_le (hv J)] with x hx
      rw [hx]
    have h6 : ‖J‖ ≤ 4 * B ^ 2 * ‖Φ.symm J‖ := by
      have h7 := h1 (Φ.symm J)
      rwa [Φ.apply_symm_apply] at h7
    have h7 : 0 ≤ ∫ x, ‖φ x‖ ^ 2 * (trivial T' ℝ).jetValue J x ^ 2 ∂T'.volume :=
      integral_nonneg fun x => by positivity
    calc ‖J‖ ^ 2 ≤ (4 * B ^ 2 * ‖Φ.symm J‖) ^ 2 := by gcongr
      _ = 16 * B ^ 4 * ‖Φ.symm J‖ ^ 2 := by ring
      _ ≤ 16 * B ^ 4 * (C * ((B ^ 2 * ‖(trivial T' ℝ).jetGradient J‖) ^ 2 +
          B * ∫ x, ‖φ x‖ ^ 2 * (trivial T' ℝ).jetValue J x ^ 2 ∂T'.volume)) := by
        refine mul_le_mul_of_nonneg_left ((hC.sq_norm_le (Φ.symm J)).trans ?_) (by positivity)
        gcongr
        exact hg J
      _ ≤ 16 * B ^ 4 * ((1 + C) * (B ^ 4 * ‖(trivial T' ℝ).jetGradient J‖ ^ 2 +
          B ^ 4 * ∫ x, ‖φ x‖ ^ 2 * (trivial T' ℝ).jetValue J x ^ 2 ∂T'.volume)) := by
        gcongr ?_ * (?_ * (?_ + ?_ * _))
        · linarith
        · exact (by ring : _ = _).le
        · exact le_self_pow₀ hB (by norm_num)
      _ = _ := by
        push_cast
        ring

end Gap

/-- **The gap for near metrics.** -/
theorem HasPhaseGap.exists_stretch [SigmaCompactSpace M] (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) {φ : M → ℍ[ℝ]} {C : ℝ≥0}
    (h : HasPhaseGap T φ C) : ∃ C' : ℝ≥0, ∀ᶠ l in 𝓝 l₀, HasPhaseGap (T.stretch (G l)) φ C' := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨B, hB⟩ := (isFamilyEquiv_trivial (V := ℝ) h1).exists_isJetField hG hK h1 l₀
  exact ⟨_, hB.mono fun l hl => h.of_isJetField hl.1 hl.2⟩

end FurtherProofs.MonopoleKnot

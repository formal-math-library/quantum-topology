/-
Gauge fixing near an irreducible pair, for Riemannian metrics near a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero.Core
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.MetricBound

/-!
# Gauge fixing for near metrics

Let the metrics of a smooth family be equal to the given one off a compact set, and let `u` be an
irreducible pair.  For the metrics near a given one, each pair near `u` is carried by a gauge
transformation to a pair in the slice through `u` for that metric, and small pairs in this slice are
not carried to each other, with one constant for all these metrics.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isGaugeBetween_stretch`: gauge fixing.
* `FurtherProofs.MonopoleKnot.exists_forall_eq_one_stretch`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory WithLp Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {K : Set M} {C : ℝ≥0} {τ : M → ℝ}
  {N : ℝ}

/-- **Uniqueness in the slice for near metrics.** -/
theorem exists_forall_eq_one_stretch (hτ : PropertyP.IsExhaustion T.frame τ)
    (hu : S.pairs.IsSmooth u) (hC : HasPhaseGap T (fun x => (u x).snd) C)
    (hC' : S.pairs.IsEmbedded C) (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l in 𝓝 l₀,
      ∀ v w (J J' : S.pairs.secondJets), S.pairs.IsSecondJet J.1 v → S.pairs.IsSecondJet J'.1 w →
        ‖J‖ ≤ δ → ‖J'‖ ≤ δ → S.theory.fixing (G l) u v = 0 → S.theory.fixing (G l) u w = 0 →
          ∀ g, IsGaugeBetween T u v w g → MemLp (fun x => g x - 1) 2 T.volume → g = 1 := by
  obtain ⟨C₁, hC₁⟩ := hC.exists_stretch hG hK h1 l₀
  obtain ⟨B, hB⟩ := (S.isFamilyEquiv_pairs hG h1).exists_isJetField hG hK h1 l₀
  obtain ⟨C₂, hC₂⟩ := exists_isSecondJet_stretchPair (S := S) hG hK h1 l₀
  obtain ⟨δ, hδ, h⟩ := exists_forall_eq_one I M (max C₁ (B * (B * (C * (4 * B ^ 2)))))
  refine ⟨δ / (|C₂| + 1), by positivity, ?_⟩
  filter_upwards [hC₁, hB, hC₂] with l h₁ h₂ h₃ v w J J' hJ hJ' hJδ hJδ' hv hw g hg hg2
  have h5 : (S.stretch (G l)).pairs.IsEmbedded (max C₁ (B * (B * (C * (4 * B ^ 2))))) := fun J =>
    (h₂.1.isEmbedded h₂.2 (fun x p => (stretchEquiv (G l) x).symm_apply_apply p)
      (fun x p => (stretchEquiv (G l) x).apply_symm_apply p) hC' J).trans
        (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _)
  have h4 {J : S.pairs.secondJets} {K : (S.stretch (G l)).pairs.secondJets}
      (hJ : ‖J‖ ≤ δ / (|C₂| + 1)) (hK : ‖K‖ ≤ C₂ * ‖J‖) :
      ‖(S.stretch (G l)).pairs.toJet K‖ ≤ δ := by
    have h5 := (le_div_iff₀ (by positivity)).1 hJ
    refine (WithLp.norm_fst_le _ K.1).trans (hK.trans (le_trans ?_ h5))
    nlinarith [le_abs_self C₂, norm_nonneg J]
  exact (h₃.1 J v hJ).elim fun K₁ hK₁ => (h₃.1 J' w hJ').elim fun K₂ hK₂ =>
    h (hτ.stretch hK (h1 l)) (isSmooth_stretchPair (G l) hu)
      (h₁.mono (le_max_left _ _)) h5 hK₁.1.fst hK₂.1.fst (h4 hJδ hK₁.2) (h4 hJδ' hK₂.2) hv hw
        ((isGaugeBetween_stretchPair (G l)).2 hg)
          (hg2.of_measure_le_smul ENNReal.coe_ne_top h₂.1.volume_le)

/-- **Gauge fixing for near metrics.** -/
theorem exists_isGaugeBetween_stretch (hE : finrank ℝ E = 4) (hτ : IsSecondExhaustion T τ)
    (hN : (trivial T ℝ).forms.IsCurvatureBound N)
    (hN' : (trivial T ℝ).forms.forms.IsCurvatureBound N) (hu : S.pairs.IsSmooth u)
    (hb : S.plus.IsBounded fun x => (u x).snd)
    (hb' : S.plus.forms.IsBounded (S.plus.gradient fun x => (u x).snd))
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hS : PropertyP.IsSobolevPiece I T.frame univ C)
    (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) : ∃ K' δ : ℝ, 0 < δ ∧ ∀ᶠ l in 𝓝 l₀,
      ∀ v (J : S.pairs.secondJets), S.pairs.IsSecondJet J.1 v → ‖J‖ ≤ δ → ∃ g w,
        IsGaugeBetween T u v w g ∧ S.theory.fixing (G l) u w = 0 ∧
          MemLp (fun x => g x - 1) 2 T.volume ∧
          ∃ J' : S.pairs.secondJets, S.pairs.IsSecondJet J'.1 w ∧ ‖J'‖ ≤ K' * ‖J‖ := by
  obtain ⟨D, hD⟩ := S.exists_isMetricBound hN hN' hG hK h1 l₀
  obtain ⟨b, hb⟩ := hb.exists_bound
  obtain ⟨b', hb'⟩ := hb'.exists_bound
  obtain ⟨B, b0, b1, b2, b3⟩ : ∃ B : ℝ≥0, 0 < B ∧ D ≤ B ∧ C ≤ B ∧ |b| + 2 * |b'| ≤ B :=
    ⟨D + C + (|b| + 2 * |b'|).toNNReal + 1, by positivity, by
      rw [add_assoc, add_assoc]
      exact le_self_add, by
      rw [add_comm D, add_assoc, add_assoc]
      exact le_self_add, by
      push_cast
      linarith [Real.le_coe_toNNReal (|b| + 2 * |b'|), D.coe_nonneg, C.coe_nonneg]⟩
  refine ⟨2 ^ 63 * B ^ 58, (2 ^ 51 * B ^ 65)⁻¹, by positivity, hD.mono fun l hl v J hJ hδ =>
    (hl.mono b1).exists_isGaugeBetween hE hτ (hτ.stretch hK (h1 l)) hu (fun x => ?_) (hC.mono b2)
      (hS.mono subset_rfl b2) hJ hδ⟩
  simp only [orderSize_succ, orderSize_zero, ← ofReal_norm]
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (norm_nonneg _) (by positivity), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [(hb x).1, (hb' x).1, (hb' x).2, le_abs_self b, le_abs_self b']

end FurtherProofs.MonopoleKnot

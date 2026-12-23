/-
Gauge fixing near an irreducible pair, for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.TwoMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.SecondSlice

/-!
# Gauge fixing for another metric

One constant compares the pairs for two Riemannian metrics and bounds the curvature for the second
one.  With this constant each pair near an irreducible pair is carried by a gauge transformation to
a pair in the slice for the second metric.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.IsMetricBound S G C`: the constant.

## Main results

* `FurtherProofs.MonopoleKnot.isGaugeBetween_stretchPair`: gauge transformations do not depend on
  the metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isMetricBound`: near metrics.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsMetricBound.exists_isGaugeBetween`: gauge fixing.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory WithLp Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {u v w : M → PairSpace} {g : M → ℂ}

theorem stretchPair_injective (G : T.Stretch) : Function.Injective (stretchPair G) := fun u v h =>
  funext fun x => (stretchEquiv G x).injective (by rw [stretchEquiv_apply, stretchEquiv_apply, h])

/-- **Gauge transformations between two pairs** do not depend on the metric. -/
theorem isGaugeBetween_stretchPair (G : T.Stretch) :
    IsGaugeBetween (T.stretch G) (stretchPair G u) (stretchPair G v) (stretchPair G w) g ↔
      IsGaugeBetween T u v w g := by
  have h1 (a b : M → PairSpace) : stretchPair G a + stretchPair G b = stretchPair G (a + b) :=
    funext fun x => by
      rw [Pi.add_apply, ← stretchEquiv_apply, ← stretchEquiv_apply, ← stretchEquiv_apply, ← map_add]
      rfl
  have h2 : gauge (T.stretch G) g (stretchPair G u + stretchPair G v) =
      stretchPair G u + stretchPair G w ↔ gauge T g (u + v) = u + w := by
    rw [h1, h1, ← stretchPair_gauge, (stretchPair_injective G).eq_iff]
  exact ⟨fun h => ⟨h.contMDiff, h.norm_eq_one, h2.1 h.gauge_eq⟩,
    fun h => ⟨h.contMDiff, h.norm_eq_one, h2.2 h.gauge_eq⟩⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {S : SpincBundle T} {G : T.Stretch} {C D : ℝ≥0}

/-- A larger constant. -/
theorem HasPhaseGap.mono {φ : M → ℍ[ℝ]} {C' : ℝ≥0} (h : HasPhaseGap T φ C) (hC : C ≤ C') :
    HasPhaseGap T φ C' := by
  have hC' : (C : ℝ) ≤ C' := NNReal.coe_le_coe.2 hC
  exact ⟨h.aestronglyMeasurable, h.nonneg, fun x => (h.le x).trans hC', IsGapped.norm_le h,
    fun J => (h.eLpNorm_le J).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hC) _),
    fun J => (h.sq_norm_le J).trans (mul_le_mul_of_nonneg_right hC' (add_nonneg (sq_nonneg _)
      (integral_nonneg fun x => by positivity)))⟩

/-- The constant `C` bounds the curvature for the metric `G`, and compares the derivatives of
functions and pairs for this metric and the given one. -/
structure SpincBundle.IsMetricBound (S : SpincBundle T) (G : T.Stretch) (C : ℝ≥0) : Prop where
  isCurvatureBound : (trivial (T.stretch G) ℝ).forms.IsCurvatureBound C
  isCurvatureBound_forms : (trivial (T.stretch G) ℝ).forms.forms.IsCurvatureBound C
  isJetField : IsJetField (trivial T ℝ) (trivial (T.stretch G) ℝ)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) C
  isJetField_symm : IsJetField (trivial (T.stretch G) ℝ) (trivial T ℝ)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) C
  orderSize_le_and_le {u : M → PairSpace} (hu : S.pairs.IsSmooth u) (x : M) :
    (S.stretch G).pairs.orderSize 2 (stretchPair G u) x ≤ C * S.pairs.orderSize 2 u x ∧
      S.pairs.orderSize 2 u x ≤ C * (S.stretch G).pairs.orderSize 2 (stretchPair G u) x

namespace SpincBundle

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Near metrics** are compared with one constant. -/
theorem exists_isMetricBound (S : SpincBundle T) {N : ℝ}
    (hN : (trivial T ℝ).forms.IsCurvatureBound N)
    (hN' : (trivial T ℝ).forms.forms.IsCurvatureBound N) {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {K : Set M} (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) :
    ∃ C, ∀ᶠ l in 𝓝 l₀, S.IsMetricBound (G l) C := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hY := (isFamilyEquiv_trivial (V := ℝ) h1).forms hG h1
  obtain ⟨N₁, hN₁⟩ := hY.exists_isCurvatureBound hG hK l₀ hN
  obtain ⟨N₂, hN₂⟩ := (hY.forms hG h1).exists_isCurvatureBound hG hK l₀ hN'
  obtain ⟨B, hB⟩ := (isFamilyEquiv_trivial (V := ℝ) h1).exists_isJetField hG hK h1 l₀
  obtain ⟨C, hC⟩ := (S.isFamilyEquiv_pairs hG h1).exists_isSecondJetField hG hK h1 l₀
  obtain ⟨D, d1, d2, d3, d4⟩ : ∃ D : ℝ≥0, N₁ ≤ D ∧ N₂ ≤ D ∧ B ≤ D ∧ 4 * C ≤ D :=
    ⟨max (max N₁.toNNReal N₂.toNNReal) (max B (4 * C)), by simp⟩
  refine ⟨D, (hN₁.and (hN₂.and (hB.and hC))).mono fun l ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁.mono d1, h₂.mono d2,
    h₃.1.mono d3, h₃.2.mono d3, fun {u} hu x => ⟨?_, ?_⟩⟩⟩
  · have h5 := h₄.1.orderSize_le hu x
    simp only [ContinuousLinearEquiv.coe_coe, stretchEquiv_apply] at h5
    exact h5.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 d4) _)
  · have h5 := h₄.2.orderSize_le (isSmooth_stretchPair (G l) hu) x
    simp only [ContinuousLinearEquiv.coe_coe, ← stretchEquiv_apply,
      ContinuousLinearEquiv.symm_apply_apply] at h5
    exact h5.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 d4) _)

namespace IsMetricBound

variable {τ : M → ℝ}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem mono (h : S.IsMetricBound G C) (hC : C ≤ D) : S.IsMetricBound G D where
  isCurvatureBound := h.isCurvatureBound.mono (NNReal.coe_le_coe.2 hC)
  isCurvatureBound_forms := h.isCurvatureBound_forms.mono (NNReal.coe_le_coe.2 hC)
  isJetField := h.isJetField.mono hC
  isJetField_symm := h.isJetField_symm.mono hC
  orderSize_le_and_le hu x := (h.orderSize_le_and_le hu x).imp
    (·.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hC) _))
    (·.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hC) _))

/-- **Gauge fixing for another metric.** -/
theorem exists_isGaugeBetween (h : S.IsMetricBound G C) (hE : finrank ℝ E = 4)
    (hτ : IsSecondExhaustion T τ) (hτ' : IsSecondExhaustion (T.stretch G) τ)
    (hu : S.pairs.IsSmooth u) (hb : ∀ x, S.plus.orderSize 2 (fun y => (u y).snd) x ≤ C)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hS : PropertyP.IsSobolevPiece I T.frame univ C)
    {J : S.pairs.secondJets} (hJ : S.pairs.IsSecondJet J.1 v)
    (hδ : ‖J‖ ≤ (2 ^ 51 * (C : ℝ) ^ 65)⁻¹) :
    ∃ g w, IsGaugeBetween T u v w g ∧ S.theory.fixing G u w = 0 ∧
      MemLp (fun x => g x - 1) 2 T.volume ∧ ∃ J' : S.pairs.secondJets,
        S.pairs.IsSecondJet J'.1 w ∧ ‖J'‖ ≤ 2 ^ 63 * (C : ℝ) ^ 58 * ‖J‖ := by
  have hC1 : 1 ≤ C := h.isJetField.one_le
  have hC1' : (1 : ℝ) ≤ C := NNReal.one_le_coe.2 hC1
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hle {k : ℕ} (hk : k ≤ 9) : C ^ k ≤ 32 * C ^ 9 :=
    (pow_le_pow_right₀ hC1 hk).trans (le_mul_of_one_le_left zero_le (by norm_num))
  have hle' : (C : ℝ) ≤ (32 * C ^ 9 : ℝ≥0) :=
    NNReal.coe_le_coe.2 ((pow_one C).symm.trans_le (hle (by norm_num)))
  have hD : 1 + ((32 * C ^ 9 : ℝ≥0) : ℝ) ≤ 2 ^ 6 * C ^ 9 := by
    push_cast
    linarith [one_le_pow₀ hC1' (n := 9)]
  have h1 : HasPhaseGap (T.stretch G) (fun x => (u x).snd) (32 * C ^ 9) :=
    (hC.of_isJetField h.isJetField h.isJetField_symm).mono (by
      calc 16 * C ^ 8 * (1 + C) ≤ 16 * C ^ 8 * (C + C) := by gcongr
        _ = 32 * C ^ 9 := by ring)
  have h2 : PropertyP.IsSobolevPiece I (T.stretch G).frame univ (32 * C ^ 9) :=
    (hS.of_isJetField h.isJetField h.isJetField_symm).mono subset_rfl
      ((by ring : C * (C * (C * C ^ 2) ^ 2) = C ^ 8).trans_le (hle (by norm_num)))
  -- the derivatives of the spinor
  have hu2 := (isSmooth_prod.1 hu).2
  have hφ : S.pairs.IsSmooth fun y => toLp 2 (0, (u y).snd) := isSmooth_prod.2 ⟨isSmooth_zero, hu2⟩
  have h3 (x : M) : (S.stretch G).plus.orderSize 2 (fun y => (u y).snd) x ≤ (32 * C ^ 9 : ℝ≥0) := by
    refine (orderSize_snd_le 2 x (isSmooth_stretchPair G hφ)).trans
      ((h.orderSize_le_and_le hφ x).1.trans ((mul_le_mul_right
        ((orderSize_inr_le 2 x hu2).trans (hb x)) _).trans ?_))
    rw [← ENNReal.coe_mul, ← sq]
    exact ENNReal.coe_le_coe.2 (hle (by norm_num))
  -- the pair for the new metric
  have hv := hJ.fst.isSmooth
  obtain ⟨J₁, hJ₁, hJJ₁⟩ := hJ.exists_isSecondJet hτ' (isSmooth_stretchPair G hv)
    h.isJetField.volume_le hC1 fun x => (h.orderSize_le_and_le hv x).1
  have h4 : 32 * (1 + ((32 * C ^ 9 : ℝ≥0) : ℝ)) ^ 7 * ‖J₁‖ ≤ 1 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq
      (mul_inv_cancel₀ (a := 2 ^ 51 * (C : ℝ) ^ 65) (by positivity)))
    calc _ ≤ 32 * (2 ^ 6 * (C : ℝ) ^ 9) ^ 7 * (12 * (C * C) * ‖J‖) := by gcongr
      _ = 384 * 2 ^ 42 * (C ^ 65 * ‖J‖) := by ring
      _ ≤ 2 ^ 51 * (C ^ 65 * ‖J‖) := by gcongr; norm_num
      _ = _ := by ring
  obtain ⟨g, w', hg, hw', hg1, J₂, hJ₂, hJJ₂⟩ := exists_isGaugeBetween_second hE hτ'
    (h.isCurvatureBound.mono hle') (h.isCurvatureBound_forms.mono hle') (isSmooth_stretchPair G hu)
    (fun x => NNReal.coe_le_coe.2 (enorm_le_coe.1 ((le_self_add.trans le_add_self).trans (h3 x))))
    (fun x => NNReal.coe_le_coe.2 (enorm_le_coe.1 ((le_add_self.trans le_add_self).trans (h3 x))))
    h1 h2 hJ₁ h4
  obtain ⟨w, rfl⟩ : ∃ w, stretchPair G w = w' :=
    ⟨fun x => (stretchEquiv G x).symm (w' x), funext fun x => by
      rw [← stretchEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]⟩
  have hw : S.pairs.IsSmooth w := by
    obtain ⟨h5, h6⟩ := isSmooth_prod.1 hJ₂.fst.isSmooth
    exact isSmooth_prod.2 ⟨((trivial T ℝ).isSmooth_components G).1 h5, h6⟩
  obtain ⟨J₃, hJ₃, hJJ₃⟩ := hJ₂.exists_isSecondJet hτ hw h.isJetField_symm.volume_le hC1
    fun x => (h.orderSize_le_and_le hw x).2
  refine ⟨g, w, (isGaugeBetween_stretchPair G).1 hg, hw',
    hg1.of_measure_le_smul ENNReal.coe_ne_top h.isJetField_symm.volume_le, J₃, hJ₃, hJJ₃.trans ?_⟩
  calc _ ≤ 12 * (C * C) * (2 ^ 19 * (2 ^ 6 * (C : ℝ) ^ 9) ^ 6 * (12 * (C * C) * ‖J‖)) := by
        gcongr
        refine hJJ₂.trans ?_
        gcongr
    _ = 144 * 2 ^ 55 * (C ^ 58 * ‖J‖) := by ring
    _ ≤ 2 ^ 63 * (C ^ 58 * ‖J‖) := by gcongr; norm_num
    _ = _ := by ring

end IsMetricBound

end SpincBundle

end FurtherProofs.MonopoleKnot

/-
Approximate solutions near a connection over an orbifold are close to it at all points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Close
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Inequality
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Nearby

/-!
# Approximate solutions are uniformly close

Let two connections over an orbifold with cylindrical ends be approximate solutions of a perturbed
equation of anti-self-duality, and let their difference be small in `L²` and in `L⁴`.  If the
self-dual curvature of the first is bounded, up to a small multiple of its curvature, then a
transform of it is close to the second at all points.

## Main results

* `FurtherProofs.Orbifold.Perturbation.exists_forall_isClose`: orbifolds with cylindrical ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace norm_le_sum_norm selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (sliceRadius sliceRadius_pos toForm valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The change of the length of the curvature. -/
private theorem abs_sqrt_energyDensity_sub_le {A a : M → FormSpace} {x : M}
    (hA : F.forms.IsDiffAt A x) (ha : F.forms.IsDiffAt a x) :
    |√(F.energyDensity (A + a) x) - √(F.energyDensity A x)| ≤
      8 * ∑ i, ‖F.forms.deriv i a x‖ + 64 * (‖A x‖ * ‖a x‖) + 32 * ‖a x‖ ^ 2 := by
  set Ω : (M → FormSpace) → PiLp 2 fun _ : Fin 4 × Fin 4 => ℍ[ℝ] := fun C =>
    WithLp.toLp 2 fun p => F.curvature C p.1 p.2 x
  have h1 (C : M → FormSpace) : ‖Ω C‖ = √2 * √(F.energyDensity C x) := by
    rw [← Real.sqrt_mul zero_le_two, F.two_mul_energyDensity, PiLp.norm_eq_of_L2,
      Fintype.sum_prod_type]
  have h2 (p : Fin 4 × Fin 4) : ‖(Ω (A + a) - Ω A) p‖ ≤ ‖F.forms.deriv p.1 a x‖ +
      ‖F.forms.deriv p.2 a x‖ + (4 * (‖A x‖ * ‖a x‖) + 2 * ‖a x‖ ^ 2) := by
    have h3 : (Ω (A + a) - Ω A) p = F.forms.deriv p.1 a x p.2 - F.forms.deriv p.2 a x p.1 +
        ⁅A x p.1, a x p.2⁆ - ⁅A x p.2, a x p.1⁆ + ⁅a x p.1, a x p.2⁆ :=
      sub_eq_of_eq_add' ((QuaternionBundle.curvature_add hA ha p.1 p.2).trans (add_assoc _ _ _))
    have h4 (b c : FormSpace) (i j : Fin 4) : ‖⁅b i, c j⁆‖ ≤ 2 * (‖b‖ * ‖c‖) :=
      (PropertyP.Local.norm_lie_le _ _).trans (by gcongr <;> exact PiLp.norm_apply_le _ _)
    rw [h3]
    refine (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le
      (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)) (h4 _ _ _ _)) (h4 _ _ _ _))
        (h4 _ _ _ _)).trans_eq ?_
    ring
  have h3 : ‖Ω (A + a) - Ω A‖ ≤
      8 * ∑ i, ‖F.forms.deriv i a x‖ + 64 * (‖A x‖ * ‖a x‖) + 32 * ‖a x‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2]
    refine (Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩).trans
        ((Finset.sum_le_sum fun p _ => h2 p).trans_eq ?_)
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have h4 := (abs_norm_sub_norm_le (Ω (A + a)) (Ω A)).trans h3
  rw [h1, h1, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h4
  exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.2 one_le_two)).trans h4

omit [TopologicalSpace M] in
/-- The length of self-dual forms. -/
private theorem norm_selfDualForm_le {Φ : Fin 3 → M → ℍ[ℝ]} {x : M} {L : ℝ}
    (h : ∀ i, ‖Φ i x‖ ≤ L) : ‖selfDualForm Φ x‖ ≤ 3 * L := by
  refine (norm_le_sum_norm _).trans ?_
  rw [Fin.sum_univ_succ]
  refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
  simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

namespace Perturbation

/-- Approximate solutions near an approximate solution `B` have transforms whose difference from `B`
is small and solves an elliptic inequality. -/
private theorem exists_forall_gauge (P : Perturbation F) (hE : finrank ℝ E = 4)
    {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : T.IsExhaustion τ) (K : ℝ≥0)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ A B, F.IsConnection A → F.IsConnection B → P.IsSliceBound B K →
      eLpNorm (P.equation A) 2 T.volume ≤ ε → eLpNorm (P.equation B) 2 T.volume ≤ ε →
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (A - B) p T.volume ≤ ε) →
      ∃ v ∈ F.gaugeGroup, ∃ w, F.forms.IsSmooth w ∧ F.gaugeTransform v A = B + w ∧
        (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm w p T.volume ≤ η) ∧
        ∀ x Λ ν, 0 ≤ ν → ν ≤ 1 → (∀ i, ‖F.selfDualCurvature A i x‖ ≤
            Λ + ν * |√(F.energyDensity A x) - √(F.energyDensity B x)|) →
          ‖∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w x)‖ ≤
            (227 * K + 98 + 3 * |Λ|) * (1 + ‖w x‖ + ‖w x‖ ^ 2) +
              24 * ν * ∑ i, ‖F.forms.deriv i w x‖ := by
  refine ⟨sliceRadius K (η / (K + 1)), sliceRadius_pos K (by positivity),
    fun A B hA hB hK hPA hPB hAB => ?_⟩
  obtain ⟨J, w, hJ, hw, ⟨u, hu, huA⟩, hc⟩ := hK.exists_isGaugeEquivalent hE hχ hτ hB hA
    (η := η / (K + 1)) (by positivity) hPB hPA (hAB 2 (by simp)) (hAB 4 (by simp))
  have hwc := QuaternionBundle.isConnection_toForm hw.isSmooth
  have hη1 : η / (K + 1) ≤ η := div_le_self η.2 (le_add_of_nonneg_left K.2)
  refine ⟨u, hu, _, hwc.1, huA, fun p hp => ?_, fun x Λ ν hν hν' hΛ => ?_⟩
  · have h1 : eLpNorm (fun y => toForm (w y)) p T.volume ≤ eLpNorm w p T.volume :=
      eLpNorm_mono fun y => (toForm.norm_map _).le
    refine h1.trans ?_
    obtain rfl | rfl : p = 2 ∨ p = 4 := by simpa using hp
    · calc eLpNorm w 2 T.volume = ‖J.1.fst‖ₑ :=
            (eLpNorm_congr_ae hw.fst_ae_eq.symm).trans (Lp.enorm_def _).symm
        _ ≤ ‖J‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1)
        _ ≤ η := by
            rw [enorm_eq_nnnorm]
            exact ENNReal.coe_le_coe.2 (hJ.trans hη1)
    · calc eLpNorm w 4 T.volume
          = eLpNorm (F.imaginaryForms.jetValue J) 4 T.volume := (eLpNorm_congr_ae hw.fst_ae_eq).symm
        _ ≤ K * ‖J‖ₑ := hK.isEmbedded J
        _ ≤ (K * (η / (K + 1)) : ℝ≥0) := by
            rw [ENNReal.coe_mul, enorm_eq_nnnorm]
            gcongr
            exact hJ
        _ ≤ η := ENNReal.coe_le_coe.2 (by
            rw [mul_div_assoc', mul_comm]
            exact (div_le_iff₀ (by positivity)).2 (mul_le_mul_of_nonneg_left le_self_add η.2))
  · set a : M → FormSpace := fun y => toForm (w y)
    have hu0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x
    have h1 := abs_sqrt_energyDensity_sub_le (hB.1.isDiffAt x) (hwc.1.isDiffAt x)
    have h2 : F.energyDensity (B + a) x = F.energyDensity A x := by
      rw [← QuaternionBundle.energyDensity_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x) hu0]
      exact congrArg (fun C => F.energyDensity C x) huA.symm
    rw [h2] at h1
    have h3 (i : Fin 3) : ‖F.selfDualCurvature (B + a) i x‖ ≤
        Λ + ν * |√(F.energyDensity A x) - √(F.energyDensity B x)| := by
      rw [← huA, QuaternionBundle.selfDualCurvature_gaugeTransform (hA.1.isDiffAt x)
        (hu.1.isSmoothAt x) hu0]
      simpa [hu.2 x] using hΛ i
    refine (QuaternionBundle.norm_sum_valueSymbol_le hB hwc ((F.isCoclosed_iff hB hwc).1 hc x)
      (hK.norm_le x) (norm_sub_le_of_le (norm_selfDualForm_le h3)
        (norm_selfDualForm_le fun i => hK.curvature_le i x))).trans ?_
    have h4 : ν * |√(F.energyDensity A x) - √(F.energyDensity B x)| ≤
        8 * (ν * ∑ i, ‖F.forms.deriv i a x‖) + (64 * (K * ‖a x‖) + 32 * ‖a x‖ ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (h1.trans_eq (add_assoc _ _ _)) hν).trans ?_
      rw [mul_add, mul_left_comm]
      refine add_le_add le_rfl ((mul_le_of_le_one_left (by positivity) hν').trans ?_)
      gcongr
      exact hK.norm_le x
    have h5 := norm_nonneg (a x)
    nlinarith [mul_nonneg K.coe_nonneg h5, mul_nonneg K.coe_nonneg (sq_nonneg ‖a x‖),
      mul_nonneg (abs_nonneg Λ) h5, mul_nonneg (abs_nonneg Λ) (sq_nonneg ‖a x‖), le_abs_self Λ,
      K.coe_nonneg]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J} {F' : ∀ k, MetricBundle (Φ k).frame ℍ[ℝ]}

/-- **Approximate solutions near an approximate solution** `B` on an orbifold with cylindrical ends
have transforms which are close to `B` at all points, if their self-dual curvature is bounded up to
a small multiple of the difference of the curvatures. -/
theorem exists_forall_isClose (P : Perturbation F) (hE : finrank ℝ E = 4) {χ : ℕ → M → ℝ}
    (hχ : T.IsSlowCutoff χ) (h : IsEndSystem τ Φ)
    (hF : ∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Φ k).map) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ (K : ℝ≥0) (Λ : ℝ) {δ : ℝ≥0∞}, 0 < δ → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ A B,
      F.IsConnection A → F.IsConnection B → P.IsSliceBound B K →
      eLpNorm (P.equation A) 2 T.volume ≤ ε → eLpNorm (P.equation B) 2 T.volume ≤ ε →
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (A - B) p T.volume ≤ ε) →
      (∀ x i, ‖F.selfDualCurvature A i x‖ ≤
        Λ + ν * |√(F.energyDensity A x) - √(F.energyDensity B x)|) →
      ∃ v ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform v A) B δ := by
  obtain ⟨ν, hν, hsup⟩ := h.exists_norm_le_of_gradient hF
  refine ⟨min 1 (ν / 24), by positivity, fun K Λ δ hδ => ?_⟩
  obtain ⟨η, hη, hηδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  rw [ENNReal.coe_pos] at hη
  obtain ⟨η', hη', hsup⟩ := hsup (227 * K + 98 + 3 * |Λ|) η (by positivity) (NNReal.coe_pos.2 hη)
  obtain ⟨ε, hε, h⟩ := P.exists_forall_gauge hE hχ h.isExhaustion K (lt_min hη hη')
  refine ⟨ε, hε, fun A B hA hB hK hPA hPB hAB hΛ => ?_⟩
  obtain ⟨v, hv, w, hw, hvA, hw4, hwΛ⟩ := h A B hA hB hK hPA hPB hAB
  have h1 := hsup w hw (fun y => (hwΛ y Λ _ (by positivity) (min_le_left _ _) (hΛ y)).trans ?_)
    ((hw4 4 (by simp)).trans (ENNReal.coe_le_coe.2 (min_le_right _ _)))
  · refine ⟨v, hv, ⟨η, fun x => ?_⟩, fun p hp => ?_, fun x _ => ?_⟩
    · rw [hvA, Pi.add_apply, add_sub_cancel_left]
      exact h1 x
    · simp only [hvA, Pi.add_apply, add_sub_cancel_left]
      exact (hw4 p hp).trans ((ENNReal.coe_le_coe.2 (min_le_left _ _)).trans hηδ.le)
    · rw [hvA, Pi.add_apply, add_sub_cancel_left]
      exact (enorm_le_coe.2 (h1 x)).trans hηδ.le
  · gcongr
    linarith [min_le_right 1 (ν / 24)]

end Perturbation

end FurtherProofs.Orbifold

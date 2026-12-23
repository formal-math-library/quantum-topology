/-
The bound of the energy of monopoles on four-manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.EndEnergy

/-!
# The energy on a four-manifold with ends

The energy of a monopole inside a four-manifold with ends and the squares of the gradients of the
functionals on the ends are bounded by the functionals of the slices far out.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_energy_le_until`: up to given times on the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_energy_le`: on all of the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {δ R : ℝ}
  (hδ : 0 < δ) (h1 : ∀ s ≤ δ, η s = 1) (h0 : ∀ s, R ≤ s → η s = 0) (hη' : ∀ s, 0 ≤ η s)
  (hη'' : ∀ s, η s ≤ 1)
include h hη hδ h1 h0 hη' hη''

/-- **The energy up to given times.** -/
theorem exists_energy_le_until {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ A > 0, ∃ C, ∀ (v : M → PairSpace) (b : κ → ℝ), S.pairs.IsSmooth v → (∀ k, R < b k) →
      (∀ k t y, (Φ k).sign * t ∈ Icc δ (b k) →
        S.equation v ((Φ k).map (t, y)) + (Φ k).term 1 v ((Φ k).map (t, y)) = 0) →
      ∫ x in {x | τ x ≤ R}, ‖(v x).snd‖ ^ 4 ∂T.volume ≤ B →
      ∫ x, η (τ x) * S.energyDensity (fun x => (v x).fst) x ∂T.volume ≤
        c * (B + 2 * ∫ x, η (τ x) * S.chargeDensity (fun x => (v x).fst) x ∂T.volume) →
      ∫ x, η (τ x) * S.energyDensity (fun x => (v x).fst) x ∂T.volume +
          ∑ k, ∫ s in 0..b k, (1 - η s) * fieldInner (Φ k).datum.frame
            ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s)) ≤
        A * (C - ∑ k, (Φ k).sign *
          (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * b k))) := by
  set ε := min (1 / (4 * c)) (1 / 2)
  have hε : 0 < ε := by positivity
  choose C hC using fun k => exists_abs_integral_sub_le h hδ hη h1 h0 hη' hη'' k hε B
  obtain ⟨c₀, hc₀⟩ := exists_integral_chargeDensity_eq h hη hδ h1 h0
  refine ⟨2 * max (2 * c) 1, by positivity, B / 2 + c₀ + ∑ k, C k, fun v b hv hb he hB hP => ?_⟩
  set D : M → ℝ := fun x => η (τ x) * S.energyDensity (fun x => (v x).fst) x with hD
  set G : κ → ℝ := fun k => ∫ s in 0..b k, (1 - η s) * fieldInner (Φ k).datum.frame
    ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s))
  set F : κ → ℝ := fun k =>
    ∫ s, deriv η s * (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * s))
  set L : κ → ℝ := fun k => ∫ s, deriv η s * chernSimonsDirac (Φ k).datum.isLocalFrameOn
    (Φ k).datum.field (((Φ k).slice v ((Φ k).sign * s)).1, 0)
  set f : κ → ℝ := fun k => (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * b k))
  have hG (k : κ) : G k = -((Φ k).sign * (f k + F k)) :=
    End.integral_gradient hδ hv (he k) hη h1 h0 (hb k)
  have hδR : δ < R := by
    by_contra h
    have h2 := h1 R (not_lt.1 h)
    rw [h0 R le_rfl] at h2
    exact zero_ne_one h2
  have hG0 : 0 ≤ ∑ k, G k := Finset.sum_nonneg fun k _ =>
    intervalIntegral.integral_nonneg (by linarith [hb k]) fun s _ =>
      mul_nonneg (sub_nonneg.2 (hη'' s)) (fieldInner_self_nonneg _ _)
  have hD0 (x : M) : 0 ≤ D x := mul_nonneg (hη' _) (Finset.sum_nonneg fun i _ => by positivity)
  have hDi : Integrable D T.volume :=
    ((hη.continuous.comp h.contMDiff.continuous).mul (continuous_energyDensity
      (MetricBundle.isSmooth_prod.1 hv).1)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (h.isCompact_le R) fun x hx => by
          rw [Pi.mul_apply, Function.comp_apply, h0 _ (not_le.1 hx).le, zero_mul])
  have hPk : ∑ k, ∫ x in (Φ k).map.target, D x ∂T.volume ≤ ∫ x, D x ∂T.volume := by
    rw [← integral_iUnion_fintype (fun k => (Φ k).map.open_target.measurableSet) h.disjoint
      fun k => hDi.integrableOn]
    exact setIntegral_le_integral hDi (ae_of_all _ hD0)
  set P := ∫ x, D x ∂T.volume
  have hP0 : 0 ≤ P := integral_nonneg hD0
  have h2 : |∑ k, (Φ k).sign * (F k - L k)| ≤ ε * (P + ∑ k, G k) + ∑ k, C k :=
    calc |∑ k, (Φ k).sign * (F k - L k)| ≤ ∑ k, |(Φ k).sign * (F k - L k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, (ε * (∫ x in (Φ k).map.target, D x ∂T.volume + G k) + C k) :=
          Finset.sum_le_sum fun k _ => by
            have h3 : |(Φ k).sign| = 1 := (Φ k).toMetricEnd.abs_sign
            rw [abs_mul, h3, one_mul]
            exact hC k v (b k) hv (hb k) (he k) hB
      _ = ε * (∑ k, ∫ x in (Φ k).map.target, D x ∂T.volume + ∑ k, G k) + ∑ k, C k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have h3 : ∑ k, (Φ k).sign * L k =
      -(∑ k, G k) - ∑ k, (Φ k).sign * f k - ∑ k, (Φ k).sign * (F k - L k) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hG]; ring
  rw [hc₀ v hv, h3] at hP
  set X := B / 2 + c₀ + ∑ k, C k - ∑ k, (Φ k).sign * f k with hX
  have h4 : 2 * c * (ε * P) ≤ P / 2 := by
    have h5 := mul_le_mul_of_nonneg_left (min_le_left (1 / (4 * c)) (1 / 2))
      (mul_nonneg (by positivity : 0 ≤ 2 * c) hP0)
    have h6 : 2 * c * P * (1 / (4 * c)) = P / 2 := by field_simp; ring
    linarith
  have h5 : 2 * c * (ε * ∑ k, G k) ≤ c * ∑ k, G k := by
    have h5 := mul_le_mul_of_nonneg_left (min_le_right (1 / (4 * c)) (1 / 2))
      (mul_nonneg hc.le hG0)
    linarith
  have h6 : P / (2 * c) + ∑ k, G k ≤ 2 * X := by
    have h7 : c * -∑ k, (Φ k).sign * (F k - L k) ≤ c * (ε * (P + ∑ k, G k) + ∑ k, C k) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h2) hc.le
    have h8 : P / 2 + c * ∑ k, G k ≤ c * (2 * X) := by
      rw [hX]
      linarith
    have h9 : c * (P / (2 * c) + ∑ k, G k) = P / 2 + c * ∑ k, G k := by field_simp
    exact le_of_mul_le_mul_left (h9.trans_le h8) hc
  have h7 : P = 2 * c * (P / (2 * c)) := by field_simp
  have h8 : 0 ≤ P / (2 * c) := div_nonneg hP0 (by positivity)
  calc P + ∑ k, G k ≤ max (2 * c) 1 * (P / (2 * c)) + max (2 * c) 1 * ∑ k, G k :=
        add_le_add (h7.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) h8))
          (le_mul_of_one_le_left hG0 (le_max_right _ _))
    _ = max (2 * c) 1 * (P / (2 * c) + ∑ k, G k) := by ring
    _ ≤ max (2 * c) 1 * (2 * X) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- **The energy of a monopole on a four-manifold with ends.** -/
theorem exists_energy_le {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ A C, ∀ (v : M → PairSpace) (ℓ : κ → ℝ), S.pairs.IsSmooth v →
      (∀ k t y, δ ≤ (Φ k).sign * t →
        S.equation v ((Φ k).map (t, y)) + (Φ k).term 1 v ((Φ k).map (t, y)) = 0) →
      ∫ x in {x | τ x ≤ R}, ‖(v x).snd‖ ^ 4 ∂T.volume ≤ B →
      ∫ x, η (τ x) * S.energyDensity (fun x => (v x).fst) x ∂T.volume ≤
        c * (B + 2 * ∫ x, η (τ x) * S.chargeDensity (fun x => (v x).fst) x ∂T.volume) →
      (∀ k, Tendsto (fun s => (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * s))) atTop
        (𝓝 (ℓ k))) →
      ∫ x, η (τ x) * S.energyDensity (fun x => (v x).fst) x ∂T.volume +
          ∑ k, ∫ s in Ioi 0, (1 - η s) * fieldInner (Φ k).datum.frame
            ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s)) ≤
        A * (C - ∑ k, (Φ k).sign * ℓ k) := by
  obtain ⟨A, -, C, hA⟩ := exists_energy_le_until h hη hδ h1 h0 hη' hη'' hc B
  refine ⟨A, C, fun v ℓ hv he hB hP hℓ => ?_⟩
  have h2 (k : κ) : Tendsto (fun b => ∫ s in 0..b, (1 - η s) * fieldInner (Φ k).datum.frame
        ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s))) atTop
      (𝓝 (∫ s in Ioi 0, (1 - η s) * fieldInner (Φ k).datum.frame
        ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s)))) := by
    refine intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_Ioi_of_intervalIntegral_norm_tendsto (-((Φ k).sign * (ℓ k +
        ∫ s, deriv η s * (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * s))))) 0 (fun b =>
          (End.continuous_gradient hδ hv hη h1).integrableOn_Ioc) tendsto_id ?_) tendsto_id
    refine (((hℓ k).add_const _).const_mul _).neg.congr' ?_
    filter_upwards [eventually_gt_atTop R] with b hb
    rw [← End.integral_gradient hδ hv (fun t y ht => he k t y ht.1) hη h1 h0 hb]
    exact intervalIntegral.integral_congr fun s _ => (Real.norm_of_nonneg (mul_nonneg
      (sub_nonneg.2 (hη'' s)) (fieldInner_self_nonneg _ _))).symm
  refine le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun k _ => h2 k).const_add _)
    (((tendsto_finsetSum _ fun k _ => (hℓ k).const_mul _).const_sub C).const_mul A) ?_
  filter_upwards [eventually_gt_atTop R] with b hb
  exact hA v (fun _ => b) hv (fun _ => hb) (fun k t y ht => he k t y ht.1) hB hP

end FurtherProofs.MonopoleKnot.SpincBundle

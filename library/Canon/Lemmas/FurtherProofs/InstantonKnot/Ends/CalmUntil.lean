/-
Solutions on a four-manifold which have little energy on the ends up to given times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.EndCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NearOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.QuietUnion
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Sweep

/-!
# Calm pieces of the ends

A connection on a four-manifold with cylindrical ends solves the equations of the ends up to given
times, which may be infinite, and has little energy there.  Let it be near a solution with little
energy on the ends on a large piece of the manifold.  Then it is near this solution up to the given
times.  So solutions on manifolds with longer and longer necks converge up to the middle of the
necks if they lose no energy there.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCalmUntil W A k a b e`: on the end `k` the
  connection `A` solves the equation between the times `a` and `b`, with energy at most `e`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isQuiet_until`: the distance.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- On the end `k` the connection `A` solves the equation between the times `a` and `b`, with energy
at most `e`. -/
structure IsCalmUntil (A : M → FormSpace) (k : κ) (a : ℝ) (b : EReal) (e : ℝ≥0∞) : Prop where
  selfDualCurvature_add (t : ℝ) (y : (N k).Slice) (i : Fin 3) : a < ε k * t →
    ((ε k * t : ℝ) : EReal) ≤ b → F.selfDualCurvature A i ((W.endAt k).map (t, y)) +
      (N k).term.toFun ((W.toEnd k).slice A t) y i = 0
  lintegral_le : ∫⁻ x in W.piece k {t | a < t ∧ (t : EReal) ≤ b},
    F.endDensity W.time A x ∂T.volume ≤ e

variable {W} {A : M → FormSpace} {k : κ} {a a' : ℝ} {b b' : EReal} {e e' : ℝ≥0∞}

theorem IsCalmUntil.mono (h : W.IsCalmUntil A k a b e) (ha : a ≤ a') (hb : b' ≤ b) (he : e ≤ e') :
    W.IsCalmUntil A k a' b' e' where
  selfDualCurvature_add t y i ht ht' :=
    h.selfDualCurvature_add t y i (ha.trans_lt ht) (ht'.trans hb)
  lintegral_le := by
    refine (lintegral_mono_set ?_).trans (h.lintegral_le.trans he)
    exact fun x hx => ⟨hx.1, ha.trans_lt hx.2.1, hx.2.2.trans hb⟩

variable [J.Boundaryless] [BoundarylessManifold I M]

/-- A calm connection on the cylinder. -/
private theorem IsCalmUntil.exists_isSolutionOn {ε' : ℝ} (hε' : 0 ≤ ε')
    (h : W.IsCalmUntil A k a b (ENNReal.ofReal ε')) (hA : F.IsConnection A) (ha : 0 ≤ a) :
    ∃ D, (N k).term.IsSolutionOn {t | a + 1 ≤ ε k * t ∧ ((ε k * t : ℝ) : EReal) ≤ b} D ∧
      (∀ p : ℝ × (N k).Slice, a + 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) ∧
      ∀ t : ℝ, a + 1 ≤ t → ((t + 1 : ℝ) : EReal) ≤ b →
        ∫ s in t..(t + 1), (N k).bundle.sliceEnergy D (ε k * s) ≤ ε' := by
  obtain ⟨D, hD, hDA⟩ := (W.toEnd k).exists_isSolutionOn hA (r := a + 1) (by linarith)
    (s := {t | a + 1 ≤ ε k * t ∧ ((ε k * t : ℝ) : EReal) ≤ b}) (fun t ht => ht.1)
    fun t ht y i => h.selfDualCurvature_add t y i ((lt_add_one a).trans_le ht.1) ht.2
  refine ⟨D, hD, hDA, fun t hat htb => ?_⟩
  have h1 : |∫ s in (ε k * t)..(ε k * (t + 1)), (N k).bundle.sliceEnergy D s| =
      ∫ s in t..(t + 1), (N k).bundle.sliceEnergy D (ε k * s) := by
    have h2 : 0 ≤ ∫ s in t..(t + 1), (N k).bundle.sliceEnergy D (ε k * s) :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ => sliceEnergy_nonneg _ _
    rw [← intervalIntegral.mul_integral_comp_mul_left, abs_mul, abs_of_nonneg h2]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> simp [h]
  refine (ENNReal.ofReal_le_ofReal_iff hε').1 ?_
  rw [← h1, W.ofReal_abs_integral_sliceEnergy hA hD.isConnection (by linarith) (by linarith)
    fun p hp => hDA p (hat.trans hp.le)]
  refine (lintegral_mono_set ?_).trans h.lintegral_le
  exact fun x hx => ⟨hx.2, (show a < t by linarith).trans hx.1.1,
    (EReal.coe_le_coe hx.1.2).trans htb⟩

variable [ConnectedSpace (N k).Slice]

/-- Calm pieces between two times. -/
private theorem exists_norm_sub_le_of_isCalmUntil (hN : (N k).term.IsRegular) :
    ∃ e > 0, ∃ δ > 0, ∃ C > 0, ∃ r : ℝ, ∀ (A : M → FormSpace) (a b : ℝ), F.IsConnection A →
      0 ≤ a → a + r ≤ b → W.IsCalmUntil A k a b (ENNReal.ofReal e) →
        ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
          ∀ p : ℝ × (N k).Slice, ε k * p.1 ∈ Icc (a + 2) (b - 1) →
            ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
              liftForm (x.out.1 p.2)‖ ≤
                C * Real.exp (-δ * min (ε k * p.1 - (a + 1)) (b - ε k * p.1)) := by
  obtain ⟨e, he, δ, hδ, C, hC, r, h⟩ := SliceTerm.exists_norm_sub_le_of_calm hN
  refine ⟨e, he, δ, hδ, C, hC, r + 1, fun A a b hA ha hab hAb => ?_⟩
  obtain ⟨D, hD, hDA, hE⟩ := hAb.exists_isSolutionOn he.le hA ha
  have hD' : (N k).term.IsSolutionOn {t | ε k * t ∈ Ioo (a + 1) b} D :=
    hD.mono fun t ht => ⟨ht.1.le, EReal.coe_le_coe ht.2.le⟩
  obtain ⟨X, hX, g, hg, hgX⟩ := h D (ε k) (a + 1) b (W.sign_mul_self k) hD' (by linarith)
    fun t hat htb => hE t hat (EReal.coe_le_coe htb)
  set x : (N k).CriticalClass := ⟦⟨X, hX⟩⟧
  obtain ⟨v, hv, hvX⟩ : (N k).bundle.IsGaugeEquivalent X x.out.1 := Quotient.exact x.out_eq.symm
  have hv' := static_mem_gaugeGroup hv
  refine ⟨x, g * fun p => v p.2, mul_mem hg hv', fun p hp => ?_⟩
  have h3 := (hgX (ε k * p.1) ⟨by linarith [hp.1], hp.2⟩ p.2).2
  rw [← mul_assoc, W.sign_mul_self, one_mul] at h3
  rw [← gaugeTransform_apply_congr _ (hDA p (by linarith [hp.1])).eq_of_nhds,
    gaugeTransform_mul hg hv', ← hvX]
  exact (norm_gaugeTransform_static_sub hv _ _ p.1 p.2).trans_le h3

/-- Calm ends. -/
private theorem exists_norm_sub_le_of_isCalmUntil_top (hN : (N k).term.IsRegular) :
    ∃ e > 0, ∃ δ > 0, ∃ C > 0, ∃ r : ℝ, ∀ (A : M → FormSpace) (a : ℝ), F.IsConnection A →
      0 ≤ a → W.IsCalmUntil A k a ⊤ (ENNReal.ofReal e) →
        ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
          ∀ p : ℝ × (N k).Slice, a + r ≤ ε k * p.1 →
            ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
              liftForm (x.out.1 p.2)‖ ≤ C * Real.exp (-δ * (ε k * p.1 - (a + 1))) := by
  obtain ⟨e, he, δ, hδ, C, hC, r, h⟩ := SliceTerm.exists_norm_sub_le_of_calmEnd hN
  refine ⟨e, he, δ, hδ, C, hC, |r| + 1, fun A a hA ha hAb => ?_⟩
  obtain ⟨D, hD, hDA, hE⟩ := hAb.exists_isSolutionOn he.le hA ha
  have hD' : (N k).term.IsSolutionOn {t | a + 1 < ε k * t} D :=
    hD.mono fun t ht => ⟨(show a + 1 < ε k * t from ht).le, le_top⟩
  obtain ⟨x, g, hg, hgx⟩ := h D (ε k) (a + 1) (W.sign_mul_self k) hD' fun t hat => hE t hat le_top
  refine ⟨x, g, hg, fun p hp => ?_⟩
  have h3 := (hgx (ε k * p.1) (by linarith [le_abs_self r]) p.2).2
  rw [← mul_assoc, W.sign_mul_self, one_mul] at h3
  rwa [← gaugeTransform_apply_congr g (hDA p (by linarith [abs_nonneg r])).eq_of_nhds]

/-- **Calm pieces** of an end, which may be infinite, are near constant connections. -/
private theorem exists_isNearOn (hN : (N k).term.IsRegular) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∃ δ > 0, ∀ c > 0, ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ (a : ℝ) (b : EReal), 0 ≤ a →
      ((a + ℓ : ℝ) : EReal) ≤ b → ∃ s t : ℝ, ∀ A : M → FormSpace, F.IsConnection A →
        W.IsCalmUntil A k a (b + ℓ) e → ∃ x : (N k).CriticalClass,
          (N k).bundle.cylinder.IsNearOn {p | a + ℓ ≤ ε k * p.1 ∧ ((ε k * p.1 : ℝ) : EReal) ≤ b}
            (A ∘ (W.endAt k).map) (fun p => liftForm (x.out.1 p.2)) fun p =>
              c * (Real.exp (-δ * |ε k * p.1 - s|) + Real.exp (-δ * |ε k * p.1 - t|)) := by
  obtain ⟨e₁, he₁, δ₁, hδ₁, C₁, hC₁, r₁, h₁⟩ := exists_norm_sub_le_of_isCalmUntil (W := W) hN
  obtain ⟨e₂, he₂, δ₂, hδ₂, C₂, hC₂, r₂, h₂⟩ := exists_norm_sub_le_of_isCalmUntil_top (W := W) hN
  set δ := min δ₁ δ₂
  set C := max C₁ C₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨ENNReal.ofReal (min e₁ e₂), ENNReal.ofReal_pos.2 (lt_min he₁ he₂), δ / 2, half_pos hδ,
    fun c hc => ?_⟩
  obtain ⟨ℓ, hℓ, hℓr⟩ : ∃ ℓ, C * Real.exp (-(δ / 2 * ℓ)) ≤ c ∧ max 1 (max r₁ r₂) ≤ ℓ := by
    have h1 : Tendsto (fun ℓ => C * Real.exp (-(δ / 2 * ℓ))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (half_pos hδ))).const_mul C
    rw [mul_zero] at h1
    exact ((h1.eventually_le_const hc).and (eventually_ge_atTop _)).exists
  obtain ⟨hℓ1, hr₁, hr₂⟩ : 1 ≤ ℓ ∧ r₁ ≤ ℓ ∧ r₂ ≤ ℓ := by simpa only [max_le_iff] using hℓr
  have key {C' δ' m : ℝ} (hC' : C' ≤ C) (hδ' : δ ≤ δ') (hm : ℓ ≤ m) :
      C' * Real.exp (-δ' * m) ≤ c * Real.exp (-(δ / 2) * |m|) := by
    have h1 : Real.exp (-δ * m) = Real.exp (-(δ / 2 * m)) * Real.exp (-(δ / 2) * |m|) := by
      rw [← Real.exp_add, abs_of_nonneg (by linarith)]
      ring_nf
    have h2 : C' * Real.exp (-δ' * m) ≤ C * Real.exp (-δ * m) := by
      have : -δ' * m ≤ -δ * m := by nlinarith
      gcongr
    refine h2.trans ?_
    rw [h1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hℓ) (Real.exp_pos _).le
    gcongr
  refine ⟨ℓ + 1, by linarith, fun a b ha hab => ?_⟩
  induction b with
  | bot => exact absurd (le_bot_iff.1 hab) (EReal.coe_ne_bot _)
  | coe b =>
    have hab' : a + (ℓ + 1) ≤ b := EReal.coe_le_coe_iff.1 hab
    refine ⟨a + 1, b + (ℓ + 1), fun A hA h => ?_⟩
    obtain ⟨x, g, hg, hgx⟩ := h₁ A a (b + (ℓ + 1)) hA ha (by linarith)
      (h.mono le_rfl le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    refine ⟨x, g, fun p hp => ⟨⟨hg.1.isSmoothAt p, hg.2 p⟩, ?_⟩⟩
    have hp1 : a + (ℓ + 1) ≤ ε k * p.1 := hp.1
    have hp2 : ε k * p.1 ≤ b := EReal.coe_le_coe_iff.1 hp.2
    refine (hgx p ⟨by linarith, by linarith⟩).trans ?_
    beta_reduce
    rw [mul_add, abs_sub_comm _ (b + (ℓ + 1))]
    rcases min_choice (ε k * p.1 - (a + 1)) (b + (ℓ + 1) - ε k * p.1) with h4 | h4 <;> rw [h4]
    · exact (key (le_max_left _ _) (min_le_left _ _) (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (key (le_max_left _ _) (min_le_left _ _) (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
  | top =>
    refine ⟨a + 1, a + 1, fun A hA h => ?_⟩
    obtain ⟨x, g, hg, hgx⟩ := h₂ A a hA ha
      (h.mono le_rfl (EReal.top_add_coe _).ge (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    refine ⟨x, g, fun p hp => ⟨⟨hg.1.isSmoothAt p, hg.2 p⟩, ?_⟩⟩
    have hp1 : a + (ℓ + 1) ≤ ε k * p.1 := hp.1
    refine (hgx p (by linarith)).trans ?_
    beta_reduce
    rw [mul_add]
    exact (key (le_max_right _ _) (min_le_right _ _) (by linarith)).trans
      (le_add_of_nonneg_right (by positivity))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [J.Boundaryless]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  [ConnectedSpace (N k).Slice] in
/-- Connections which are near each other on a piece of the cylinder are so on the end. -/
private theorem isNearOn_piece {s : Set ℝ} (h0 : s ⊆ Ioi 0) {B : M → FormSpace} {φ : ℝ → ℝ}
    (h : (N k).bundle.cylinder.IsNearOn {p | ε k * p.1 ∈ s} (A ∘ (W.endAt k).map)
      (B ∘ (W.endAt k).map) fun p => φ (ε k * p.1)) :
    F.IsNearOn (W.piece k s) A B fun x => φ (W.time x) := by
  refine (h.comp (S' := W.piece k s) (A' := A) (B' := B) (W.endAt k).isIdentification.symm
    fun x hx => ?_).mono subset_rfl fun x hx => ?_
  · obtain ⟨p, hp, rfl⟩ := (mem_piece_iff h0).1 hx
    have h1 := (W.endAt k).map.left_inv (((W.endAt k).mem_source_map p).2 (h0 hp))
    refine ⟨hx.1, ?_, ?_, ?_⟩
    · rwa [h1]
    · rw [h1]; rfl
    · rw [h1]; rfl
  · obtain ⟨p, hp, rfl⟩ := (mem_piece_iff h0).1 hx
    have h1 := ((W.endAt k).mem_source_map p).2 (h0 hp)
    rw [Function.comp_apply, (W.endAt k).map.left_inv h1]
    exact (congrArg φ (W.isEndSystem.apply_map k p h1)).ge

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Constants on a slab of a cylinder. -/
private theorem exists_slab_le (N : SliceDatum J) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ V : ℝ≥0, ∀ (t c : ℝ) (φ : ℝ × N.Slice → ℝ), 0 ≤ c →
      (∀ p, ε * p.1 ∈ Ioo (t - 2) (t + 2) → |φ p| ≤ c) → ∀ q ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm φ q (N.frame.cylinder.volume.restrict {p | ε * p.1 ∈ Ioo (t - 2) (t + 2)}) ≤
          V * ENNReal.ofReal c := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N.Slice
  have hv : N.frame.volume univ ≠ ⊤ := isCompact_univ.measure_ne_top
  refine ⟨1 + 4 * (N.frame.volume univ).toNNReal, fun t c φ hc hφ q hq => ?_⟩
  have hS : MeasurableSet {p : ℝ × N.Slice | ε * p.1 ∈ Ioo (t - 2) (t + 2)} :=
    (measurable_fst.const_mul ε) measurableSet_Ioo
  refine (eLpNorm_le_of_ae_bound (C := c) ((ae_restrict_mem hS).mono fun p hp => hφ p hp)).trans
    (mul_le_mul_left ?_ _)
  have h1 : N.frame.cylinder.volume {p : ℝ × N.Slice | ε * p.1 ∈ Ioo (t - 2) (t + 2)} ≤
      4 * N.frame.volume univ := by
    rw [MetricFrame.volume_cylinder]
    refine (measure_mono (t := Metric.ball (ε * t) 2 ×ˢ univ) fun p hp => ⟨?_, trivial⟩).trans_eq ?_
    · obtain ⟨h1, h2⟩ : t - 2 < ε * p.1 ∧ ε * p.1 < t + 2 := hp
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> constructor <;> linarith
    · rw [Measure.prod_prod, Real.volume_ball]
      norm_num
  rw [Measure.restrict_apply_univ, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hv]
  have h0 : 0 ≤ q.toReal⁻¹ ∧ q.toReal⁻¹ ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  generalize N.frame.cylinder.volume {p : ℝ × N.Slice | ε * p.1 ∈ Ioo (t - 2) (t + 2)} = x at h1 ⊢
  refine le_trans ?_ (add_le_add le_rfl h1)
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx h0.1).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx h0.2).trans
      ((ENNReal.rpow_one x).trans_le le_add_self)

omit [ConnectedSpace (N k).Slice] in
/-- **Calm pieces** of an end are near those of a solution to which they are near at the first
time. -/
private theorem exists_isQuiet_piece [Finite κ] (hN : ∀ k, (N k).term.IsRegular)
    (hc : ∀ k, ConnectedSpace (N k).Slice) : ∃ e : ℝ≥0∞, 0 < e ∧ ∀ η : ℝ≥0, 0 < η →
      ∃ (ℓ : ℝ) (η' : ℝ≥0), 0 ≤ ℓ ∧ 0 < η' ∧ ∀ (k : κ) (a : ℝ) (b : EReal) (A B : M → FormSpace),
        0 ≤ a → ((a + ℓ : ℝ) : EReal) ≤ b → F.IsConnection A → F.IsConnection B →
        W.IsCalmUntil A k a (b + ℓ) e → W.IsCalmUntil B k a (b + ℓ) e →
        F.IsQuiet {B} A {x | W.time x < a + ℓ + 1} η' →
          F.IsQuiet {B} A (W.piece k {t | a + ℓ < t ∧ (t : EReal) ≤ b}) η ∧
          ∃ x : (N k).CriticalClass, ∀ t, a + ℓ ≤ t - 2 → ((t + 2 : ℝ) : EReal) ≤ b →
            (N k).bundle.cylinder.IsQuiet {fun p => liftForm (x.out.1 p.2)} (B ∘ (W.endAt k).map)
              {p | ε k * p.1 ∈ Ioo (t - 2) (t + 2)} η := by
  choose e he δ hδ h using fun k => exists_isNearOn (W := W) (hN k)
  choose d hd hiso using fun k => (N k).term.exists_isGaugeEquivalent_of_norm_le (hN k)
  choose K hK1 hK using fun k =>
    IsEndSystem.exists_eLpNorm_le_exp (Φ := W.toEnd) W.isEndSystem (hδ k)
  choose V hV using fun k => exists_slab_le (N k) (ε := ε k) (W.sign_mul_self k)
  obtain ⟨e', hee', he'⟩ : ∃ e', (∀ k, e' ≤ e k) ∧ 0 < e' :=
    ((eventually_all.2 fun k => nhdsWithin_le_nhds (eventually_le_nhds (he k))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ≥0∞) ∈ 𝓝[>] 0)).exists
  refine ⟨e', he', fun η hη => ?_⟩
  have hsmall {a b : ℝ≥0} (hb : 0 < b) : ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), c * a ≤ b := nhdsWithin_le_nhds
    (((continuous_mul_const a).tendsto' 0 0 (zero_mul _)).eventually_le_const hb)
  obtain ⟨c, hc', hc0⟩ := ((eventually_all.2 fun k => (hsmall (a := 4 * K k + 2 * V k) hη).and
    (hsmall (a := 5) (Real.toNNReal_pos.2 (hd k)))).and self_mem_nhdsWithin).exists
  choose ℓ hℓ0 hℓ using fun k => h k c hc0
  obtain ⟨ℓ', hℓ'⟩ := (finite_range ℓ).bddAbove
  set ℓ₀ := max ℓ' 1
  have hℓ1 : 1 ≤ ℓ₀ := le_max_right _ _
  refine ⟨ℓ₀, c, by linarith, hc0, fun k a b A B ha hab hA hB hAb hBb hAB => ?_⟩
  have hk : ℓ k ≤ ℓ₀ := (hℓ' (mem_range_self k)).trans (le_max_left _ _)
  have hkE : b + (ℓ k : EReal) ≤ b + (ℓ₀ : EReal) := by gcongr
  obtain ⟨s, t, hst⟩ := hℓ k a b ha ((EReal.coe_le_coe (by linarith)).trans hab)
  obtain ⟨x, hx⟩ := hst A hA (hAb.mono le_rfl hkE (hee' k))
  obtain ⟨y, hy⟩ := hst B hB (hBb.mono le_rfl hkE (hee' k))
  have hexp (r : ℝ) :
      c * (Real.exp (-δ k * |r - s|) + Real.exp (-δ k * |r - t|)) ≤ 2 * c := by
    have h (s : ℝ) : Real.exp (-δ k * |r - s|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (r - s), hδ k])
    nlinarith [h s, h t, c.coe_nonneg]
  -- the limits are equal
  have hsub : {p : ℝ × (N k).Slice | ε k * p.1 = a + ℓ₀} ⊆
      {p | a + ℓ k ≤ ε k * p.1 ∧ ((ε k * p.1 : ℝ) : EReal) ≤ b} := fun p hp =>
    ⟨(show a + ℓ k ≤ a + ℓ₀ by linarith).trans_eq hp.symm, (congrArg Real.toEReal hp).trans_le hab⟩
  have hAB' : (N k).bundle.cylinder.IsNearOn {p | ε k * p.1 = a + ℓ₀} (A ∘ (W.endAt k).map)
      (B ∘ (W.endAt k).map) fun _ => c := by
    refine hAB.isNearOn.comp (W.endAt k).isIdentification fun p (hp : ε k * p.1 = a + ℓ₀) => ?_
    have h1 : p ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map p).2 (by linarith)
    refine ⟨h1, ?_, rfl, rfl⟩
    exact ((W.isEndSystem.apply_map k p h1).trans hp).trans_lt (lt_add_one _)
  obtain rfl : x = y := by
    obtain ⟨g, hg, h⟩ := ((hx.mono hsub fun _ _ => le_rfl).symm.trans
      (hAB'.trans (hy.mono hsub fun _ _ => le_rfl))).exists_slice (t := ε k * (a + ℓ₀)) fun _ => by
        rw [mem_ofPred_eq, ← mul_assoc, W.sign_mul_self, one_mul]
    refine Quotient.out_equiv_out.1 (hiso k _ _ x.out.2 y.out.2 ⟨g, hg, fun z => (h z).trans ?_⟩)
    have h5 := NNReal.coe_le_coe.2 (hc' k).2
    rw [Real.coe_toNNReal _ (hd k).le] at h5
    push_cast at h5
    linarith [hexp (ε k * (ε k * (a + ℓ₀)))]
  have hs0 : {t : ℝ | a + ℓ₀ < t ∧ (t : EReal) ≤ b} ⊆ Ioi 0 := fun t ht =>
    (show 0 < a + ℓ₀ by linarith).trans ht.1
  have hη' : 4 * c ≤ η ∧ 2 * c * K k ≤ η ∧ V k * (2 * c) ≤ η := by
    have h1 : c * (4 * K k + 2 * V k) = 2 * c * K k + (2 * c * K k + V k * (2 * c)) := by ring
    have h2 := h1 ▸ (hc' k).1
    refine ⟨le_trans ?_ (hc' k).1, le_self_add.trans h2, (le_add_self.trans le_add_self).trans h2⟩
    rw [mul_comm 4 c]
    gcongr
    exact (le_mul_of_one_le_right' (hK1 k)).trans le_self_add
  refine ⟨?_, x, fun r hr hrb => ?_⟩
  · obtain ⟨u, hu⟩ := isNearOn_piece (W := W) (k := k) hs0 (φ := fun r => 2 * c *
      (Real.exp (-δ k * |r - s|) + Real.exp (-δ k * |r - t|))) ((hx.of_common hy).mono
        (fun p hp => ⟨by linarith [hp.1], hp.2⟩) fun p _ => (by ring_nf; rfl))
    have hm : MeasurableSet (W.piece k {t | a + ℓ₀ < t ∧ (t : EReal) ≤ b}) :=
      (W.endAt k).map.open_target.measurableSet.inter (W.isEndSystem.contMDiff.continuous.measurable
        (measurableSet_Ioi.inter (measurable_coe_real_ereal measurableSet_Iic)))
    refine ⟨B, rfl, u, fun x hx => ⟨(hu x hx).1.1, (hu x hx).1.2, (hu x hx).2.trans ?_⟩,
      fun p hp => (hK k (fun x => F.gaugeTransform u A x - B x) s t (2 * c) _ hm (fun x hx =>
        ⟨hs0 hx.2, (hu x hx).2⟩) p hp).trans (by exact_mod_cast hη'.2.1)⟩
    have h1 := hexp (W.time x)
    have h2 : (4 * c : ℝ) ≤ η := hη'.1
    linarith
  · have h2 : (2 * c : ℝ) ≤ η := by
      have h2 : (4 * c : ℝ) ≤ η := hη'.1
      linarith [c.coe_nonneg]
    refine (hy.mono (fun p hp => ⟨by linarith [hp.1], (EReal.coe_le_coe hp.2.le).trans hrb⟩)
      fun _ _ => le_rfl).isQuiet ((measurable_fst.const_mul (ε k)) measurableSet_Ioo)
        (fun p _ => (hexp _).trans h2) fun q hq => (hV k r (2 * c) _ (by positivity)
          (fun p _ => ?_) q hq).trans ?_
    · exact (abs_of_nonneg (by positivity)).trans_le (hexp _)
    · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
      simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.2 hη'.2.2

omit [ConnectedSpace (N k).Slice] in
/-- **Solutions which lose no energy on the ends** up to given times are near the solution to which
they are near on a large piece of the manifold. -/
theorem exists_isQuiet_until [Finite κ] [T2Space M] (hN : ∀ k, (N k).term.IsRegular)
    (hc : ∀ k, ConnectedSpace (N k).Slice) : ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (a : ℝ) (ρ : ℝ≥0), 0 ≤ a →
      0 < ρ → ∃ (L : ℝ) (η : ℝ≥0), 0 < L ∧ 0 < η ∧ ∀ (A B : M → FormSpace) (b : κ → EReal),
        F.IsConnection A → F.IsConnection B → (∀ k, (L : EReal) ≤ b k) →
        (∀ k, W.IsCalmUntil A k a (b k + L) e) → (∀ k, W.IsCalmUntil B k a ⊤ e) →
        F.IsQuiet {B} A {x | W.time x < L} η →
          F.IsQuiet {B} A ({x | W.time x < L} ∪ ⋃ k, W.piece k {t | (t : EReal) < b k}) ρ := by
  obtain ⟨e, he, hcalm⟩ := exists_isQuiet_piece (W := W) hN hc
  have := fun k => (N k).term.finite_criticalClass (hN k)
  choose C₀ hC₀ using fun x : Σ k, (N k).CriticalClass => (hN x.1).exists_hasGap x.2.out.2
  choose C₁ η₁ hη₁ hjoin using fun x : Σ k, (N k).CriticalClass =>
    W.exists_isQuiet_union x.1 (hC₀ x) x.2.out.2.1
  obtain ⟨C, hC, hC1⟩ : ∃ C, (∀ x, C₁ x ≤ C) ∧ 1 ≤ C :=
    ((eventually_all.2 fun x => eventually_ge_atTop (C₁ x)).and (eventually_ge_atTop 1)).exists
  obtain ⟨r, hr⟩ := W.exists_forall_sweep 0
  refine ⟨e, he, fun a ρ ha hρ => ?_⟩
  have hsmall {b : ℝ≥0} (hb : 0 < b) : ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), c * C ^ r ≤ b := nhdsWithin_le_nhds
    (((continuous_mul_const (C ^ r)).tendsto' 0 0 (zero_mul _)).eventually_le_const hb)
  obtain ⟨η, ⟨hηρ, hη⟩, hη0⟩ := (((hsmall hρ).and
    (eventually_all.2 fun x => hsmall (hη₁ x))).and self_mem_nhdsWithin).exists
  obtain ⟨ℓ, η', hℓ, hη', hcalm⟩ := hcalm η hη0
  obtain ⟨L', hL'⟩ := hr (a + ℓ + 6)
  set L := max L' (a + ℓ + 6)
  have hLL' : L' ≤ L := le_max_left _ _
  have hLa : a + ℓ + 6 ≤ L := le_max_right _ _
  refine ⟨L, min η η', by linarith, lt_min hη0 hη', fun A B b hA hB hb hAb hBb hcore => ?_⟩
  have hcal (k : κ) := hcalm k a (b k) A B ha ((EReal.coe_le_coe (by linarith)).trans (hb k)) hA hB
    ((hAb k).mono le_rfl (add_le_add le_rfl (EReal.coe_le_coe (by linarith))) le_rfl)
    ((hBb k).mono le_rfl le_top le_rfl)
    (hcore.mono (fun x hx => (show W.time x < a + ℓ + 1 from hx).trans_le (by linarith))
      (min_le_right _ _))
  choose hcal x hx using hcal
  set S : Set M := {x | W.time x < L} ∪ ⋃ k, W.piece k {t | (t : EReal) < b k}
  have hS : IsOpen S := (isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const).union
    (isOpen_iUnion fun k => W.isOpen_piece k (isOpen_Iio.preimage continuous_coe_real_ereal))
  -- the points of an end
  have hSk {k : κ} {y : M} (hy : y ∈ S) (hk : y ∈ (W.endAt k).map.target) :
      (W.time y : EReal) < b k := by
    rcases hy with hy | hy
    · exact (EReal.coe_lt_coe hy).trans_le (hb k)
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion.1 hy
      obtain rfl : j = k := by
        by_contra hjk
        exact disjoint_left.1 (W.isEndSystem.disjoint hjk) hj hk
      exact hj'
  have hpiece {k : κ} {s : Set ℝ} (hs : s ⊆ Ioi (a + ℓ)) : F.IsQuiet {B} A (W.piece k s ∩ S) η :=
    (hcal k).mono (fun y hy => ⟨hy.1.1, hs hy.1.2, (hSk hy.2 hy.1.1).le⟩) le_rfl
  have h0 {U : Set M} (h : F.IsQuiet {B} A U η) : 0 ≤ r → F.IsQuiet {B} A U (η * C ^ 0) :=
    fun _ => by rwa [pow_zero, mul_one]
  refine ((hL' ∅ (fun i U => i ≤ r → F.IsQuiet {B} A (U ∩ S) (η * C ^ i)) (by simp)
    (fun i j U V hij hUV h hj => (h (hij.trans hj)).mono (inter_subset_inter_left _ hUV)
      (mul_le_mul_right (pow_le_pow_right₀ hC1 hij) η)) (h0 (hcore.mono (fun y hy => ?_)
        (min_le_left _ _))) (fun k t ht => h0 (hpiece fun s hs => ?_))
    (fun k t u ht _ => h0 (hpiece fun s hs => ?_)) (fun k t ht _ => h0 (hpiece fun s hs => ?_))
    (fun i k t U ht _ hU hU' h₁ h₂ hi => ?_)) le_rfl).mono (fun y hy => ⟨mem_univ y, hy⟩) hηρ
  · exact (show W.time y < L' from hy.1).trans_le hLL'
  · exact (show a + ℓ < t by linarith).trans hs.1
  · exact (show a + ℓ < t by linarith).trans hs.1
  · exact (show a + ℓ < t by linarith).trans hs
  have hi' : i ≤ r := by omega
  rcases le_or_gt ((t + 2 : ℝ) : EReal) (b k) with htb | htb
  · have h3 : η * C ^ i ≤ η * C ^ r := mul_le_mul_right (pow_le_pow_right₀ hC1 hi') η
    have h4 : η ≤ η * C ^ i := le_mul_of_one_le_right' (one_le_pow₀ hC1)
    refine (hjoin ⟨k, x k⟩ t (U ∩ S) A B (η * C ^ i) (by linarith) (h3.trans (hη _)) (hU.inter hS)
      (subset_inter hU' fun y hy => .inr (mem_iUnion.2 ⟨k, hy.1,
        (EReal.coe_lt_coe hy.2.2).trans_le htb⟩)) hA hB ((hx k t (by linarith) htb).mono subset_rfl
          h4) ((h₁ hi').mono ?_ le_rfl) ((h₂ hi').mono ?_ le_rfl)).mono subset_rfl ?_
    · exact fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
    · exact fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
    · rw [pow_succ, mul_comm (C ^ i), mul_left_comm]
      gcongr
      exact hC _
  · refine (h₁ hi').mono (fun y hy => ⟨⟨hy.1, fun hyk => ?_⟩, hy.2⟩)
      (mul_le_mul_right (pow_le_pow_right₀ hC1 (Nat.le_succ i)) η)
    exact (htb.trans_le (EReal.coe_le_coe hyk.2)).not_gt (hSk hy.2 hyk.1)

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends

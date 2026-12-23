/-
Gauge transformations between connections which are constant far out, in the mean.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndlessGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Decay

/-!
# Limits of gauge transformations in the mean

Let a gauge transformation with bounded derivatives carry a connection which is constant far out on
an end to one which differs from another constant connection by a form of class `L⁴`.  If this other
connection has a gap, the gauge transformation tends uniformly to a gauge transformation of the
slice.  For near each late time there is a slice on which the difference is small.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.exists_eLpNorm_slice_le`: slices on which a function of
  class `L⁴` is small.
* `FurtherProofs.Orbifold.QuaternionBundle.HasGap.exists_enorm_sub_le_or`: gauge
  transformations of closed orbifolds which nearly carry one connection to another one in the mean.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_gaugeLimit`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (norm_tailForm_le)
open FurtherProofs.InstantonKnot.QuaternionBundle (norm_sub_one_le_or)

noncomputable section

namespace FurtherProofs.Orbifold.IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {n : ℕ} {T : MetricFrame I M (n + 1)} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J} {V : Type*} [NormedAddCommGroup V] {D : M → V} (h : IsEndSystem τ Φ)
include h

omit [I.Boundaryless] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- Functions of class `L⁴` are small far out. -/
theorem exists_eLpNorm_four_le (hD : MemLp D 4 T.volume) {η : ℝ≥0} (hη : 0 < η) :
    ∃ c, 0 ≤ c ∧ eLpNorm D 4 (T.volume.restrict {x | c < τ x}) ≤ η := by
  have : SigmaCompactSpace M := OrbifoldSpace.sigmaCompactSpace_quotient I M
  obtain ⟨K, hK, hKη⟩ := PropertyP.exists_isCompact_eLpNorm_compl_le hD four_ne_zero
    ENNReal.ofNat_ne_top (ENNReal.coe_pos.2 hη)
  obtain ⟨c, hc⟩ := (hK.image h.contMDiff.continuous).bddAbove
  have h1 : {x | max c 0 < τ x} ⊆ Kᶜ := fun x hx hxK =>
    ((le_max_left c 0).trans_lt hx).not_ge (hc (mem_image_of_mem τ hxK))
  exact ⟨max c 0, le_max_right _ _,
    (eLpNorm_mono_measure _ (Measure.restrict_mono h1 le_rfl)).trans hKη⟩

/-- **Near each late time** there is a slice on which a function of class `L⁴` is small. -/
theorem exists_eLpNorm_slice_le (hD : MemLp D 4 T.volume) (k : κ) {η l : ℝ≥0} (hη : 0 < η)
    (hl : 0 < l) : ∃ c, 0 ≤ c ∧ ∀ t, c < (Φ k).sign * t → ∃ s, (Φ k).sign * t ≤ (Φ k).sign * s ∧
      |s - t| ≤ l ∧ eLpNorm (fun y => D ((Φ k).map (s, y))) 4 (Φ k).frame.volume ≤ η := by
  set ζ : ℝ≥0 := NNReal.sqrt (NNReal.sqrt (η ^ 4 * l / 2))
  have hb : 0 < η ^ 4 * l := by positivity
  have hζ : ζ ^ 4 = η ^ 4 * l / 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, NNReal.sq_sqrt, NNReal.sq_sqrt]
  obtain ⟨c, hc0, hc⟩ := h.exists_eLpNorm_four_le hD (η := ζ)
    (pow_pos_iff four_ne_zero |>.1 (hζ ▸ half_pos hb))
  refine ⟨c, hc0, fun t ht => ?_⟩
  by_contra! hn
  have hσ : |(Φ k).sign| = 1 := by
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h1 | h1 <;> simp [h1]
  set S : Set ℝ := ((Φ k).sign * ·) ⁻¹' Icc ((Φ k).sign * t) ((Φ k).sign * t + l)
  have hSm : MeasurableSet S := measurableSet_Icc.preimage (measurable_const_mul _)
  have hS : volume S = l := by
    rw [Real.volume_preimage_mul_left (abs_pos.1 (hσ ▸ one_pos)), abs_inv, hσ, Real.volume_Icc]
    simp
  have hm : MeasurableSet {x | c < τ x} :=
    measurableSet_lt measurable_const h.contMDiff.continuous.measurable
  have h1 (s : ℝ) (hs : s ∈ S) : (η : ℝ≥0∞) ^ 4 ≤ ∫⁻ y,
      {x | c < τ x}.indicator (fun x => ‖D x‖ₑ ^ 4) ((Φ k).map (s, y)) ∂(Φ k).frame.volume := by
    have h2 : c < (Φ k).sign * s := ht.trans_le hs.1
    have h3 : |s - t| ≤ l := by
      rw [← one_mul |s - t|, ← hσ, ← abs_mul, mul_sub]
      exact abs_le.2 ⟨by linarith [hs.1, l.coe_nonneg], by linarith [hs.2]⟩
    refine (pow_le_pow_left' (hn s hs.1 h3).le 4).trans_eq ((PropertyP.eLpNorm_pow_eq_lintegral _ _
      4).trans (lintegral_congr fun y => ?_))
    have h4 : (Φ k).map (s, y) ∈ {x | c < τ x} := by
      rwa [mem_ofPred_eq, h.apply_map k _ (((Φ k).mem_source_map _).2 (hc0.trans_lt h2))]
    rw [indicator_of_mem h4]
  have h2 := (Φ k).lintegral_late_le le_rfl (f := {x | c < τ x}.indicator fun x => ‖D x‖ₑ ^ 4)
    ((hD.1.enorm.pow_const 4).indicator hm)
  have h3 := (setLIntegral_mono' (μ := volume) hSm h1).trans ((lintegral_mono_set fun s hs =>
    hc0.trans_lt (ht.trans_le hs.1)).trans h2)
  rw [setLIntegral_const, hS, lintegral_indicator hm,
    ← PropertyP.eLpNorm_pow_eq_lintegral D _ 4] at h3
  have h4 : η ^ 4 * l ≤ ζ ^ 4 := by exact_mod_cast h3.trans (pow_le_pow_left' hc 4)
  exact (hζ ▸ half_lt_self hb).not_ge h4

end FurtherProofs.Orbifold.IsEndSystem

namespace FurtherProofs.Orbifold.QuaternionBundle

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {A X : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {v : M → ℍ[ℝ]} {p : ℝ≥0∞}

/-- **Gauge transformations which nearly carry `A` to `X`** in the mean are close to one which does
so, up to the sign at each point. -/
theorem HasGap.exists_enorm_sub_le_or {c : ℝ≥0} (hc : F.HasGap X c) (hX : F.IsConnection X)
    (hp2 : 2 ≤ p) (hp : n < p) (hp' : p ≠ ⊤) (hv : v ∈ F.gaugeGroup)
    (hvA : F.gaugeTransform v A = X) : ∃ C : ℝ≥0, ∀ u ∈ F.gaugeGroup, ∀ y,
      ‖u y - v y‖ₑ ≤ C * eLpNorm (fun y => F.gaugeTransform u A y - X y) p T.volume ∨
        ‖u y + v y‖ₑ ≤ C * eLpNorm (fun y => F.gaugeTransform u A y - X y) p T.volume := by
  obtain ⟨C, hC⟩ := hc.exists_enorm_le hX.1 hp2 hp hp'
  refine ⟨C * 2, fun u hu y => ?_⟩
  set w : M → ℍ[ℝ] := fun z => (u z)⁻¹ * v z
  have hw : w ∈ F.gaugeGroup := mul_mem (inv_mem_gaugeGroup hu) hv
  have h1 : ‖w y - star (w y)‖ₑ ≤
      (C * 2 : ℝ≥0) * eLpNorm (fun y => F.gaugeTransform u A y - X y) p T.volume := by
    refine (hC (fun z => w z - star (w z)) ⟨hw.1.sub (isSmooth_star hw.1),
      HasCompactSupport.of_compactSpace _, fun z => by simp⟩ y).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := 2) (ae_of_all _ fun z => ?_) p
    refine (norm_covForm_sub_star_le (fun i => hX.2 z i) (hw.1.isDiffAt z)).trans ?_
    have h2 := norm_defect_inv_mul_le (A := A) (X := X) (Y := X) (hu.1.isSmoothAt z) (hu.2 z)
      (hv.1.isSmoothAt z) (hv.2 z)
    rw [hvA, sub_self, norm_zero, zero_add] at h2
    exact mul_le_mul_of_nonneg_left h2 two_pos.le
  have h3 (a : ℍ[ℝ]) : ‖u y * a‖ = ‖a‖ := by rw [norm_mul, hu.2, one_mul]
  have h4 : u y * w y = v y := mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu y) _
  refine (norm_sub_one_le_or (hw.2 y)).imp (fun h => ?_) fun h => ?_
  · rw [← h3, mul_sub, h4, mul_one, norm_sub_rev] at h
    exact (enorm_le_iff_norm_le.2 h).trans h1
  · rw [← h3, mul_add, h4, mul_one, add_comm] at h
    exact (enorm_le_iff_norm_le.2 h).trans h1

end Closed

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {k : κ} {u : M → ℍ[ℝ]} {K : ℝ≥0}

namespace Ends

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The change of a section with bounded derivatives in time. -/
private theorem norm_map_sub_le (W : F.Ends N ε) (hu : F.IsSmooth u)
    (hK : ∀ x i, ‖F.deriv i u x‖ ≤ K) {s t : ℝ} (hs : 0 < ε k * s) (ht : 0 < ε k * t)
    (y : (N k).Slice) :
    ‖u ((W.endAt k).map (s, y)) - u ((W.endAt k).map (t, y))‖ ≤ K * |s - t| := by
  refine (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k))
    0).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => u ((W.endAt k).map (s, y)))
      (f' := fun s => F.deriv 0 u ((W.endAt k).map (s, y))) (fun r hr => ?_) (fun r _ => hK _ 0)
        ht hs
  have hp := ((W.endAt k).mem_source_map (r, y)).2 hr
  have h1 := (W.endAt k).isIdentification.deriv_comp hp (hu.isDiffAt _) 0
  have h2 := MetricBundle.hasDerivAt_cylinder (F := (N k).bundle.toMetricBundle)
    (f := u ∘ (W.endAt k).map) (p := (r, y))
      (((W.endAt k).isIdentification.isDiffAt_comp_iff hp).2 (hu.isDiffAt _))
  rw [h1] at h2
  exact h2.hasDerivWithinAt

variable {A A' : M → FormSpace} {B B' : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : ℝ}
  {v₀ : (N k).Slice → ℍ[ℝ]} {C : ℝ≥0}

/-- Far out the gauge transformation is close to a given one, up to the sign. -/
private theorem exists_forall_norm_sub_le_or (hu : u ∈ F.gaugeGroup)
    (hK : ∀ x i, ‖F.deriv i u x‖ ≤ K)
    (hB : ∀ t y, R < ε k * t → A ((W.endAt k).map (t, y)) = liftForm (B y))
    (hB' : ∀ t y, R < ε k * t → A' ((W.endAt k).map (t, y)) = liftForm (B' y))
    (hD : MemLp (fun x => F.gaugeTransform u A x - A' x) 4 T.volume)
    (hC : (N k).bundle.HasGap B' C) (hB'' : (N k).bundle.IsConnection B')
    (hv₀ : v₀ ∈ (N k).bundle.gaugeGroup) (hv₀B : (N k).bundle.gaugeTransform v₀ B = B') {δ : ℝ≥0}
    (hδ : 0 < δ) : ∃ c, 0 ≤ c ∧ ∀ t, c < ε k * t → ∀ y,
      ‖u ((W.endAt k).map (t, y)) - v₀ y‖ ≤ δ ∨ ‖u ((W.endAt k).map (t, y)) + v₀ y‖ ≤ δ := by
  obtain ⟨C₁, hC₁⟩ := hC.exists_enorm_sub_le_or (p := 4) hB'' (by norm_num) (by norm_num)
    ENNReal.ofNat_ne_top hv₀ hv₀B
  obtain ⟨c, hc0, hc⟩ := W.isEndSystem.exists_eLpNorm_slice_le hD k
    (η := δ / (2 * (C₁ + 1))) (l := δ / (2 * (K + 1))) (by positivity) (by positivity)
  refine ⟨max c R, hc0.trans (le_max_left _ _), fun t ht y => ?_⟩
  obtain ⟨htc, htR⟩ := max_lt_iff.1 ht
  obtain ⟨s, hts, hst, hs⟩ := hc t htc
  have hs0 : 0 < ε k * s := (hc0.trans_lt htc).trans_le hts
  set w : (N k).Slice → ℍ[ℝ] := fun y => u ((W.endAt k).map (s, y))
  have h1 : eLpNorm (fun y => (N k).bundle.gaugeTransform w B y - B' y) 4 (N k).frame.volume ≤
      (δ / (2 * (C₁ + 1)) : ℝ≥0) := by
    refine (eLpNorm_mono fun y => ?_).trans hs
    have h2 : (W.toEnd k).slice A s = B := funext fun y => PiLp.ext fun i =>
      congrArg (fun v : FormSpace => v i.succ) (hB s y (htR.trans_le hts))
    have h3 := norm_tailForm_le (F.gaugeTransform u A ((W.endAt k).map (s, y)) -
      A' ((W.endAt k).map (s, y)))
    rw [← h2]
    refine le_trans (le_of_eq (congrArg norm ?_)) h3
    have h4 := congrFun ((W.toEnd k).slice_gaugeTransform hu.1 A hs0) y
    refine (congrArg (· - B' y) h4.symm).trans (PiLp.ext fun i => ?_)
    exact congrArg (fun v : FormSpace => _ - v i.succ) (hB' s y (htR.trans_le hts)).symm
  have h2 (c : ℝ≥0) : c * (δ / (2 * (c + 1))) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    calc c * δ * 2 ≤ (c + 1) * δ * 2 := by gcongr; exact le_self_add
      _ = δ * (2 * (c + 1)) := by ring
  have h3 {a : ℍ[ℝ]} (ha : ‖a‖ₑ ≤ C₁ * eLpNorm (fun y => (N k).bundle.gaugeTransform w B y - B' y) 4
      (N k).frame.volume) : ‖a‖ ≤ δ / 2 := by
    have h4 := ha.trans (mul_le_mul' le_rfl h1)
    rw [← ENNReal.coe_mul, enorm_le_coe] at h4
    exact_mod_cast h4.trans (h2 C₁)
  have h4 : ‖u ((W.endAt k).map (t, y)) - w y‖ ≤ δ / 2 := by
    refine (W.norm_map_sub_le hu.1 hK (hc0.trans_lt htc) hs0 y).trans ?_
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hst K.coe_nonneg).trans (mod_cast h2 K)
  refine (hC₁ _ ((W.toEnd k).slice_mem_gaugeGroup hu hs0) y).imp (fun h5 => ?_) fun h5 => ?_
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h4 (h3 h5)).trans_eq (add_halves _))
  · have h6 := norm_sub_le_norm_sub_add_norm_sub (u ((W.endAt k).map (t, y))) (w y) (-v₀ y)
    rw [sub_neg_eq_add, sub_neg_eq_add] at h6
    exact h6.trans ((add_le_add h4 (h3 h5)).trans_eq (add_halves _))

/-- **Limits of gauge transformations.**  If a gauge transformation with bounded derivatives carries
`A` near to `A'`, and these connections are constant far out on an end, then it has a limit there.
-/
theorem exists_gaugeLimit (hu : u ∈ F.gaugeGroup) (hK : ∀ x i, ‖F.deriv i u x‖ ≤ K)
    (hB : ∀ t y, R < ε k * t → A ((W.endAt k).map (t, y)) = liftForm (B y))
    (hB' : ∀ t y, R < ε k * t → A' ((W.endAt k).map (t, y)) = liftForm (B' y))
    (hD : MemLp (fun x => F.gaugeTransform u A x - A' x) 4 T.volume)
    (hC : (N k).bundle.HasGap B' C) (hB'' : (N k).bundle.IsConnection B')
    (hBB' : (N k).bundle.IsGaugeEquivalent B B') : ∃ v ∈ (N k).bundle.gaugeGroup,
      (N k).bundle.gaugeTransform v B = B' ∧
        ∀ δ > 0, ∃ c, ∀ t y, c < ε k * t → ‖u ((W.endAt k).map (t, y)) - v y‖ ≤ δ := by
  obtain ⟨v₀, hv₀, hv₀B⟩ := hBB'
  have key {v : (N k).Slice → ℍ[ℝ]} (hv : v ∈ (N k).bundle.gaugeGroup)
      (hvB : (N k).bundle.gaugeTransform v B = B') {δ : ℝ≥0} (hδ : 0 < δ) :=
    exists_forall_norm_sub_le_or hu hK hB hB' hD hC hB'' hv hvB hδ
  obtain ⟨c₀, hc₀, hn⟩ := key hv₀ hv₀B (δ := 1 / 2) (by norm_num)
  have ht₁ : ε k * (ε k * (c₀ + 1)) = c₀ + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have ht₂ : c₀ < ε k * (ε k * (c₀ + 1)) := (lt_add_one c₀).trans_eq ht₁.symm
  set u₁ : (N k).Slice → ℍ[ℝ] := fun y => u ((W.endAt k).map (ε k * (c₀ + 1), y))
  have hu₁ : u₁ ∈ (N k).bundle.gaugeGroup :=
    (W.toEnd k).slice_mem_gaugeGroup hu (ht₁.symm ▸ by positivity)
  have h2 {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (h : ‖a + b‖ ≤ 1 / 2) : 1 < ‖a - b‖ := by
    have h3 := norm_add_le (a - b) (a + b)
    rw [show a - b + (a + b) = (2 : ℝ) • a by rw [two_smul]; abel, norm_smul, ha,
      Real.norm_ofNat, mul_one] at h3
    linarith
  classical
  set v : (N k).Slice → ℍ[ℝ] := fun y => if ‖u₁ y - v₀ y‖ < 1 then v₀ y else -v₀ y
  have hv (y : (N k).Slice) : v =ᶠ[𝓝 y] v₀ ∨ v =ᶠ[𝓝 y] -v₀ := by
    have h3 : Continuous fun y => ‖u₁ y - v₀ y‖ := (hu₁.1.sub hv₀.1).continuous_norm
    rcases hn _ ht₂ y with h4 | h4
    · left
      have h5 : ‖u₁ y - v₀ y‖ < 1 := h4.trans_lt (by norm_num)
      filter_upwards [(isOpen_lt h3 continuous_const).mem_nhds h5] with z hz using if_pos hz
    · right
      have h5 : 1 < ‖u₁ y - v₀ y‖ := h2 (hu₁.2 y) (by simpa using h4)
      filter_upwards [(isOpen_lt continuous_const h3).mem_nhds h5] with z hz
      exact if_neg (not_lt.2 (le_of_lt hz))
  have hvm : v ∈ (N k).bundle.gaugeGroup := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y => ?_⟩
    · exact (hv y).elim (hv₀.1.isSmoothAt y).congr_of_eventuallyEq
        (hv₀.1.neg.isSmoothAt y).congr_of_eventuallyEq
    · rcases hv y with h | h
      · exact (congrArg norm h.eq_of_nhds).trans (hv₀.2 y)
      · exact (congrArg norm h.eq_of_nhds).trans ((norm_neg _).trans (hv₀.2 y))
  have hvB : (N k).bundle.gaugeTransform v B = B' := funext fun y => by
    have h3 {w : (N k).Slice → ℍ[ℝ]} (h : v =ᶠ[𝓝 y] w) :
        (N k).bundle.gaugeTransform v B y = (N k).bundle.gaugeTransform w B y :=
      PiLp.ext fun i => by rw [gaugeTransform_apply, gaugeTransform_apply, h.eq_of_nhds,
        MetricBundle.deriv_congr_of_eventuallyEq h]
    rcases hv y with h | h
    · exact (h3 h).trans (congrFun hv₀B y)
    · exact (h3 h).trans ((gaugeTransform_neg (hv₀.1.isDiffAt y) B).trans (congrFun hv₀B y))
  have hn' (t : ℝ) (ht : c₀ < ε k * t) (y : (N k).Slice) :
      ‖u ((W.endAt k).map (t, y)) - v y‖ ≤ 1 / 2 ∨ ‖u ((W.endAt k).map (t, y)) + v y‖ ≤ 1 / 2 := by
    have h3 := hn t ht y
    push_cast at h3
    rcases hv y with h | h
    · rwa [h.eq_of_nhds]
    · rwa [h.eq_of_nhds, Pi.neg_apply, sub_neg_eq_add, ← sub_eq_add_neg, or_comm]
  have hv₁ (y : (N k).Slice) : ‖u₁ y - v y‖ < 1 := by
    by_cases h : ‖u₁ y - v₀ y‖ < 1
    · rwa [show v y = v₀ y from if_pos h]
    · rw [show v y = -v₀ y from if_neg h, sub_neg_eq_add]
      refine ((hn _ ht₂ y).resolve_left fun h3 => h ?_).trans_lt (by norm_num)
      exact h3.trans_lt (by norm_num)
  have hv₂ (t : ℝ) (ht : c₀ < ε k * t) (y : (N k).Slice) :
      ‖u ((W.endAt k).map (t, y)) - v y‖ ≤ 1 / 2 := by
    have h3 : IsPreconnected ({t : ℝ | c₀ < ε k * t} ×ˢ ({y} : Set (N k).Slice)) :=
      ((convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) c₀).isPreconnected).prod
        isPreconnected_singleton
    refine (forall_norm_sub_le_or (F := (N k).bundle.cylinder) h3 (u := u ∘ (W.endAt k).map)
      (v := fun p => v p.2) (fun p hp => ⟨((W.endAt k).isIdentification.isSmoothAt_comp_iff
        (((W.endAt k).mem_source_map p).2 (hc₀.trans_lt hp.1))).2 (hu.1.isSmoothAt _), hu.2 _⟩)
        (fun p _ => (static_mem_gaugeGroup hvm).1.isSmoothAt p) one_half_lt_one
        (fun p hp => hn' p.1 hp.1 p.2)).resolve_right (fun h4 => ?_) (t, y) ⟨ht, rfl⟩
    exact (h2 (hu₁.2 y) (h4 (_, y) ⟨ht₂, rfl⟩)).not_gt (hv₁ y)
  refine ⟨v, hvm, hvB, fun δ hδ => ?_⟩
  obtain ⟨c, hc0, hc⟩ := key hvm hvB (δ := min δ.toNNReal (1 / 2)) (by positivity)
  refine ⟨max c c₀, fun t y ht => ?_⟩
  obtain ⟨h3, h4⟩ := max_lt_iff.1 ht
  rw [NNReal.coe_min, Real.coe_toNNReal _ hδ.le] at hc
  refine ((hc t h3 y).resolve_right fun h5 => ?_).trans (min_le_left _ _)
  refine (h2 (hu.2 _) (h5.trans ((min_le_right _ _).trans_eq (by norm_num)))).not_ge
    ((hv₂ t h4 y).trans (by norm_num))

end Ends

end FurtherProofs.Orbifold.QuaternionBundle

/-
Pairs of connections which give near connections on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GaugeLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue

/-!
# Separation of pairs on long necks

Let two pairs of connections on the halves of manifolds with long necks be given, the connections of
each pair with the same limits on the neck.  If gauge transformations carry the connections which
are glued from them close to each other on necks of unbounded length, then gauge transformations of
the halves with the same limits carry one pair to the other.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.isJointlyEquivalent_of_frequently`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Functions with the same limit in the mean do not tend to opposite functions. -/
private theorem false_of_tendsto {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] {μ : Measure N} [μ.IsOpenPosMeasure] {v : N → ℍ[ℝ]} {q g h : ℕ → N → ℍ[ℝ]}
    (hv : ∀ y, ‖v y‖ = 1) (hg : ∀ᶠ m in atTop, ∀ y, ‖g m y + v y‖ ≤ 1 / 2)
    (hh : ∀ᶠ m in atTop, ∀ y, ‖h m y - v y‖ ≤ 1 / 2)
    (hc : ∀ᶠ m in atTop, Continuous fun y => ‖q m y - g m y‖)
    (hqg : Tendsto (fun m => ∫⁻ y, ‖q m y - g m y‖ₑ ^ 4 ∂μ) atTop (𝓝 0))
    (hqh : Tendsto (fun m => ∫⁻ y, ‖q m y - h m y‖ₑ ^ 4 ∂μ) atTop (𝓝 0)) : False := by
  have h0 : ENNReal.ofReal (1 / 2) ^ 4 * μ univ ≠ 0 :=
    mul_ne_zero (by simp) (isOpen_univ.measure_ne_zero μ univ_nonempty)
  have h1 := hqg.add hqh
  rw [add_zero] at h1
  refine h0 (nonpos_iff_eq_zero.1 (ge_of_tendsto h1 ?_))
  filter_upwards [hg, hh, hc] with m hg hh hc
  have hm : AEMeasurable (fun y => ‖q m y - g m y‖ₑ ^ 4) μ := by
    simp only [← ofReal_norm]
    exact (hc.measurable.ennreal_ofReal.pow_const _).aemeasurable
  rw [← lintegral_add_left' hm, ← lintegral_const]
  refine lintegral_mono fun y => ?_
  have h2 : 1 ≤ ‖q m y - g m y‖ + ‖q m y - h m y‖ := by
    have h3 : (2 : ℝ) • v y = (g m y + v y) + ((q m y - g m y) - (q m y - h m y)) -
        (h m y - v y) := by
      rw [two_smul]
      abel
    have h4 := congrArg norm h3
    rw [norm_smul, hv, Real.norm_ofNat] at h4
    have h5 := norm_sub_le ((g m y + v y) + ((q m y - g m y) - (q m y - h m y))) (h m y - v y)
    have h6 := norm_add_le (g m y + v y) ((q m y - g m y) - (q m y - h m y))
    have h7 := norm_sub_le (q m y - g m y) (q m y - h m y)
    linarith [hg y, hh y]
  have h3 (x : ℍ[ℝ]) (hx : 1 / 2 ≤ ‖x‖) : ENNReal.ofReal (1 / 2) ^ 4 ≤ ‖x‖ₑ ^ 4 := by
    rw [← ofReal_norm]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hx) 4
  rcases le_or_gt (1 / 2) ‖q m y - g m y‖ with h4 | h4
  · exact le_add_right (h3 _ h4)
  · exact le_add_left (h3 _ (by linarith))

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] {T' : MetricFrame I₁ L 4} {s : L → ℝ} {F' : QuaternionBundle T'}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s' : R → ℝ} {F'' : QuaternionBundle T''}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {a a₁ : L → FormSpace} {b b₁ : R → FormSpace}

/-- Gauge transformations on one half. -/
private theorem eventually_eLpNorm_half_le
    (hX : ∀ i, F'.toMetricBundle.IsIdentification (F i).toMetricBundle (X i).left)
    {A A₁ : ∀ i, M i → FormSpace} (hA : ∀ i, (F i).IsConnection (A i))
    (hA₁ : ∀ i, (F i).IsConnection (A₁ i)) {δ δ₁ : ι → F'.imaginaryForms.jets}
    (hδ : Tendsto δ l (𝓝 0)) (hδ₁ : Tendsto δ₁ l (𝓝 0))
    (h : ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear (A i) a (δ i) ε)
    (h₁ : ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear (A₁ i) a₁ (δ₁ i) ε) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ U ∈ (F i).gaugeGroup,
      eLpNorm (fun y => (F i).gaugeTransform U (A i) y - A₁ i y) 2 (T i).volume ≤ ε →
        eLpNorm (fun x => F'.gaugeTransform (U ∘ (X i).left) a x - a₁ x) 2
          (T'.volume.restrict {x | s x < 7 / 4 * r i}) ≤ 3 * ε := by
  have hnorm {δ : ι → F'.imaginaryForms.jets} (hδ : Tendsto δ l (𝓝 0)) :
      ∀ᶠ i in l, ‖F'.imaginaryForms.jetValue (δ i)‖ₑ ≤ ε := by
    have h1 := ((F'.imaginaryForms.jetValue.continuous.tendsto 0).comp hδ).enorm
    rw [map_zero, enorm_zero] at h1
    exact h1.eventually_le_const (by exact_mod_cast hε)
  filter_upwards [h 1 one_pos, h₁ 1 one_pos, hnorm hδ, hnorm hδ₁]
    with i ⟨d, hd, _, _, hdA⟩ ⟨d₁, hd₁, _, _, hdA₁⟩ hi hi₁ U hU hUA
  set S : Set L := {x | s x < 7 / 4 * r i}
  have hS : S ⊆ (X i).left.source := fun x hx => by
    rw [(X i).isNeckHalf_left.source_eq]
    exact (show s x < 7 / 4 * r i from hx).trans (by linarith [(X i).pos])
  have hSm : MeasurableSet S :=
    (isOpen_lt (X i).isNeckTime_left.contMDiff.continuous continuous_const).measurableSet
  set G : M i → FormSpace := fun y => (F i).gaugeTransform U (A i) y - A₁ i y
  have hG : AEStronglyMeasurable G (T i).volume :=
    (((hA i).gaugeTransform hU).1.stronglyMeasurable.sub
      (hA₁ i).1.stronglyMeasurable).aestronglyMeasurable
  have h1 {J : F'.imaginaryForms.jets} {w : L → ImaginaryForm 4}
      (hw : F'.imaginaryForms.IsJet J.1 w) (hJ : ‖F'.imaginaryForms.jetValue J‖ₑ ≤ ε) :
      eLpNorm w 2 (T'.volume.restrict S) ≤ ε := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_trans (le_of_eq ?_) hJ)
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae hw.fst_ae_eq.symm
  have hGm : AEStronglyMeasurable (G ∘ (X i).left) (T'.volume.restrict (X i).left.source) := by
    have h2 := (hX i).toIsIdentification.map_restrict
    exact AEStronglyMeasurable.comp_aemeasurable (h2.symm ▸ hG.restrict)
      (hX i).toIsIdentification.aemeasurable
  have h2 : eLpNorm (G ∘ (X i).left) 2 (T'.volume.restrict S) ≤ ε := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl)).trans (le_trans ?_ hUA)
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (X i).left.open_source.measurableSet,
      (hX i).toIsIdentification.eLpNorm_indicator_comp hG]
    exact eLpNorm_indicator_le _
  have h3 (x : L) (hx : x ∈ S) : ‖F'.gaugeTransform (U ∘ (X i).left) a x - a₁ x‖ ≤
      ‖d x‖ + (‖G ((X i).left x)‖ + ‖d₁ x‖) := by
    have h3 := QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (F := F')
      (u := U ∘ (X i).left) (x := x) (hU.2 _) a (A i ∘ (X i).left)
    have h4 : F'.gaugeTransform (U ∘ (X i).left) (A i ∘ (X i).left) x =
        (F i).gaugeTransform U (A i) ((X i).left x) := PiLp.ext fun j => by
      rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply,
        (hX i).deriv_comp (hS hx) (hU.1.isDiffAt _)]
      rfl
    rw [h4, Function.comp_apply, hdA x hx, sub_add_cancel_left, norm_neg, toForm.norm_map] at h3
    have h5 : F'.gaugeTransform (U ∘ (X i).left) a x - a₁ x =
        F'.gaugeTransform (U ∘ (X i).left) a x - (F i).gaugeTransform U (A i) ((X i).left x) +
          (G ((X i).left x) + toForm (d₁ x)) := by
      simp only [G]
      rw [hdA₁ x hx]
      abel
    rw [h5]
    exact norm_add_le_of_le h3.le (norm_add_le_of_le le_rfl (toForm.norm_map _).le)
  have h4 {J : F'.imaginaryForms.jets} {w : L → ImaginaryForm 4}
      (hw : F'.imaginaryForms.IsJet J.1 w) : AEStronglyMeasurable (fun x => ‖w x‖)
        (T'.volume.restrict S) :=
    ((Lp.aestronglyMeasurable J.1.fst).congr hw.fst_ae_eq).restrict.norm
  have h5 := (hGm.mono_measure (Measure.restrict_mono hS le_rfl)).norm
  refine (eLpNorm_mono_ae_real (ae_restrict_of_forall_mem hSm h3)).trans
    ((eLpNorm_add_le (h4 hd) (h5.add (h4 hd₁)) one_le_two).trans ((add_le_add le_rfl
      (eLpNorm_add_le h5 (h4 hd₁) one_le_two)).trans ?_))
  simp only [eLpNorm_norm]
  refine (add_le_add (h1 hd hi) (add_le_add h2 (h1 hd₁ hi₁))).trans_eq ?_
  ring

variable [T2Space L] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- The gauge transformations of one half have a limit, to which they are close in the middle of the
neck. -/
private theorem exists_gauge_middle {κ₀ : Type*} {N₀ : κ₀ → SliceDatum J} {ε₀ : κ₀ → ℝ}
    {W : F'.Ends N₀ ε₀} {f : η → κ₀} (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s)
    (ha : F'.IsConnection a) (ha₁ : F'.IsConnection a₁)
    {B : ∀ k, (N₀ k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.IsAsymptotic a B)
    (hC : ∀ k, ∃ C, (N₀ (f k)).bundle.HasGap (B (f k)) C) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop)
    {u : ℕ → L → ℍ[ℝ]} (hu : ∀ m x, s x < 7 / 4 * ρ m → F'.IsSmoothAt (u m) x ∧ ‖u m x‖ = 1)
    (hlim : Tendsto (fun m => eLpNorm (fun x => F'.gaugeTransform (u m) a x - a₁ x) 2
      (T'.volume.restrict {x | s x < 7 / 4 * ρ m})) atTop (𝓝 0)) :
    ∃ g ∈ F'.gaugeGroup, F'.gaugeTransform g a = a₁ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      (∀ᶠ m in atTop, Continuous fun y =>
        ‖u (φ m) ((W.endAt (f k)).map (ε₀ (f k) * (ρ (φ m) + 3), y)) -
          g ((W.endAt (f k)).map (ε₀ (f k) * (ρ (φ m) + 3), y))‖) ∧
      Tendsto (fun m => ∫⁻ y, ‖u (φ m) ((W.endAt (f k)).map (ε₀ (f k) * (ρ (φ m) + 3), y)) -
        g ((W.endAt (f k)).map (ε₀ (f k) * (ρ (φ m) + 3), y))‖ₑ ^ 4 ∂(N₀ (f k)).frame.volume)
          atTop (𝓝 0) := by
  obtain ⟨g, hg, hga, φ, hφ, h⟩ := QuaternionBundle.exists_tendsto_gauge_of_parts (J := J)
    hs.contMDiff.continuous (hρ.const_mul_atTop (by norm_num : (0 : ℝ) < 7 / 4)) ha ha₁ hu hlim
  refine ⟨g, hg, hga, φ, hφ, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hC k
  obtain ⟨c, hc⟩ := hB.exists_norm_slice_sub_le (f k) (η := (4 * (C + 1))⁻¹) (by positivity)
  have hsign (t : ℝ) : ε₀ (f k) * (ε₀ (f k) * t) = t := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hρφ := hρ.comp hφ.tendsto_atTop
  have hmid : ∀ᶠ m in atTop, max c 3 < ρ (φ m) + 3 ∧ ρ (φ m) + 3 < 7 / 4 * ρ (φ m) := by
    filter_upwards [hρφ.eventually_gt_atTop (max c 4)] with m hm
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hm
    dsimp at h1 h2
    exact ⟨max_lt (by linarith) (by linarith), by linarith⟩
  have hst (t : ℝ) (y : (N₀ (f k)).Slice) (ht : 3 < ε₀ (f k) * t) :
      s ((W.endAt (f k)).map (t, y)) ≤ ε₀ (f k) * t := by
    refine (hs.apply_map k (t, y) (((W.endAt (f k)).mem_source_map _).2 (by linarith))).trans_le ?_
    show PropertyP.lateTime (ε₀ (f k) * t - 1) ≤ _
    rw [PropertyP.lateTime_of_ge (by linarith)]
    linarith
  refine ⟨?_, h (W.toEnd (f k)).toEnd (N₀ (f k)).bundle (max c 3) (2 * C)
    (W.endAt (f k)).isIdentification (le_max_of_le_right (by norm_num))
    (fun t y ht => hst t y ((le_max_right _ _).trans_lt ht)) (fun t ht => ?_)
    (fun m => ε₀ (f k) * (ρ (φ m) + 3)) ?_⟩
  · filter_upwards [hmid] with m ⟨hm, hm'⟩
    have h1 := (le_max_right _ _).trans_lt (hm.trans_eq (hsign _).symm)
    exact QuaternionBundle.continuous_norm_slice_sub (W.toEnd (f k)).toEnd (three_pos.trans h1)
      (fun y => (hu (φ m) _ ((hst _ y h1).trans_lt ((hsign _).trans_lt hm'))).1) hg.1
  · have ht0 : 0 < ε₀ (f k) * t := three_pos.trans ((le_max_right _ _).trans_lt ht)
    exact hC.of_norm_sub_le (δ := (4 * (C + 1))⁻¹)
      (fun K hK => (hB.isConnection ha (f k)).1.memLp_restrict ∞ hK)
      ((W.toEnd (f k)).isConnection_slice ha ht0).1.stronglyMeasurable.aestronglyMeasurable
      (fun y => by exact_mod_cast hc t y ((le_max_left _ _).trans_lt ht)) (by
        rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ four_ne_zero]
        exact mul_inv_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) zero_le)
  · filter_upwards [hmid] with m hm
    exact (hsign (ρ (φ m) + 3)).symm ▸ hm

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R] [Finite η]
  [∀ i, SigmaCompactSpace (M i)]

/-- **Pairs which give near connections on long necks** are jointly equivalent. -/
theorem LongNeck.isJointlyEquivalent_of_frequently [∀ k, ConnectedSpace (K k).Slice]
    (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') (ha : F'.IsConnection a)
    (hb : F''.IsConnection b) (ha₁ : F'.IsConnection a₁) (hb₁ : F''.IsConnection b₁)
    {B B₁ : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {B' B₁' : ∀ k, (Sum.elim K N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : W'.IsAsymptotic a B) (hB' : W''.IsAsymptotic b B') (hBB' : ∀ k, B (.inl k) = B' (.inl k))
    (hB₁ : W'.IsAsymptotic a₁ B₁) (hB₁' : W''.IsAsymptotic b₁ B₁')
    (hBB₁' : ∀ k, B₁ (.inl k) = B₁' (.inl k))
    (hc : ∀ k, (K k).bundle.IsConnection (B (.inl k)) ∧ ∃ C, (K k).bundle.HasGap (B (.inl k)) C)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∃ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u ((X i).glue a b)) ((X i).glue a₁ b₁) δ) :
    W'.IsJointlyEquivalent W'' (a, b) (a₁, b₁) := by
  have hF₁ i := (hX i).isIdentification_left
  have hF₂ i := (hX i).isIdentification_right
  have hcon i := (X i).isConnection_glue (hF₁ i) (hF₂ i) ha hb
  have hcon₁ i := (X i).isConnection_glue (hF₁ i) (hF₂ i) ha₁ hb₁
  obtain ⟨⟨δ, hδ, hn⟩, δ', hδ', hn'⟩ := QuaternionBundle.Ends.AreMatched.exists_isNear_glue
    ⟨B, B', hB, hB', hBB'⟩ hr hX
  obtain ⟨⟨δ₁, hδ₁, hn₁⟩, δ₁', hδ₁', hn₁'⟩ := QuaternionBundle.Ends.AreMatched.exists_isNear_glue
    ⟨B₁, B₁', hB₁, hB₁', hBB₁'⟩ hr hX
  have hstep (n : ℕ) : ∃ i, ∃ U ∈ (F i).gaugeGroup, (n : ℝ) ≤ r i ∧
      eLpNorm (fun x => F'.gaugeTransform (U ∘ (X i).left) a x - a₁ x) 2
        (T'.volume.restrict {x | s x < 7 / 4 * r i}) ≤ 3 * ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) ∧
      eLpNorm (fun x => F''.gaugeTransform (U ∘ (X i).right) b x - b₁ x) 2
        (T''.volume.restrict {x | s' x < 7 / 4 * r i}) ≤ 3 * ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) := by
    have hε : (0 : ℝ≥0) < (n + 1 : ℝ≥0)⁻¹ := by positivity
    obtain ⟨i, ⟨U, hU, hclose⟩, h1, h2, h3⟩ := ((h _ hε).and_eventually
      ((hr.eventually_ge_atTop (n : ℝ)).and ((eventually_eLpNorm_half_le hF₁ hcon hcon₁ hδ hδ₁ hn
        hn₁ hε).and (eventually_eLpNorm_half_le (X := fun i => (X i).swap) hF₂ hcon hcon₁ hδ' hδ₁'
          hn' hn₁' hε)))).exists
    exact ⟨i, U, hU, h1, h2 U hU (hclose.eLpNorm_le 2 (by simp)),
      h3 U hU (hclose.eLpNorm_le 2 (by simp))⟩
  choose i U hU hri hL hR using hstep
  have hρ : Tendsto (fun n => r (i n)) atTop atTop :=
    tendsto_atTop_mono hri tendsto_natCast_atTop_atTop
  have hlim {f : ℕ → ℝ≥0∞} (hf : ∀ n : ℕ, f n ≤ 3 * ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0)) :
      Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 3 * (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
        ENNReal.tendsto_coe.2 (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      simpa using ENNReal.Tendsto.const_mul (a := 3) h2 (.inr (by simp))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) hf
  have hsmooth {n : ℕ} {x : L} (hx : s x < 7 / 4 * r (i n)) :
      F'.IsSmoothAt (U n ∘ (X (i n)).left) x ∧ ‖(U n ∘ (X (i n)).left) x‖ = 1 := by
    refine ⟨((hF₁ _).isSmoothAt_comp_iff ?_).2 ((hU n).1.isSmoothAt _), (hU n).2 _⟩
    rw [(X (i n)).isNeckHalf_left.source_eq]
    exact hx.trans (by linarith [(X (i n)).pos])
  have hsmooth' {n : ℕ} {x : R} (hx : s' x < 7 / 4 * r (i n)) :
      F''.IsSmoothAt (U n ∘ (X (i n)).right) x ∧ ‖(U n ∘ (X (i n)).right) x‖ = 1 := by
    refine ⟨((hF₂ _).isSmoothAt_comp_iff ?_).2 ((hU n).1.isSmoothAt _), (hU n).2 _⟩
    rw [(X (i n)).isNeckHalf_right.source_eq]
    exact hx.trans (by linarith [(X (i n)).pos])
  obtain ⟨g, hg, hga, φ, hφ, hgφ⟩ := exists_gauge_middle (f := Sum.inl) (hX (i 0)).isEndTime_left ha
    ha₁ hB (fun k => (hc k).2) hρ (fun n x => hsmooth) (hlim hL)
  obtain ⟨g', hg', hgb, ψ, hψ, hgψ⟩ := exists_gauge_middle (f := Sum.inl) (hX (i 0)).isEndTime_right
    hb hb₁ hB' (fun k => hBB' k ▸ (hc k).2) (hρ.comp hφ.tendsto_atTop) (fun n x => hsmooth')
      ((hlim hR).comp hφ.tendsto_atTop)
  refine ⟨g, hg, g', hg', ?_, hga, hgb⟩
  have key (k : η) : ∃ v : (K k).Slice → ℍ[ℝ], (∀ δ > 0, ∃ c, ∀ (t : ℝ) (y : (K k).Slice), c < t →
      ‖g ((W'.endAt (.inl k)).map (t, y)) - v y‖ ≤ δ) ∧ ∀ δ > 0, ∃ c, ∀ (t : ℝ)
        (y : (K k).Slice), c < -t → ‖g' ((W''.endAt (.inl k)).map (t, y)) - v y‖ ≤ δ := by
    obtain ⟨C, hC⟩ := (hc k).2
    obtain ⟨v, hv, ς, hgv, hgv'⟩ := hB.exists_neckLimit (d := 1) hB' ha hb (one_mem _)
      ((QuaternionBundle.gaugeTransform_one _).trans (hBB' k)) hC hg hg' (hga ▸ hB₁) (hgb ▸ hB₁')
      (hBB₁' k)
    refine ⟨v, ?_, hgv'⟩
    rcases Int.units_eq_one_or ς with rfl | rfl
    · simpa using hgv
    exfalso
    simp only [Pi.one_apply, one_mul, Units.neg_smul, one_smul, sub_neg_eq_add] at hgv
    obtain ⟨c, hc⟩ := hgv (1 / 2) one_half_pos
    obtain ⟨c', hc'⟩ := hgv' (1 / 2) one_half_pos
    have hρ' := (hρ.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
    let p (m : ℕ) (y : (K k).Slice) : L :=
      (W'.endAt (.inl k)).map (1 * (r (i (φ (ψ m))) + 3), y)
    let p' (m : ℕ) (y : (K k).Slice) : R :=
      (W''.endAt (.inl k)).map (-1 * (r (i (φ (ψ m))) + 3), y)
    have hp (m : ℕ) (y : (K k).Slice) :
        (X (i (φ (ψ m)))).left (p m y) = (X (i (φ (ψ m)))).right (p' m y) := by
      have hpos := (X (i (φ (ψ m)))).pos
      have h1 := (hX (i (φ (ψ m)))).apply_neck k (1 * (r (i (φ (ψ m))) + 3)) y
        ⟨by linarith, by linarith⟩
      rwa [show 1 * (r (i (φ (ψ m))) + 3) - (2 * r (i (φ (ψ m))) + 6) =
        -1 * (r (i (φ (ψ m))) + 3) by ring] at h1
    have h0 := false_of_tendsto (N := (K k).Slice) (μ := (K k).frame.volume) (v := v)
      (q := fun m y => U (φ (ψ m)) ((X (i (φ (ψ m)))).left (p m y))) (g := fun m y => g (p m y))
      (h := fun m y => g' (p' m y)) hv.2
    refine h0 ?_ ?_ (hψ.tendsto_atTop.eventually (hgφ k).1) ((hgφ k).2.comp hψ.tendsto_atTop) ?_
    · filter_upwards [hρ'.eventually_gt_atTop c] with m hm y
      exact hc _ y (by dsimp at hm; linarith)
    · filter_upwards [hρ'.eventually_gt_atTop c'] with m hm y
      exact hc' _ y (by dsimp at hm; linarith)
    · simp only [hp]
      exact (hgψ k).2
  intro δ hδ
  choose v hv hv' using key
  choose c hc using fun k => hv k (δ / 2) (half_pos hδ)
  choose c' hc' using fun k => hv' k (δ / 2) (half_pos hδ)
  obtain ⟨d, hd⟩ := (finite_range c).bddAbove
  obtain ⟨d', hd'⟩ := (finite_range c').bddAbove
  refine ⟨max d d', fun k t t' y ht ht' => ?_⟩
  have h1 := hc k t y ((hd ⟨k, rfl⟩).trans_lt ((le_max_left _ _).trans_lt ht))
  have h2 := hc' k t' y ((hd' ⟨k, rfl⟩).trans_lt ((le_max_right _ _).trans_lt ht'))
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v k y) _).trans
    ((add_le_add h1 h2).trans_eq (add_halves δ))

end FurtherProofs.InstantonKnot

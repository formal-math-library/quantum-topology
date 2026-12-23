/-
Averages of gauge transformations on the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Patches
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Patches
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.PushBound

/-!
# Averages over the moves

A gauge transformation on a set of the manifold over an orbifold need not be invariant under the
moves.  If the moves change it little, its average, divided by the norm, is a gauge transformation
on the orbifold.  If the first one nearly carries a connection to another, so does the average.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_average`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {W : Set (Cover I X)} {a : Finset (Move I X)}
  {h : Cover I X → ℍ[ℝ]}

omit [I.Boundaryless] in
/-- Moves keep the norms of sections. -/
theorem norm_along (m : Move I X) (u : Cover I X) : ‖F.along m h u‖ = ‖h (move m u)‖ := by
  rw [MetricBundle.along, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- Moves carry transforms of a connection to transforms. -/
theorem gaugeTransform_along {m : Move I X} {u : Cover I X} (hu : IsMatched m u)
    (hh : F.cover.IsDiffAt h (move m u)) :
    F.onCover.gaugeTransform (F.along m h) (A ∘ proj) u =
      F.onCover.gaugeTransform h (A ∘ proj) (move m u) := by
  ext i : 1
  have h1 : F.onCover.deriv i (F.along m h) u = F.onCover.deriv i h (move m u) :=
    F.deriv_along hu hh i
  simp only [InstantonKnot.QuaternionBundle.gaugeTransform_apply, Function.comp_apply,
    proj_move m hu.1, F.along_eq hu, h1]

/-- **The average of a gauge transformation over the moves.** -/
theorem exists_average (hW : IsUniformized W a) (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0) (hh : ∀ u ∈ W, F.cover.IsSmoothAt h u ∧ ‖h u‖ = 1)
    (hm : ∀ m ∈ a, ∀ u ∈ W, u ∈ regular → ‖h (move m u) - h u‖ ≤ 1 / 4) :
    ∃ w : X → ℍ[ℝ], (∀ x ∈ proj '' W, F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ ∀ u ∈ W, u ∈ regular →
      ‖F.gaugeTransform w A (proj u) - B (proj u)‖ ≤ 2 * ∑ m ∈ a,
        ‖F.onCover.gaugeTransform h (A ∘ proj) (move m u) - B (proj (move m u))‖ := by
  classical
  set c : ℝ := (a.card : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set S : Cover I X → ℍ[ℝ] := fun u => ∑ m : a, c • F.along m h u with hS
  have hmW {m : Move I X} (hm : m ∈ a) {u : Cover I X} (hu : u ∈ W) : move m u ∈ W :=
    hW.mapsTo hm hu
  have hal {m : Move I X} (hm : m ∈ a) {u : Cover I X} (hu : u ∈ W) :
      F.cover.IsSmoothAt (F.along m h) u ∧ ‖F.along m h u‖ = 1 :=
    ⟨F.isSmoothAt_along (hh _ (hmW hm hu)).1 (hW.subset_source hm hu),
      (norm_along m u).trans (hh _ (hmW hm hu)).2⟩
  have hr {m : Move I X} (hm : m ∈ a) {u : Cover I X} (hu : u ∈ W) (hur : u ∈ regular) :
      IsMatched m u := ⟨hW.subset_source hm hu, .inl hur⟩
  -- the moves change the section little at singular points too
  have hd {k m : Move I X} (hk : k ∈ a) (hm' : m ∈ a) {u : Cover I X} (hu : u ∈ W) :
      ‖F.along k h u - F.along m h u‖ ≤ 1 / 2 := by
    have h1 : ContinuousAt (fun u => ‖F.along k h u - F.along m h u‖) u :=
      InstantonKnot.MetricBundle.continuousAt_norm_sub (hal hk hu).1 (hal hm' hu).1
    have : (𝓝[(regular : Set (Cover I X))] u).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (dense_regular u)
    refine le_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := regular))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.isOpen.mem_nhds hu)]
      with v hv hvW
    rw [F.along_eq (hr hk hvW hv), F.along_eq (hr hm' hvW hv),
      ← sub_sub_sub_cancel_right _ _ (h v)]
    exact (norm_sub_le _ _).trans ((add_le_add (hm k hk v hvW hv) (hm m hm' v hvW hv)).trans_eq
      (by norm_num))
  -- the average
  have key {u : Cover I X} (hu : u ∈ W) := by
    have ha : (a.card : ℝ) ≠ 0 := by
      obtain ⟨m, hm, -⟩ := hW.surjOn hu ⟨hu, rfl⟩
      exact_mod_cast (Finset.card_pos.2 ⟨m, hm⟩).ne'
    exact InstantonKnot.QuaternionBundle.norm_defect_average_le (F := F.onCover) (A := A ∘ proj)
      (B := B ∘ proj) (w := fun (_ : a) _ => c) (f := fun m => F.along m h) (x := u) le_rfl
      (hA _) (hB _) (fun _ => contMDiff_const) (fun _ => hc0)
      (.of_forall fun _ => by simp [hc, ha]) (fun m _ => hal m.2 hu)
      fun k m _ _ => hd k.2 m.2 hu
  set w₀ : Cover I X → ℍ[ℝ] := fun u => ‖S u‖⁻¹ • S u with hw₀
  have hs {u : Cover I X} (hu : u ∈ W) : F.cover.IsSmoothAt w₀ u ∧ ‖w₀ u‖ = 1 := by
    obtain ⟨h1, h2, -⟩ := key hu
    refine ⟨(InstantonKnot.QuaternionBundle.isSmoothAt_inv_norm_smul (F := F.onCover) h1 h2).2, ?_⟩
    have h3 : S u ≠ 0 := h2
    simp [hw₀, norm_smul, h3]
  -- it is constant on the fibres
  have h1 {u : Cover I X} (hu : u ∈ W) (hur : u ∈ regular) :
      S u = ∑ᶠ v ∈ W ∩ proj ⁻¹' {proj u}, c • h v := by
    have h2 : W ∩ proj ⁻¹' {proj u} = ((fun m => move m u) '' a : Set (Cover I X)) := by
      refine (hW.surjOn hu).antisymm ?_
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨hmW hm hu, proj_move m (hW.subset_source hm hu)⟩
    rw [h2, finsum_mem_image (hW.injOn hu hur), finsum_mem_coe_finset, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun m _ => by rw [F.along_eq (hr m.2 hu hur)]
  have h2 {u v : Cover I X} (hu : u ∈ W) (hv : v ∈ W) (huv : proj u = proj v) : w₀ u = w₀ v := by
    refine F.eq_of_proj_eq hW.isOpen (fun w hw => (hs hw).1) (fun w hw z hz hwz => ?_) hu hv huv
    have hz' : z ∈ regular := by
      rw [← lift_mem_regular_iff, ← hwz, lift_mem_regular_iff]
      exact hw.2
    rw [hw₀]
    simp only [h1 hw.1 hw.2, h1 hz hz', hwz]
  set w : X → ℍ[ℝ] := fun x => if h : ∃ u ∈ W, proj u = x then w₀ h.choose else 1 with hw
  have hwW {u : Cover I X} (hu : u ∈ W) : w (proj u) = w₀ u := by
    have h : ∃ v ∈ W, proj v = proj u := ⟨u, hu, rfl⟩
    exact (dif_pos h).trans (h2 h.choose_spec.1 hu h.choose_spec.2)
  have hwe {u : Cover I X} (hu : u ∈ W) : w ∘ proj =ᶠ[𝓝 u] w₀ := by
    filter_upwards [hW.isOpen.mem_nhds hu] with v hv using hwW hv
  have hws {u : Cover I X} (hu : u ∈ W) : F.IsSmoothAt w (proj u) :=
    MetricBundle.isSmoothAt_proj.2 ((hs hu).1.congr_of_eventuallyEq (hwe hu))
  refine ⟨w, ?_, fun u hu hur => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hws hu, (hwW hu).symm ▸ (hs hu).2⟩
  have h3 : F.onCover.defect (A ∘ proj) (B ∘ proj) (w ∘ proj) u =
      F.onCover.defect (A ∘ proj) (B ∘ proj) w₀ u := by
    ext i : 1
    simp only [InstantonKnot.QuaternionBundle.defect_apply,
      InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq (hwe hu), (hwe hu).eq_of_nhds]
  have h4 : ‖(w ∘ proj) u‖ = 1 := (congrArg norm (hwW hu)).trans (hs hu).2
  rw [gaugeTransform_proj (hws hu).isDiffAt A, ← Function.comp_apply (f := B),
    InstantonKnot.QuaternionBundle.norm_gaugeTransform_sub h4, h3]
  refine (key hu).2.2.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  have h5 : (InstantonKnot.MetricBundle.trivial T.cover ℝ).gradient (fun _ => c) u = 0 := by
    ext i
    rw [InstantonKnot.MetricBundle.gradient_apply, InstantonKnot.MetricBundle.deriv_trivial,
      frameDeriv_fun_const]
    rfl
  simp only [h5, norm_zero, Finset.sum_const_zero, zero_mul, add_zero]
  rw [← Finset.sum_coe_sort a]
  refine Finset.sum_le_sum fun m _ => (mul_le_of_le_one_left (norm_nonneg _)
    (Nat.cast_inv_le_one _)).trans_eq ?_
  rw [← InstantonKnot.QuaternionBundle.norm_gaugeTransform_sub (hal m.2 hu).2,
    gaugeTransform_along (hr m.2 hu hur) (hh _ (hmW m.2 hu)).1.isDiffAt, Function.comp_apply,
    proj_move _ (hW.subset_source m.2 hu)]

/-- Norms which are continuous on an open set are measurable there. -/
theorem aestronglyMeasurable_indicator_enorm {V Y : Type*} [NormedAddCommGroup V]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} {O : Set Y}
    (hO : IsOpen O) {f : Y → V} (hf : ∀ y ∈ O, ContinuousAt (fun y => ‖f y‖) y) :
    AEStronglyMeasurable (O.indicator fun y => ‖f y‖ₑ) μ := by
  refine (aestronglyMeasurable_indicator_iff hO.measurableSet).2 ?_
  have h1 : ContinuousOn (fun y => ‖f y‖) O := fun y hy => (hf y hy).continuousWithinAt
  simpa only [enorm_norm] using
    (h1.aestronglyMeasurable hO.measurableSet).enorm.aestronglyMeasurable

/-- **Moves keep the Lebesgue norms of transforms** of a connection. -/
theorem eLpNorm_gaugeTransform_along_le [MeasurableSpace E] [BorelSpace E] (hA : F.IsConnection A)
    {m : Move I X} {O O' : Set (Cover I X)} (hO : IsOpen O) (hO' : IsOpen O')
    (hm : O ⊆ (move m).source) (hmO : MapsTo (move m) O O')
    (hh : ∀ u ∈ O', F.cover.IsSmoothAt h u ∧ ‖h u‖ = 1) (p : ℝ≥0∞) :
    eLpNorm (F.onCover.gaugeTransform (F.along m h) (A ∘ proj)) p (T.cover.volume.restrict O) ≤
      eLpNorm (F.onCover.gaugeTransform h (A ∘ proj)) p (T.cover.volume.restrict O') := by
  set G : Cover I X → ℝ≥0∞ := O'.indicator fun y => ‖F.onCover.gaugeTransform h (A ∘ proj) y‖ₑ
  have hG : AEStronglyMeasurable G T.cover.volume :=
    aestronglyMeasurable_indicator_enorm hO' fun y hy =>
      ((isConnection_comp_proj_iff.2 hA).isSmoothAt_gaugeTransform
        (eventually_of_mem (hO'.mem_nhds hy) hh)).1.continuousAt_norm
  have h2 := T.isIdentification_move m
  have h4 : AEStronglyMeasurable G ((T.cover.volume.restrict ((move m).source ∩ regular)).map
    (move m)) := h2.map_restrict.symm ▸ hG.restrict
  have hr := measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular
  have h3 : T.cover.volume.restrict O ≤ T.cover.volume.restrict ((move m).source ∩ regular) := by
    refine (Measure.restrict_mono hm le_rfl).trans_eq (Measure.restrict_congr_set ?_)
    filter_upwards [hr] with y hy
    exact propext ⟨fun h => ⟨h, not_not.1 hy⟩, fun h => h.1⟩
  calc eLpNorm (F.onCover.gaugeTransform (F.along m h) (A ∘ proj)) p (T.cover.volume.restrict O)
      ≤ eLpNorm (fun y => G (move m y)) p (T.cover.volume.restrict O) := by
        refine eLpNorm_mono_enorm_ae ((ae_restrict_iff' hO.measurableSet).2 ?_)
        filter_upwards [hr] with y hy hyO
        rw [enorm_eq_self, gaugeTransform_along ⟨hm hyO, .inl (not_not.1 hy)⟩
          (hh _ (hmO hyO)).1.isDiffAt]
        exact (indicator_of_mem (f := fun y => ‖F.onCover.gaugeTransform h (A ∘ proj) y‖ₑ)
          (hmO hyO)).ge
    _ ≤ eLpNorm G p ((T.cover.volume.restrict ((move m).source ∩ regular)).map (move m)) :=
        (eLpNorm_mono_measure _ h3).trans_eq (eLpNorm_map_measure h4 h2.aemeasurable).symm
    _ ≤ eLpNorm G p T.cover.volume :=
        eLpNorm_mono_measure _ (h2.map_restrict.trans_le Measure.restrict_le_self)
    _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict hO'.measurableSet, eLpNorm_enorm]

/-- **The average of a gauge transformation which nearly carries a connection to another**, in the
Lebesgue spaces. -/
theorem eLpNorm_le_of_average [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
    (hW : IsUniformized W a) (hA : F.IsConnection A) (hB : F.IsConnection B) {w : X → ℍ[ℝ]}
    (hw : ∀ x ∈ proj '' W, F.IsSmoothAt w x ∧ ‖w x‖ = 1)
    (hh : ∀ u ∈ W, F.cover.IsSmoothAt h u ∧ ‖h u‖ = 1)
    (hwh : ∀ u ∈ W, u ∈ regular → ‖F.gaugeTransform w A (proj u) - B (proj u)‖ ≤ 2 * ∑ m ∈ a,
      ‖F.onCover.gaugeTransform h (A ∘ proj) (move m u) - B (proj (move m u))‖)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (F.gaugeTransform w A - B) p (T.volume.restrict (proj '' W)) ≤ a.card * (2 *
      eLpNorm (fun u => F.onCover.gaugeTransform h (A ∘ proj) u - B (proj u)) p
        (T.cover.volume.restrict W)) := by
  have hO : IsOpen (proj '' W : Set X) := isOpenMap_proj W hW.isOpen
  have h1 : AEStronglyMeasurable ((proj '' W).indicator fun x =>
      ‖(F.gaugeTransform w A - B) x‖ₑ) T.volume :=
    aestronglyMeasurable_indicator_enorm hO fun x hx => MetricBundle.continuousAt_norm_sub
      (hA.isSmoothAt_gaugeTransform (eventually_of_mem (hO.mem_nhds hx) hw)).1 (hB.1.isSmoothAt x)
  have h2 : AEStronglyMeasurable (W.indicator fun u =>
      ‖F.onCover.gaugeTransform h (A ∘ proj) u - B (proj u)‖ₑ) T.cover.volume :=
    aestronglyMeasurable_indicator_enorm hW.isOpen fun u hu =>
      InstantonKnot.MetricBundle.continuousAt_norm_sub
        ((isConnection_comp_proj_iff.2 hA).isSmoothAt_gaugeTransform
          (eventually_of_mem (hW.isOpen.mem_nhds hu) hh)).1
            ((isConnection_comp_proj_iff.2 hB).1.isSmoothAt u)
  have h3 := MetricFrame.eLpNorm_le_of_le_sum hW h1
    (h2.aemeasurable.const_mul 2).aestronglyMeasurable (fun x hx => indicator_of_notMem hx _)
    (fun u hu hur => ?_) hp
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hO.measurableSet, eLpNorm_enorm] at h3
    refine h3.trans (mul_le_mul' le_rfl ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := 2)
      (g := W.indicator fun u => ‖F.onCover.gaugeTransform h (A ∘ proj) u - B (proj u)‖ₑ)
      (ae_of_all _ fun u => by simp) p).trans_eq ?_))
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hW.isOpen.measurableSet, eLpNorm_enorm]
    rfl
  · rw [indicator_of_mem (mem_image_of_mem _ hu), ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hwh u hu hur)).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [indicator_of_mem (hW.mapsTo hm hu), ofReal_norm]

/-- Changes of gauge and transition functions. -/
private theorem norm_mul_inv_sub_mul_inv {p q p' q' : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq' : ‖q'‖ = 1) :
    ‖p' * q'⁻¹ - p * q⁻¹‖ = ‖p⁻¹ * p' - q⁻¹ * q'‖ := by
  have h0 {z : ℍ[ℝ]} (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
  have h1 : p' * q'⁻¹ - p * q⁻¹ = p * (p⁻¹ * p' - q⁻¹ * q') * q'⁻¹ := by
    rw [mul_sub, sub_mul, mul_inv_cancel_left₀ (h0 hp), mul_assoc p, mul_assoc q⁻¹,
      mul_inv_cancel₀ (h0 hq'), mul_one]
  rw [h1, norm_mul, norm_mul, norm_inv, hp, hq', inv_one, mul_one, one_mul]

/-- **Gauges on the manifold over an orbifold** in which two connections are close to each other,
and whose transition functions under the moves are close to each other too. -/
theorem exists_gauge_of_transition [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [BorelSpace X] (hW : IsUniformized W a) (hA : F.IsConnection A) (hB : F.IsConnection B)
    {u v : Cover I X → ℍ[ℝ]} (hu : ∀ z ∈ W, F.cover.IsSmoothAt u z ∧ ‖u z‖ = 1)
    (hv : ∀ z ∈ W, F.cover.IsSmoothAt v z ∧ ‖v z‖ = 1)
    (hm : ∀ m ∈ a, ∀ z ∈ W, ‖(u z)⁻¹ * F.along m u z - (v z)⁻¹ * F.along m v z‖ ≤ 1 / 4) :
    ∃ w : X → ℍ[ℝ], (∀ x ∈ proj '' W, F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm (F.gaugeTransform w A - B) p (T.volume.restrict (proj '' W)) ≤ a.card * (2 *
        eLpNorm (F.onCover.gaugeTransform u (A ∘ proj) - F.onCover.gaugeTransform v (B ∘ proj)) p
          (T.cover.volume.restrict W)) := by
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  have hi {z : Cover I X} (hz : z ∈ W) : F.onCover.IsSmoothAt (fun z => (v z)⁻¹) z :=
    InstantonKnot.QuaternionBundle.isSmoothAt_inv (hv z hz).1 (h0 (hv z hz).2)
  have h3 {z : Cover I X} (hz : z ∈ W) :
      ‖F.onCover.gaugeTransform (fun z => u z * (v z)⁻¹) (A ∘ proj) z - B (proj z)‖ =
        ‖F.onCover.gaugeTransform u (A ∘ proj) z - F.onCover.gaugeTransform v (B ∘ proj) z‖ :=
    (InstantonKnot.QuaternionBundle.norm_gaugeTransform_sub (B := B ∘ proj)
      (by simp [(hu z hz).2, (hv z hz).2])).trans
        (InstantonKnot.QuaternionBundle.norm_defect_mul_inv (hu z hz).1 (hu z hz).2 (hv z hz).1
          (hv z hz).2)
  have hs (z) (hz : z ∈ W) : F.cover.IsSmoothAt (fun z => u z * (v z)⁻¹) z ∧
      ‖u z * (v z)⁻¹‖ = 1 :=
    ⟨InstantonKnot.QuaternionBundle.isSmoothAt_mul (hu z hz).1 (hi hz),
      by simp [(hu z hz).2, (hv z hz).2]⟩
  obtain ⟨w, hw, hwp⟩ := exists_average hW hA.2 hB.2 hs fun m hm' z hz hzr => by
    have h1 := hm m hm' z hz
    have h2 : IsMatched m z := ⟨hW.subset_source hm' hz, .inl hzr⟩
    rw [F.along_eq h2, F.along_eq h2] at h1
    exact (norm_mul_inv_sub_mul_inv (hu z hz).2 (hv _ (hW.mapsTo hm' hz)).2).trans_le h1
  refine ⟨w, hw, fun p hp => (eLpNorm_le_of_average hW hA hB hw hs hwp hp).trans_eq ?_⟩
  rw [eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem hW.isOpen.measurableSet fun z hz => h3 hz)]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle

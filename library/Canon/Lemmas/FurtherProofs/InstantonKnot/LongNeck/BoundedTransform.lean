/-
Connections with bounded transforms on both halves of longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Tame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ExtendGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitsBefore
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Join
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Bounded transforms on long necks

On manifolds with longer and longer necks let connections have bounded transforms on both halves,
with one bound.  Then they have bounded transforms on the whole, again with one bound.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_norm_gaugeTransform_le`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section Patch

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {σ : M → ℝ}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]} {c h K : ℝ}

/-- **Bounded transforms of both halves which nearly agree on a thin slab** give one of the whole
manifold. -/
private theorem exists_norm_gaugeTransform_le_of_halves (hσ : T.IsNeckTime σ)
    (hA : ∀ x i, (A x i).re = 0) (h0 : 0 < h)
    (hu : ∀ y, σ y < c + h → (F.IsSmoothAt u y ∧ ‖u y‖ = 1) ∧ ‖F.gaugeTransform u A y‖ ≤ K)
    (hv : ∀ y, c - h < σ y → (F.IsSmoothAt v y ∧ ‖v y‖ = 1) ∧ ‖F.gaugeTransform v A y‖ ≤ K)
    (huv : ∀ y, |σ y - c| < h → ‖u y - v y‖ ≤ 1 / 2) :
    ∃ g ∈ F.gaugeGroup, ∀ y, ‖F.gaugeTransform g A y‖ ≤ 2 * K + 4 / h := by
  have hσc := hσ.contMDiff.continuous
  -- the partition of unity
  set p : ℝ → ℝ := fun t => Real.smoothTransition ((c - t) / h + 1 / 2)
  have hps : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub contDiff_id).div_const h).add contDiff_const)
  have hp1 {t : ℝ} (ht : t ≤ c - h / 2) : p t = 1 := Real.smoothTransition.one_of_one_le (by
    have h1 : h / 2 / h ≤ (c - t) / h := div_le_div_of_nonneg_right (by linarith) h0.le
    rw [div_right_comm, div_self h0.ne'] at h1
    linarith)
  have hp0 {t : ℝ} (ht : c + h / 2 ≤ t) : p t = 0 := Real.smoothTransition.zero_of_nonpos (by
    have h1 : (c - t) / h ≤ -(h / 2) / h := div_le_div_of_nonneg_right (by linarith) h0.le
    rw [neg_div, div_right_comm, div_self h0.ne'] at h1
    linarith)
  have hpd (t : ℝ) : |deriv p t| ≤ 2 / h := by
    have h1 : HasDerivAt (fun t => (c - t) / h + 1 / 2) (-1 / h) t :=
      (((hasDerivAt_id t).const_sub c).div_const h).add_const _
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((c - t) / h + 1 / 2)).hasDerivAt.comp t h1
    rw [show deriv p t = _ from h2.deriv, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos h0,
      mul_one_div]
    gcongr
    rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
    exact Real.deriv_smoothTransition_le_two _
  set w : Bool → M → ℝ := fun b y => cond b (p (σ y)) (1 - p (σ y)) with hw
  have hpσ : ContMDiff I 𝓘(ℝ) ∞ fun y => p (σ y) := hps.comp_contMDiff hσ.contMDiff
  have hwl : tsupport (w true) ⊆ {y | σ y ≤ c + h / 2} :=
    closure_minimal (fun y hy => le_of_not_ge fun h' => hy (hp0 h'))
      (isClosed_le hσc continuous_const)
  have hwr : tsupport (w false) ⊆ {y | c - h / 2 ≤ σ y} :=
    closure_minimal (fun y hy => le_of_not_ge fun h' => hy (sub_eq_zero.2 (hp1 h').symm))
      (isClosed_le continuous_const hσc)
  have h01 (b : Bool) (y : M) : 0 ≤ w b y := by
    cases b
    · exact sub_nonneg.2 (Real.smoothTransition.le_one _)
    · exact Real.smoothTransition.nonneg _
  have h1 (b : Bool) (y : M) (hy : y ∈ tsupport (w b)) :
      (F.IsSmoothAt (cond b u v) y ∧ ‖(cond b u v) y‖ = 1) ∧
        ‖F.gaugeTransform (cond b u v) A y‖ ≤ K := by
    cases b
    · exact hv y (by linarith [show c - h / 2 ≤ σ y from hwr hy])
    · exact hu y (by linarith [show σ y ≤ c + h / 2 from hwl hy])
  have h2 (y : M) (hy : y ∈ tsupport (w true) ∩ tsupport (w false)) : ‖u y - v y‖ ≤ 1 / 2 :=
    huv y (abs_lt.2 ⟨by linarith [show c - h / 2 ≤ σ y from hwr hy.2],
      by linarith [show σ y ≤ c + h / 2 from hwl hy.1]⟩)
  have h3 {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) : ‖(1 : ℍ[ℝ])⁻¹ * 1 - a⁻¹ * b‖ = ‖a - b‖ := by
    have h0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
    rw [inv_one, one_mul, show 1 - a⁻¹ * b = a⁻¹ * (a - b) by rw [mul_sub, inv_mul_cancel₀ h0],
      norm_mul, norm_inv, ha, inv_one, one_mul]
  obtain ⟨g, hg⟩ := exists_section_of_pieces (F := F) (S := univ) (w := w) (A := A) (B := 0)
    (δ := 1 / 2) (u := fun b => cond b u v) (v := fun _ _ => 1) hA (fun _ _ => rfl) (fun b => ⟨by
      cases b
      · exact contMDiff_const.sub hpσ
      · exact hpσ, h01 b⟩) (fun y => by simp [hw])
    (fun b y _ hy => ⟨(h1 b y hy).1, isSmooth_one.isSmoothAt y, norm_one⟩) le_rfl
    fun a b y _ hy => (h3 (h1 a y hy.1).1.2).trans_le (by
      cases a <;> cases b
      · simp
      · exact (norm_sub_rev _ _).trans_le (h2 y hy.symm)
      · exact h2 y hy
      · simp)
  have h4 (b : Bool) (y : M) : ‖(MetricBundle.trivial T ℝ).gradient (w b) y‖ ≤ 2 / h := by
    have hpd' := hps.differentiable (by simp)
    cases b
    · refine (hσ.norm_gradient_comp_le (p := fun t => 1 - p t) ((hpd' _).const_sub 1)).trans ?_
      rw [deriv_const_sub, abs_neg]
      exact hpd _
    · exact (hσ.norm_gradient_comp_le (hpd' _)).trans (hpd _)
  refine ⟨g, ⟨MetricBundle.isSmooth_iff.2 fun y => (hg y trivial).1.1,
    fun y => (hg y trivial).1.2⟩, fun y => ?_⟩
  have h5 := (hg y trivial).2
  rw [Pi.zero_apply, sub_zero] at h5
  refine h5.trans ?_
  have h6 : F.gaugeTransform (fun _ => 1) (0 : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) = 0 :=
    gaugeTransform_one 0
  have h7 (b : Bool) : w b y * ‖F.gaugeTransform (cond b u v) A y‖ ≤ w b y * K := by
    by_cases hy : y ∈ tsupport (w b)
    · exact mul_le_mul_of_nonneg_left (h1 b y hy).2 (h01 b y)
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  have h8 : w true y * K + w false y * K = K := by
    rw [← add_mul, show w true y + w false y = 1 by simp [hw], one_mul]
  have h9 := h7 true
  have h10 := h7 false
  have h11 := h4 true y
  have h12 := h4 false y
  simp only [h6, Pi.zero_apply, sub_zero, Fintype.sum_bool]
  have h13 : 4 / h = 2 * ((2 / h + 2 / h) * (1 / 2)) := by ring
  rw [h13, ← mul_add]
  gcongr
  linarith

end Patch

section Held

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Gauge transformations which are held at the ends** have bounded derivatives. -/
private theorem exists_held [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless] [T2Space M]
    (W : F.Ends N ε) {c : κ → ℝ} (hc : ∀ k, 2 ≤ c k)
    {w : M → ℍ[ℝ]} (hw : ∀ x, (∀ k, x ∈ (W.endAt k).map.target → W.time x ≤ c k) →
      F.IsSmoothAt w x ∧ ‖w x‖ = 1) :
    ∃ u ∈ F.gaugeGroup, (∃ K : ℝ, ∀ x, ‖F.gaugeTransform u 0 x‖ ≤ K) ∧ ∀ k t y, 2 ≤ ε k * t →
      u ((W.endAt k).map (t, y)) = w ((W.endAt k).map (ε k * c k, y)) := by
  obtain ⟨u, hu, huw⟩ := exists_mem_gaugeGroup_held (Φ := W.toEnd) W.isEndSystem hc hw
  refine ⟨u, hu, ?_, fun k => (huw k).2⟩
  choose D hD using fun k => (isCompact_range
    ((isConnection_zero (F := (N k).bundle)).gaugeTransform (huw k).1).1.continuous_norm).bddAbove
  obtain ⟨D', hD'⟩ := (finite_range D).bddAbove
  obtain ⟨K, hK⟩ := (W.isEndSystem.isCompact_le 2).exists_bound_of_continuousOn
    ((isConnection_zero (F := F)).gaugeTransform hu).1.continuous_norm.continuousOn
  refine ⟨max K D', fun x => ?_⟩
  rcases le_or_gt (W.time x) 2 with hx | hx
  · exact ((norm_norm _).symm.trans_le (hK x hx)).trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (two_pos.trans hx)
    have h1 : 2 < ε k * p.1 := hx.trans_eq (W.isEndSystem.apply_map k p hp)
    have h2 : u ∘ (W.endAt k).map =ᶠ[𝓝 p] fun q => w ((W.endAt k).map (ε k * c k, q.2)) := by
      have h3 : Continuous fun q : ℝ × (N k).Slice => ε k * q.1 := by fun_prop
      filter_upwards [(isOpen_lt continuous_const h3).mem_nhds h1] with q hq
        using (huw k).2 q.1 q.2 (le_of_lt hq)
    have h3 := (W.toEnd k).gaugeTransform_map_eq (A := 0) (a := 0) hp (huw k).1.1 h2
      (norm_eq_zero.1 ((norm_liftForm _).trans norm_zero)).symm
    exact (congrArg norm h3).trans_le ((norm_liftForm _).trans_le (((hD k ⟨p.2, rfl⟩).trans
      (hD' ⟨k, rfl⟩)).trans (le_max_right _ _)))

end Held

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]

/-- Gauge transformations carried along an identification. -/
private theorem carried_gauge {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I₁ L n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L M}
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {u : L → ℍ[ℝ]} {x : L}
    (hx : x ∈ j.source) (hu : F'.IsSmoothAt u x) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.IsSmoothAt (u ∘ j.symm) (j x) ∧
      F.gaugeTransform (u ∘ j.symm) A (j x) = F'.gaugeTransform u (A ∘ j) x := by
  have h1 := j.map_source hx
  have h2 := j.left_inv hx
  refine ⟨(h.symm.isSmoothAt_comp_iff h1).2 (h2.symm ▸ hu), PiLp.ext fun i => ?_⟩
  have h3 := h.symm.deriv_comp h1 (f := u) (h2.symm ▸ hu.isDiffAt) i
  rw [h2] at h3
  rw [gaugeTransform_apply, gaugeTransform_apply, h3, Function.comp_apply, Function.comp_apply, h2]

variable {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ}

/-- **Bounded transforms of the halves of a long neck** which nearly agree on a thin slab. -/
private theorem LongNeck.exists_mem_gaugeGroup {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
    (X : LongNeck T' s T'' s' T r) (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hr : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right) {A : M → FormSpace}
    (hA : ∀ x i, (A x i).re = 0) {u : L → ℍ[ℝ]} {v : R → ℍ[ℝ]} {a h K : ℝ} (h0 : 0 < h)
    (ha : h ≤ a) (har : a + h ≤ 2 * r)
    (hu : ∀ x, s x < a + h → (F'.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧
      ‖F'.gaugeTransform u (A ∘ X.left) x‖ ≤ K)
    (hv : ∀ x, s' x < 2 * r - a + h → (F''.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧
      ‖F''.gaugeTransform v (A ∘ X.right) x‖ ≤ K)
    (huv : ∀ x, |s x - a| < h → ‖u x - v (X.right.symm (X.left x))‖ ≤ 1 / 2) :
    ∃ g ∈ F.gaugeGroup, ∀ y, ‖F.gaugeTransform g A y‖ ≤ 2 * K + 4 / h := by
  have h1 {y : M} (hy : X.time y < a - r + h) :
      ∃ x ∈ X.left.source, X.left x = y ∧ s x = X.time y + r := by
    have h2 : y ∈ X.left.target := by
      rw [X.isNeckHalf_left.target_eq]
      exact hy.trans_le (by linarith)
    have h3 := X.left.map_target h2
    have h4 := X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq ▸ h3)
    rw [X.left.right_inv h2] at h4
    exact ⟨_, h3, X.left.right_inv h2, by linarith⟩
  have h2 {y : M} (hy : a - r - h < X.time y) :
      ∃ x ∈ X.right.source, X.right x = y ∧ s' x = r - X.time y := by
    have h2 : y ∈ X.right.target := by
      rw [X.isNeckHalf_right.target_eq]
      show -X.time y < r
      linarith
    have h3 := X.right.map_target h2
    have h4 := X.isNeckHalf_right.apply_eq _ (X.isNeckHalf_right.source_eq ▸ h3)
    rw [X.right.right_inv h2] at h4
    exact ⟨_, h3, X.right.right_inv h2, by linarith⟩
  refine exists_norm_gaugeTransform_le_of_halves (c := a - r) (u := u ∘ X.left.symm)
    (v := v ∘ X.right.symm) X.isNeckTime hA h0 (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨x, hx, rfl, hsx⟩ := h1 hy
    obtain ⟨⟨h3, h4⟩, h5⟩ := hu x (by linarith)
    obtain ⟨h6, h7⟩ := carried_gauge hl hx h3 A
    refine ⟨⟨h6, ?_⟩, h7 ▸ h5⟩
    rwa [Function.comp_apply, X.left.left_inv hx]
  · obtain ⟨x, hx, rfl, hsx⟩ := h2 hy
    obtain ⟨⟨h3, h4⟩, h5⟩ := hv x (by linarith)
    obtain ⟨h6, h7⟩ := carried_gauge hr hx h3 A
    refine ⟨⟨h6, ?_⟩, h7 ▸ h5⟩
    rwa [Function.comp_apply, X.right.left_inv hx]
  · obtain ⟨x, hx, rfl, hsx⟩ := h1 (by linarith [(abs_lt.1 hy).2])
    rw [Function.comp_apply, Function.comp_apply, X.left.left_inv hx]
    refine huv x ?_
    rwa [hsx, show X.time (X.left x) + r - a = X.time (X.left x) - (a - r) by ring]

/-- The transform by a product. -/
private theorem norm_gaugeTransform_mul_le {n : ℕ} {T : MetricFrame I₁ L n} {F : QuaternionBundle T}
    {u v : L → ℍ[ℝ]} {x : L} (hu : F.IsSmoothAt u x) (hu1 : ‖u x‖ = 1) (hv : v ∈ F.gaugeGroup)
    (A : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖F.gaugeTransform (u * v) A x‖ ≤ ‖F.gaugeTransform u A x‖ + ‖F.gaugeTransform v 0 x‖ := by
  have h1 := norm_gaugeTransform_sub_gaugeTransform (F := F) (hv.2 x) (F.gaugeTransform u A) 0
  rw [Pi.zero_apply, sub_zero] at h1
  rw [gaugeTransform_mul_apply hu.isDiffAt (hv.1.isDiffAt x) (norm_ne_zero_iff.1 (by
    rw [hu1]
    exact one_ne_zero)), ← h1]
  exact norm_le_norm_sub_add _ _

/-- The part of an end system before a time. -/
private theorem mem_beforeOn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {η κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F'.Ends N ε} {f : η → κ} (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) {t : ℝ}
    (ht : 3 < t) {x : L} (hx : s x + 3 < t) : x ∈ W.beforeOn (range f) t := by
  rintro _ ⟨k, rfl⟩ ⟨h1, h2⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt (f k)).map.source, (W.endAt (f k)).map p = x :=
    ⟨_, (W.endAt (f k)).map.map_target h1, (W.endAt (f k)).map.right_inv h1⟩
  have h3 : W.time ((W.endAt (f k)).map p) = ε (f k) * p.1 := W.isEndSystem.apply_map (f k) p hp
  have h4 : s ((W.endAt (f k)).map p) = PropertyP.lateTime (ε (f k) * p.1 - 1) :=
    hs.apply_map k p hp
  have h5 : t ≤ ε (f k) * p.1 := h2.trans_eq h3
  rw [h4, PropertyP.lateTime_of_ge (by linarith)] at hx
  linarith

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [I₁.Boundaryless]

/-- Bounded transforms are tame. -/
private theorem isTame_of_norm_le {ι : Type*} {l : Filter ι} {B : ι → L → FormSpace}
    {w : ι → L → ℍ[ℝ]} {U : Set L} {C : ℝ} {x : L} (hU : U ∈ 𝓝 x)
    (h : ∀ᶠ i in l, ∀ y ∈ U, (F'.IsSmoothAt (w i) y ∧ ‖w i y‖ = 1) ∧
      ‖F'.gaugeTransform (w i) (B i) y‖ ≤ C) : F'.IsTame l B w x := by
  obtain ⟨V, hV, hV'⟩ := T'.volume.finiteAt_nhds x
  set O := interior (U ∩ V)
  have hO : IsOpen O := isOpen_interior
  have h1 : T'.volume O ≠ ⊤ := ((measure_mono (interior_subset.trans inter_subset_right)).trans_lt
    hV').ne
  refine ⟨O, interior_mem_nhds.2 (inter_mem hU hV), T'.volume O ^ (5 : ℝ≥0∞).toReal⁻¹ *
    ENNReal.ofReal C, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) h1)
      ENNReal.ofReal_ne_top, h.mono fun i hi => ⟨fun y hy => (hi y (interior_subset hy).1).1, ?_⟩⟩
  refine (eLpNorm_le_of_ae_bound ((ae_restrict_mem hO.measurableSet).mono fun y hy =>
    (hi y (interior_subset hy).1).2)).trans_eq ?_
  rw [Measure.restrict_apply_univ]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [I₂.Boundaryless] [T2Space L]
  [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- **Bounded transforms on long necks.**  If connections have bounded transforms on both halves of
longer and longer necks, with one bound, then they have bounded transforms on the whole, with one
bound. -/
theorem LongNeck.exists_norm_gaugeTransform_le (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') {S : ∀ i, Set (M i → FormSpace)}
    (hS : ∀ i, ∀ A ∈ S i, (F i).IsConnection A)
    (hl : ∃ C : ℝ, ∀ᶠ i in l, ∀ A ∈ S i, ∀ B B', (X i).HasHalves F' F'' A B B' →
      F'.IsBoundedOn (W'.beforeOn (range Sum.inl) (2 * r i - C)) B C)
    (hl' : ∃ C : ℝ, ∀ᶠ i in l, ∀ A ∈ S i, ∀ B B', (X i).HasHalves F' F'' A B B' →
      F''.IsBoundedOn (W''.beforeOn (range Sum.inl) (2 * r i - C)) B' C) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ A ∈ S i, ∃ g ∈ (F i).gaugeGroup, ∀ x,
      ‖(F i).gaugeTransform g A x‖ ≤ C := by
  by_contra! h
  obtain ⟨i, hi, h⟩ := exists_seq_of_frequently fun n : ℕ => h n
  choose A hA h using h
  choose B B' hB using fun n => exists_hasHalves (X := X (i n)) (hX (i n)).isIdentification_left
    (hX (i n)).isIdentification_right (hS _ _ (hA n))
  obtain ⟨C₁, h₁⟩ := hl
  obtain ⟨C₂, h₂⟩ := hl'
  set C := max 0 (max C₁ C₂)
  have hC : 0 ≤ C := le_max_left _ _
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hri : Tendsto (fun n => r (i n)) (hyperfilter ℕ) atTop := hr.comp hi
  set a := C + 5
  have hu : ∀ᶠ n in hyperfilter ℕ, ∃ u : L → ℍ[ℝ], ∀ x, s x + 3 < 2 * r (i n) - C →
      (F'.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ‖F'.gaugeTransform u (B n) x‖ ≤ C := by
    filter_upwards [hi.eventually h₁, hri.eventually_gt_atTop (C + 3)] with n hn hn'
    exact ((hn _ (hA n) _ _ (hB n)).mono (W'.beforeOn_mono (by linarith)) hC₁).imp fun u hu x hx =>
      hu x (mem_beforeOn (hX (i n)).isEndTime_left (by linarith) hx)
  have hv : ∀ᶠ n in hyperfilter ℕ, ∃ v : R → ℍ[ℝ], ∀ x, s' x + 3 < 2 * r (i n) - C →
      (F''.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧ ‖F''.gaugeTransform v (B' n) x‖ ≤ C := by
    filter_upwards [hi.eventually h₂, hri.eventually_gt_atTop (C + 3)] with n hn hn'
    exact ((hn _ (hA n) _ _ (hB n)).mono (W''.beforeOn_mono (by linarith)) hC₂).imp
      fun v hv x hx => hv x (mem_beforeOn (hX (i n)).isEndTime_right (by linarith) hx)
  obtain ⟨u, hu⟩ := hu.choice
  obtain ⟨v, hv⟩ := hv.choice
  -- the gauge transformations of the right half on the left half
  set v' : ℕ → L → ℍ[ℝ] := fun n x => v n ((X (i n)).right.symm ((X (i n)).left x))
  have hv' : ∀ᶠ n in hyperfilter ℕ, ∀ x, |s x - a| < 2 →
      (F'.IsSmoothAt (v' n) x ∧ ‖v' n x‖ = 1) ∧ ‖F'.gaugeTransform (v' n) (B n) x‖ ≤ C := by
    filter_upwards [hv, hri.eventually_gt_atTop (C + 5)] with n hn hn' x hx
    obtain ⟨h3, h4⟩ := abs_lt.1 hx
    have h5 : (X (i n)).left x ∈ (X (i n)).left.target := by
      refine (X (i n)).left.map_source ?_
      rw [(X (i n)).isNeckHalf_left.source_eq]
      exact (show s x < 2 * r (i n) by linarith)
    have h6 := (X (i n)).left_symm_left (x := x) (by linarith)
    set x' := (X (i n)).right.symm ((X (i n)).left x) with hx'
    have h7 : s' x' = 2 * r (i n) - s x :=
      (X (i n)).time_right_symm_left (by linarith) (by linarith)
    have h8 : (X (i n)).left x ∈ (X (i n)).right.target := by
      have h9 := (X (i n)).isNeckHalf_left.apply_eq x (by linarith)
      rw [(X (i n)).isNeckHalf_right.target_eq]
      exact (show -(X (i n)).time ((X (i n)).left x) < r (i n) by linarith)
    have h9 : (X (i n)).right x' = (X (i n)).left x := (X (i n)).right.right_inv h8
    set j := (X (i n)).right.trans (X (i n)).left.symm
    have hj : F''.toMetricBundle.IsIdentification F'.toMetricBundle j :=
      (hX (i n)).isIdentification_right.trans (hX (i n)).isIdentification_left.symm
    have h10 : x' ∈ j.source := ⟨(X (i n)).right.map_target h8,
      (congrArg (· ∈ (X (i n)).left.target) h9).mpr h5⟩
    have h11 : j x' = x := (congrArg (X (i n)).left.symm h9).trans h6
    obtain ⟨⟨h12, h13⟩, h14⟩ := hn x' (by linarith)
    obtain ⟨h15, h16⟩ := carried_gauge hj h10 h12 (B n)
    rw [h11] at h15 h16
    refine ⟨⟨h15, h13⟩, (congrArg norm (h16.trans (gaugeTransform_apply_congr (v n) ?_))).trans_le
      h14⟩
    rw [Function.comp_apply, h11, ((hB n).eventuallyEq_left x (by linarith)).eq_of_nhds,
      ((hB n).eventuallyEq_right x' (by linarith)).eq_of_nhds, Function.comp_apply,
      Function.comp_apply, h9]
  have hu' : ∀ᶠ n in hyperfilter ℕ, ∀ x, |s x - a| < 2 →
      (F'.IsSmoothAt (u n) x ∧ ‖u n x‖ = 1) ∧ ‖F'.gaugeTransform (u n) (B n) x‖ ≤ C := by
    filter_upwards [hu, hri.eventually_gt_atTop (C + 5)] with n hn hn' x hx
    exact hn x (by linarith [(abs_lt.1 hx).2])
  have hs : Continuous s := (X (i 0)).isNeckTime_left.contMDiff.continuous
  have hU (x : L) (hx : |s x - a| < 2) : {x | |s x - a| < 2} ∈ 𝓝 x :=
    (isOpen_lt (hs.sub continuous_const).abs continuous_const).mem_nhds hx
  have hcompact : IsCompact {x | |s x - a| ≤ 1} := by
    refine (W'.isEndSystem.isCompact_le (a + 4)).of_isClosed_subset
      (isClosed_le (hs.sub continuous_const).abs continuous_const) fun x hx => ?_
    obtain ⟨h3, h4⟩ := abs_le.1 (mem_ofPred.1 hx)
    obtain ⟨k, t, y, -, -, h5, h6⟩ := (hX (i 0)).isEndTime_left.exists_map_eq
      (Φ := fun k => (W'.toEnd k).toEnd) W'.isEndSystem (x := x) (by linarith)
    exact (show W'.time x ≤ a + 4 by linarith)
  obtain ⟨Z, hZ, hq⟩ := exists_forall_norm_transition_sub_le (F := F') (l := hyperfilter ℕ) (A := B)
    (u := v') (v := u) hcompact
    (fun x hx => isTame_of_norm_le (hU x (lt_of_le_of_lt hx one_lt_two)) hv')
    (fun x hx => isTame_of_norm_le (hU x (lt_of_le_of_lt hx one_lt_two)) hu')
    (fun n => (hB n).isConnection_left) (ε := 1 / 4) (by norm_num)
  replace hZ : ∀ᶠ n in hyperfilter ℕ, n ∈ Z := hZ
  obtain ⟨m, hmZ, hum, hvm, hum', hvm', hrm⟩ := (hZ.and (hu.and (hv.and (hu'.and (hv'.and
    (hri.eventually_gt_atTop (C + 5))))))).exists
  -- one pair of gauge transformations is held on the necks
  obtain ⟨g, hg, ⟨K₁, hK₁⟩, hgu⟩ := exists_held W' (c := Sum.elim (fun _ => a + 3) fun _ => 2)
    (w := fun x => (u m x)⁻¹) (by
      rintro (k | k)
      · exact (show 2 ≤ a + 3 by linarith)
      · exact le_rfl) fun x hx => by
    have h3 : s x ≤ a := by
      by_contra! h3
      obtain ⟨k, t, y, h4, rfl, h5, h6⟩ := (hX (i 0)).isEndTime_left.exists_map_eq
        (Φ := fun k => (W'.toEnd k).toEnd) W'.isEndSystem (x := x) (by linarith)
      have h7 := hx (.inl k) ((W'.endAt (.inl k)).map.map_source
        (((W'.endAt (.inl k)).mem_source_map (t, y)).2 (three_pos.trans h4)))
      linarith [h7.trans_eq (Sum.elim_inl _ _ _)]
    obtain ⟨⟨h4, h5⟩, -⟩ := hum x (by linarith)
    exact ⟨isSmoothAt_inv h4 (norm_ne_zero_iff.1 (h5.trans_ne one_ne_zero)), by simp [h5]⟩
  obtain ⟨g', hg', ⟨K₂, hK₂⟩, hgv⟩ := exists_held W''
    (c := Sum.elim (fun _ => 2 * r (i m) + 3 - a) fun _ => 2) (w := fun x => (v m x)⁻¹) (by
      rintro (k | k)
      · exact (show 2 ≤ 2 * r (i m) + 3 - a by linarith)
      · exact le_rfl) fun x hx => by
    have h3 : s' x ≤ 2 * r (i m) - a := by
      by_contra! h3
      obtain ⟨k, t, y, h4, rfl, h5, h6⟩ := (hX (i 0)).isEndTime_right.exists_map_eq
        (Φ := fun k => (W''.toEnd k).toEnd) W''.isEndSystem (x := x) (by linarith)
      have h7 := hx (.inl k) ((W''.endAt (.inl k)).map.map_source
        (((W''.endAt (.inl k)).mem_source_map (t, y)).2 (three_pos.trans h4)))
      linarith [h7.trans_eq (Sum.elim_inl _ _ _)]
    obtain ⟨⟨h4, h5⟩, -⟩ := hvm x (by linarith)
    exact ⟨isSmoothAt_inv h4 (norm_ne_zero_iff.1 (h5.trans_ne one_ne_zero)), by simp [h5]⟩
  obtain ⟨h₀, hh₀, hqm⟩ : ∃ h₀ > 0, ∀ k t (y : (K k).Slice), |t - (a + 3)| < h₀ →
      ‖(v' m ((W'.endAt (.inl k)).map (t, y)))⁻¹ * u m ((W'.endAt (.inl k)).map (t, y)) -
        (v' m ((W'.endAt (.inl k)).map (a + 3, y)))⁻¹ *
          u m ((W'.endAt (.inl k)).map (a + 3, y))‖ ≤ 1 / 4 := by
    have h3 (k : η) : ∀ᶠ t in 𝓝 (a + 3), ∀ y ∈ (univ : Set (K k).Slice),
        ‖(v' m ((W'.endAt (.inl k)).map (t, y)))⁻¹ * u m ((W'.endAt (.inl k)).map (t, y)) -
          (v' m ((W'.endAt (.inl k)).map (a + 3, y)))⁻¹ *
            u m ((W'.endAt (.inl k)).map (a + 3, y))‖ ≤ 1 / 4 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      set e := (W'.endAt (.inl k)).map
      set f : ℝ × (K k).Slice → ℍ[ℝ] := (fun x => (v' m x)⁻¹ * u m x) ∘ e
      have h4 : (a + 3, y) ∈ e.source := ((W'.endAt (.inl k)).mem_source_map (a + 3, y)).2
        (show 0 < 1 * (a + 3) by linarith)
      have h5 : s (e (a + 3, y)) = a := by
        refine ((hX (i 0)).isEndTime_left.apply_map k _ h4).trans ?_
        change PropertyP.lateTime (1 * (a + 3) - 1) = a
        rw [PropertyP.lateTime_of_ge (by linarith)]
        ring
      have h6 : |s (e (a + 3, y)) - a| < 2 := by
        rw [h5, sub_self, abs_zero]
        exact two_pos
      obtain ⟨⟨h7, h8⟩, -⟩ := hvm' _ h6
      have h9 : (K k).bundle.cylinder.IsSmoothAt f (a + 3, y) :=
        ((W'.endAt (.inl k)).isIdentification.isSmoothAt_comp_iff h4).2 (isSmoothAt_mul
          (isSmoothAt_inv h7 (norm_ne_zero_iff.1 (h8.trans_ne one_ne_zero))) (hum' _ h6).1.1)
      have h10 : (K k).bundle.cylinder.IsSmoothAt (fun p => f (a + 3, p.2)) (a + 3, y) :=
        MetricBundle.IsSmoothAt.comp_time (F := (K k).bundle.toMetricBundle) (f := f)
          (ρ := fun _ => a + 3) h9 contDiff_const
      have h11 := (h9.add (h10.smul (contMDiffAt_const (c := (-1 : ℝ))))).continuousAt_norm
      have h12 : ‖f (a + 3, y) + (-1 : ℝ) • f (a + 3, y)‖ < 1 / 4 := by simp
      filter_upwards [h11.eventually (gt_mem_nhds h12)] with p hp
      rw [neg_one_smul, ← sub_eq_add_neg] at hp
      exact le_of_lt hp
    obtain ⟨h₀, hh₀, h4⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h3)
    exact ⟨h₀, hh₀, fun k t y ht => h4 ht k y trivial⟩
  set δ := min h₀ 1
  have hδ : 0 < δ := lt_min hh₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨n, hnZ, hun, hvn, hun', hvn', hrn, hn⟩ := (hZ.and (hu.and (hv.and (hu'.and (hv'.and
    ((hri.eventually_gt_atTop (C + 5)).and
      (hnat.eventually_ge_atTop (2 * (C + max K₁ K₂) + 4 / δ)))))))).exists
  obtain ⟨f, hf, hfA⟩ := (X (i n)).exists_mem_gaugeGroup (hX (i n)).isIdentification_left
    (hX (i n)).isIdentification_right (hS _ _ (hA n)).2 (u := u n * g) (v := v n * g')
    (K := C + max K₁ K₂) hδ (a := a) (by linarith) (by linarith) (fun x hx => by
      obtain ⟨⟨h3, h4⟩, h5⟩ := hun x (by linarith)
      have h6 : F'.gaugeTransform (u n) (A n ∘ (X (i n)).left) x =
          F'.gaugeTransform (u n) (B n) x := gaugeTransform_apply_congr _
        ((hB n).eventuallyEq_left x (by linarith)).eq_of_nhds.symm
      refine ⟨⟨isSmoothAt_mul h3 (hg.1.isSmoothAt x), ?_⟩, (norm_gaugeTransform_mul_le h3 h4 hg
        _).trans (add_le_add (h6 ▸ h5) ((hK₁ x).trans (le_max_left _ _)))⟩
      rw [Pi.mul_apply, norm_mul, h4, hg.2, one_mul]) (fun x hx => by
      obtain ⟨⟨h3, h4⟩, h5⟩ := hvn x (by linarith)
      have h6 : F''.gaugeTransform (v n) (A n ∘ (X (i n)).right) x =
          F''.gaugeTransform (v n) (B' n) x := gaugeTransform_apply_congr _
        ((hB n).eventuallyEq_right x (by linarith)).eq_of_nhds.symm
      refine ⟨⟨isSmoothAt_mul h3 (hg'.1.isSmoothAt x), ?_⟩, (norm_gaugeTransform_mul_le h3 h4 hg'
        _).trans (add_le_add (h6 ▸ h5) ((hK₂ x).trans (le_max_right _ _)))⟩
      rw [Pi.mul_apply, norm_mul, h4, hg'.2, one_mul]) fun x hx => by
      obtain ⟨h3, h4⟩ := abs_lt.1 hx
      obtain ⟨k, t, y, ht, rfl, h5, h6⟩ := (hX (i n)).exists_map_eq (x := x) (by linarith)
        (by linarith)
      set x₀ := (W'.endAt (.inl k)).map (a + 3, y)
      set x := (W'.endAt (.inl k)).map (t, y)
      have h7 : g x = (u m x₀)⁻¹ := (hgu (.inl k) t y (show 2 ≤ 1 * t by linarith)).trans
        (congrArg (fun c => (u m ((W'.endAt (.inl k)).map (c, y)))⁻¹) (one_mul (a + 3)))
      have h8 : v' m x₀ = v m ((W''.endAt (.inl k)).map (a + 3 - (2 * r (i m) + 6), y)) := by
        refine congrArg (v m) ?_
        change (X (i m)).right.symm ((X (i m)).left ((W'.endAt (.inl k)).map (a + 3, y))) = _
        rw [(hX (i m)).apply_neck k (a + 3) y ⟨by linarith, by linarith⟩]
        refine (X (i m)).swap.left_symm_left ?_
        refine ((hX (i m)).isEndTime_right.apply_map k _ (((W''.endAt (.inl k)).mem_source_map
          (a + 3 - (2 * r (i m) + 6), y)).2 (show 0 < -1 * (a + 3 - (2 * r (i m) + 6)) by
            linarith))).trans_lt ?_
        change PropertyP.lateTime (-1 * (a + 3 - (2 * r (i m) + 6)) - 1) < _
        rw [PropertyP.lateTime_of_ge (by linarith)]
        linarith
      have h9 : g' ((X (i n)).right.symm ((X (i n)).left x)) = (v' m x₀)⁻¹ := by
        rw [h6, h8]
        refine (hgv (.inl k) _ y (show 2 ≤ -1 * (t - (2 * r (i n) + 6)) by linarith)).trans
          (congrArg (fun c => (v m ((W''.endAt (.inl k)).map (c, y)))⁻¹) ?_)
        change -1 * (2 * r (i m) + 3 - a) = _
        ring
      have h10 : s x₀ = a := by
        refine ((hX (i m)).isEndTime_left.apply_map k _ (((W'.endAt (.inl k)).mem_source_map
          (a + 3, y)).2 (show 0 < 1 * (a + 3) by linarith))).trans ?_
        change PropertyP.lateTime (1 * (a + 3) - 1) = a
        rw [PropertyP.lateTime_of_ge (by linarith)]
        ring
      have h11 : ‖u m x₀‖ = 1 := (hum x₀ (by linarith)).1.2
      have h12 : ‖v' n x‖ = 1 := (hvn' x (hx.trans (by linarith))).1.2
      have h13 : u n x * (u m x₀)⁻¹ - v' n x * (v' m x₀)⁻¹ =
          v' n x * ((v' n x)⁻¹ * u n x - (v' m x₀)⁻¹ * u m x₀) * (u m x₀)⁻¹ := by
        have h14 : u m x₀ ≠ 0 := norm_ne_zero_iff.1 (h11.trans_ne one_ne_zero)
        have h15 : v' n x ≠ 0 := norm_ne_zero_iff.1 (h12.trans_ne one_ne_zero)
        rw [mul_sub, sub_mul, mul_inv_cancel_left₀ h15, ← mul_assoc, mul_inv_cancel_right₀ h14]
      rw [Pi.mul_apply, Pi.mul_apply, h7, h9]
      change ‖u n x * (u m x₀)⁻¹ - v' n x * (v' m x₀)⁻¹‖ ≤ 1 / 2
      rw [h13, norm_mul, norm_mul, norm_inv, h11, h12, inv_one, mul_one, one_mul]
      have h16 := hq n hnZ m hmZ x (hx.le.trans hδ1)
      have h17 := hqm k t y (by
        rw [show t - (a + 3) = s x - a by rw [h5]; ring]
        exact hx.trans_le (min_le_left _ _))
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h16 h17).trans_eq
        (by norm_num))
  obtain ⟨x, hx⟩ := h n f hf
  linarith [hfA x]

end FurtherProofs.InstantonKnot

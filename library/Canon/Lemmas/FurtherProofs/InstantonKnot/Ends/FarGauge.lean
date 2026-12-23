/-
Gauge transformations which are defined far out on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.EndClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature

/-!
# Gauge transformations far out

A gauge transformation far out on the ends of a four-manifold need not extend to the manifold.  But
it is the product of one which does and of gauge transformations of the slices: before some time it
is replaced by its value at this time.  So a connection has given limits if this is true in some
gauge which is defined far out.

## Main results

* `FurtherProofs.InstantonKnot.exists_gauge_eq_mul`,
  `FurtherProofs.InstantonKnot.exists_farGauge`: the product.
* `FurtherProofs.InstantonKnot.exists_norm_gaugeTransform_le_of_far`: bounded transforms.
* `FurtherProofs.InstantonKnot.exists_isConnection_continued`: connections on the manifold from
  connections on the cylinders.
* `FurtherProofs.InstantonKnot.exists_isConnection_eq`: connections which are constant far out.
* `FurtherProofs.InstantonKnot.mem_withLimits_of_far`: connections with given limits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Time

/-- A change of the time which stays at `r` up to the time `r + 1`. -/
private def lateStart (r t : ℝ) : ℝ := r + (t - r) * Real.smoothTransition (t - r - 1)

private theorem contDiff_lateStart (r : ℝ) : ContDiff ℝ ∞ (lateStart r) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t - r := contDiff_id.sub contDiff_const
  exact contDiff_const.add (h.mul (Real.smoothTransition.contDiff.comp (h.sub contDiff_const)))

private theorem lateStart_of_le {r t : ℝ} (h : t ≤ r + 1) : lateStart r t = r := by
  rw [lateStart, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private theorem lateStart_of_ge {r t : ℝ} (h : r + 2 ≤ t) : lateStart r t = t := by
  rw [lateStart, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

private theorem le_lateStart (r t : ℝ) : r ≤ lateStart r t := by
  rcases le_or_gt t (r + 1) with h | h
  · exact (lateStart_of_le h).ge
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- Sections over the cylinder with another time. -/
theorem MetricBundle.IsSmoothAt.comp_time {f : ℝ × N → V} {ρ : ℝ → ℝ} {p : ℝ × N}
    (hf : F.cylinder.IsSmoothAt f (ρ p.1, p.2)) (hρ : ContDiff ℝ ∞ ρ) :
    F.cylinder.IsSmoothAt (fun q => f (ρ q.1, q.2)) p := by
  have hk := T.mem_source_index p.2
  refine (MetricBundle.isSmoothAt_iff (F := F.cylinder) (k := T.index p.2) hk).2 ?_
  exact ContMDiffAt.comp (f := fun q : ℝ × N => (ρ q.1, q.2)) p
    ((MetricBundle.isSmoothAt_iff (F := F.cylinder) (x := (ρ p.1, p.2)) (k := T.index p.2) hk).1 hf)
      ((hρ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

/-- The slices of sections over the cylinder. -/
theorem MetricBundle.isSmooth_slice_of_isSmoothAt {f : ℝ × N → V} {t : ℝ}
    (hf : ∀ y, F.cylinder.IsSmoothAt f (t, y)) : F.IsSmooth fun y => f (t, y) :=
  MetricBundle.isSmooth_iff.2 fun y => by
    have hk := T.mem_source_index y
    refine (MetricBundle.isSmoothAt_iff hk).2 ?_
    exact ContMDiffAt.comp (f := fun y : N => (t, y)) y
      ((MetricBundle.isSmoothAt_iff (F := F.cylinder) (x := (t, y)) (k := T.index y) hk).1 (hf y))
        (contMDiffAt_const.prodMk contMDiffAt_id)

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Φ : κ → F.End J}

/-- One-forms of the slices have the same norm on the cylinder. -/
theorem norm_liftForm (b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ‖liftForm b‖ = ‖b‖ := by
  simp [liftForm, PiLp.norm_eq_of_L2, Fin.sum_univ_succ]

/-- Gauge transformations far out are products of gauge transformations of the manifold and of the
slices. -/
theorem exists_gauge_eq_mul (h : IsEndSystem τ fun k => (Φ k).toEnd) {w : M → ℍ[ℝ]} {t : ℝ}
    (hw : ∀ x, t < τ x → F.IsSmoothAt w x ∧ ‖w x‖ = 1) :
    ∃ g ∈ F.gaugeGroup, ∃ (v : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ]) (R : ℝ), max t 0 ≤ R ∧
      ∀ k, v k ∈ (Φ k).bundle.gaugeGroup ∧ ∀ p, R < (Φ k).toEnd.sign * p.1 →
        g ((Φ k).toEnd.map p) = w ((Φ k).toEnd.map p) * v k p.2 := by
  classical
  set r := max t 0 + 1
  have hr0 : 0 < r := by positivity
  have hrt : t < r := (le_max_left t 0).trans_lt (lt_add_one _)
  have hsq (k : κ) (s : ℝ) : (Φ k).toEnd.sign * ((Φ k).toEnd.sign * s) = s := by
    rw [← mul_assoc, (Φ k).toEnd.sign_mul_self, one_mul]
  have hmem {k : κ} {s : ℝ} (hs : 0 < s) (y : (Φ k).toEnd.Slice) :
      ((Φ k).toEnd.sign * s, y) ∈ (Φ k).toEnd.map.source :=
    ((Φ k).toEnd.mem_source_map _).2 (by rwa [hsq])
  have hwQ {k : κ} {s : ℝ} (hs : r ≤ s) (y : (Φ k).toEnd.Slice) :=
    hw ((Φ k).toEnd.map ((Φ k).toEnd.sign * s, y)) (by
      rw [h.apply_map k _ (hmem (hr0.trans_le hs) y), hsq]
      exact hrt.trans_le hs)
  have hws {k : κ} {s : ℝ} (hs : r ≤ s) (y : (Φ k).toEnd.Slice) :
      (Φ k).bundle.toMetricBundle.cylinder.IsSmoothAt (w ∘ (Φ k).toEnd.map)
        ((Φ k).toEnd.sign * s, y) :=
    ((Φ k).isIdentification.isSmoothAt_comp_iff (hmem (hr0.trans_le hs) y)).2 (hwQ hs y).1
  set v : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ] := fun k y =>
    (w ((Φ k).toEnd.map ((Φ k).toEnd.sign * r, y)))⁻¹
  have hv (k : κ) : v k ∈ (Φ k).bundle.gaugeGroup := inv_mem_gaugeGroup
    ⟨MetricBundle.isSmooth_slice_of_isSmoothAt fun y => hws le_rfl y, fun y => (hwQ le_rfl y).2⟩
  set f : ∀ k, ℝ × (Φ k).toEnd.Slice → ℍ[ℝ] := fun k p => w ((Φ k).toEnd.map
    ((Φ k).toEnd.sign * lateStart r ((Φ k).toEnd.sign * p.1), p.2)) * v k p.2
  obtain ⟨g₀, hg₀⟩ := h.exists_map_eq_apply f
  set g : M → ℍ[ℝ] := fun x => if τ x < r + 1 then 1 else g₀ x
  have hg (k : κ) (p) (hp : p ∈ (Φ k).toEnd.map.source) : g ((Φ k).toEnd.map p) = f k p := by
    show (if τ _ < r + 1 then (1 : ℍ[ℝ]) else g₀ _) = _
    rw [h.apply_map k p hp]
    split_ifs with h1
    · have h2 := (hwQ (k := k) le_rfl p.2).2
      show _ = w _ * (w _)⁻¹
      rw [lateStart_of_le h1.le, mul_inv_cancel₀ (norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero))]
    · exact hg₀ k p hp
  refine ⟨g, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x => ?_⟩, v, r + 2, ?_, fun k =>
    ⟨hv k, fun p hp => ?_⟩⟩
  · rcases lt_or_ge (τ x) (r + 1) with hx | hx
    · refine (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      exact if_pos hy
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (by linarith)
      have h1 : (Φ k).bundle.cylinder.IsSmoothAt (fun q => (w ∘ (Φ k).toEnd.map)
          ((Φ k).toEnd.sign * lateStart r ((Φ k).toEnd.sign * q.1), q.2)) p :=
        (hws (le_lateStart r _) p.2).comp_time (F := (Φ k).bundle.toMetricBundle)
          (contDiff_const.mul ((contDiff_lateStart r).comp (contDiff_const.mul contDiff_id)))
      have h2 : (Φ k).bundle.cylinder.IsSmooth fun q => v k q.2 :=
        fun i => ((hv k).1 i).comp contMDiff_snd.contMDiffOn fun _ hq => hq
      refine ((Φ k).isIdentification.isSmoothAt_comp_iff hp).1
        ((isSmoothAt_mul h1 (h2.isSmoothAt p)).congr_of_eventuallyEq ?_)
      filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hg k q hq
  · rcases lt_or_ge (τ x) (r + 1) with hx | hx
    · exact (congrArg _ (if_pos hx)).trans norm_one
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (by linarith)
      rw [hg k p hp, norm_mul, (hv k).2 p.2, mul_one]
      exact (hwQ (le_lateStart _ _) p.2).2
  · linarith
  · have hp0 : 0 < (Φ k).toEnd.sign * p.1 := by linarith
    rw [hg k p (((Φ k).toEnd.mem_source_map p).2 hp0)]
    show w _ * _ = _
    rw [lateStart_of_ge hp.le, ← mul_assoc, (Φ k).toEnd.sign_mul_self, one_mul]

variable {A B : M → FormSpace} {w : M → ℍ[ℝ]} {t R C : ℝ}

/-- **Gauge transformations far out** are products of gauge transformations of the manifold and of
the slices.  So they may be replaced by such a gauge transformation `g` of the manifold, if the
connections of the slices are replaced by their transforms by `v k`. -/
theorem exists_farGauge (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hw : ∀ x, t < τ x → F.IsSmoothAt w x ∧ ‖w x‖ = 1) :
    ∃ g ∈ F.gaugeGroup, ∃ v : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ], (∀ k, v k ∈ (Φ k).bundle.gaugeGroup) ∧
      ∃ R, max t 0 ≤ R ∧ ∀ k (A : M → FormSpace) (b) (p : ℝ × (Φ k).toEnd.Slice),
        R < (Φ k).toEnd.sign * p.1 → ‖F.gaugeTransform g A ((Φ k).toEnd.map p) -
          liftForm ((Φ k).bundle.gaugeTransform (v k) b p.2)‖ =
            ‖F.gaugeTransform w A ((Φ k).toEnd.map p) - liftForm (b p.2)‖ := by
  obtain ⟨g, hg, v, R, hR, hv⟩ := exists_gauge_eq_mul h hw
  obtain ⟨V, hV⟩ := h.exists_map_eq_apply fun k p => v k p.2
  obtain ⟨htR, hR0⟩ := max_le_iff.1 hR
  refine ⟨g, hg, v, fun k => (hv k).1, R, hR, fun k A b p hpR => ?_⟩
  have hp := ((Φ k).toEnd.mem_source_map p).2 (hR0.trans_lt hpR)
  have hpτ := (h.apply_map k p hp).symm ▸ hpR
  have hVp : V ∘ (Φ k).toEnd.map =ᶠ[𝓝 p] fun q => v k q.2 := by
    filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hV k q hq
  have hV1 : ‖V ((Φ k).toEnd.map p)‖ = 1 := (congrArg _ (hV k p hp)).trans ((hv k).1.2 p.2)
  have hgV : g =ᶠ[𝓝 ((Φ k).toEnd.map p)] w * V := by
    filter_upwards [(Φ k).toEnd.map.open_target.mem_nhds ((Φ k).toEnd.map.map_source hp),
      (isOpen_lt continuous_const h.contMDiff.continuous).mem_nhds hpτ] with y hy hy'
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (Φ k).toEnd.map.source, (Φ k).toEnd.map q = y :=
      ⟨_, (Φ k).toEnd.map.map_target hy, (Φ k).toEnd.map.right_inv hy⟩
    rw [Pi.mul_apply, hV k q hq]
    exact (hv k).2 q ((h.apply_map k q hq).symm ▸ hy')
  have hwp := hw _ (htR.trans_lt hpτ)
  rw [gaugeTransform_congr hgV, gaugeTransform_mul_apply hwp.1.isDiffAt
    ((Φ k).isSmoothAt_of_eventuallyEq hp (hv k).1.1 hVp).isDiffAt
    (norm_ne_zero_iff.1 (hwp.2.trans_ne one_ne_zero)),
    ← (Φ k).gaugeTransform_map_eq (A := fun _ => liftForm (b p.2)) hp (hv k).1.1 hVp rfl]
  exact norm_gaugeTransform_sub_gaugeTransform hV1 _ _

variable [FiniteDimensional ℝ E]

/-- **Bounded transforms.**  It is enough that the connection is bounded in a gauge which is defined
far out. -/
theorem exists_norm_gaugeTransform_le_of_far [I.Boundaryless] [J.Boundaryless] [T2Space M]
    [Finite κ] (h : IsEndSystem τ fun k => (Φ k).toEnd) (hA : F.IsConnection A)
    (hw : ∀ x, t < τ x → (F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ ‖F.gaugeTransform w A x‖ ≤ C) :
    ∃ g ∈ F.gaugeGroup, ∃ K, ∀ x, ‖F.gaugeTransform g A x‖ ≤ K := by
  obtain ⟨g, hg, v, hv, R, hR, hgv⟩ := exists_farGauge h fun x hx => (hw x hx).1
  obtain ⟨htR, hR0⟩ := max_le_iff.1 hR
  choose D hD using fun k => (isCompact_range
    ((isConnection_zero (F := (Φ k).bundle)).gaugeTransform (hv k)).1.continuous_norm).bddAbove
  obtain ⟨D', hD'⟩ := (finite_range D).bddAbove
  obtain ⟨K, hK⟩ := (h.isCompact_le R).exists_bound_of_continuousOn
    (hA.gaugeTransform hg).1.continuous_norm.continuousOn
  refine ⟨g, hg, max K (C + D'), fun x => ?_⟩
  rcases le_or_gt (τ x) R with hx | hx
  · exact ((norm_norm _).symm.trans_le (hK x hx)).trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (hR0.trans_lt hx)
    have h1 := hgv k A 0 p (h.apply_map k p hp ▸ hx)
    have h2 : liftForm ((0 : (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) p.2) = 0 :=
      norm_eq_zero.1 ((norm_liftForm _).trans norm_zero)
    rw [h2, sub_zero] at h1
    refine ((norm_le_norm_sub_add _ _).trans (add_le_add (h1.trans_le (hw _
      (htR.trans_lt hx)).2) ?_)).trans (le_max_right _ _)
    exact (norm_liftForm _).trans_le ((hD k ⟨p.2, rfl⟩).trans (hD' ⟨k, rfl⟩))

/-- **Connections which are continued over the ends** by connections on the cylinders. -/
theorem exists_isConnection_continued (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hA : F.IsConnection A) {D : ∀ k, ℝ × (Φ k).toEnd.Slice → FormSpace}
    (hD : ∀ k, (Φ k).bundle.cylinder.IsConnection (D k)) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hAD : ∀ k p, a < (Φ k).toEnd.sign * p.1 → (Φ k).toEnd.sign * p.1 ≤ c →
      D k p = A ((Φ k).toEnd.map p)) : ∃ B, F.IsConnection B ∧ (∀ x, τ x ≤ c → B x = A x) ∧
        ∀ k p, a < (Φ k).toEnd.sign * p.1 → B ((Φ k).toEnd.map p) = D k p := by
  classical
  obtain ⟨B₀, hB₀⟩ := h.exists_map_eq_apply D
  set B : M → FormSpace := fun x => if τ x ≤ c then A x else B₀ x
  have hB (k : κ) (p : ℝ × (Φ k).toEnd.Slice) (hp : a < (Φ k).toEnd.sign * p.1) :
      B ((Φ k).toEnd.map p) = D k p := by
    have hp' := ((Φ k).toEnd.mem_source_map p).2 (ha.trans_lt hp)
    show (if τ _ ≤ c then A _ else B₀ _) = _
    rw [h.apply_map k p hp']
    split_ifs with h1
    · exact (hAD k p hp h1).symm
    · exact hB₀ k p hp'
  have hx (x : M) (hx : c ≤ τ x) : ∃ k, ∃ p ∈ (Φ k).toEnd.map.source,
      a < (Φ k).toEnd.sign * p.1 ∧ (Φ k).toEnd.map p = x := by
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (ha.trans_lt (hac.trans_le hx))
    exact ⟨k, p, hp, (h.apply_map k p hp).symm ▸ hac.trans_le hx, rfl⟩
  refine ⟨B, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩, fun x hx => if_pos hx, hB⟩
  · rcases lt_or_ge (τ x) c with hxc | hxc
    · refine (hA.1.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hxc] with y hy
      exact if_pos (le_of_lt hy)
    · obtain ⟨k, p, hp, hpa, rfl⟩ := hx x hxc
      refine ((Φ k).isIdentification.forms.isSmoothAt_comp_iff hp).1
        (((hD k).1.isSmoothAt p).congr_of_eventuallyEq ?_)
      have h1 : Continuous fun q : ℝ × (Φ k).toEnd.Slice => (Φ k).toEnd.sign * q.1 := by fun_prop
      filter_upwards [(isOpen_lt continuous_const h1).mem_nhds hpa] with q hq using hB k q hq
  · rcases le_total (τ x) c with hxc | hxc
    · exact (congrArg (fun v : FormSpace => (v i).re) (if_pos hxc)).trans (hA.2 x i)
    · obtain ⟨k, p, -, hpa, rfl⟩ := hx x hxc
      exact (congrArg (fun v : FormSpace => (v i).re) (hB k p hpa)).trans ((hD k).2 p i)

variable [J.Boundaryless]

/-- A connection with given constant values far out. -/
theorem exists_isConnection_eq (h : IsEndSystem τ fun k => (Φ k).toEnd)
    {b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : ∀ k, (Φ k).bundle.IsConnection (b k)) : ∃ B, F.IsConnection B ∧
      ∀ k t y, 1 < (Φ k).toEnd.sign * t → B ((Φ k).toEnd.map (t, y)) = liftForm (b k y) := by
  set f : ∀ k, ℝ × (Φ k).toEnd.Slice → FormSpace := fun k p =>
    Real.smoothTransition (2 * ((Φ k).toEnd.sign * p.1) - 1) • liftForm (b k p.2)
  have hf (k : κ) : (Φ k).bundle.cylinder.IsConnection (f k) := by
    refine ⟨.smul ?_ (MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero,
      (hb k).path.isSmooth⟩), fun p i => ?_⟩
    · exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.mul
        contDiff_id)).sub contDiff_const)).contMDiff.comp contMDiff_fst
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [f, liftForm]
      · simp [f, liftForm, (hb k).2 p.2 i]
  obtain ⟨B, hB, -, hBf⟩ := exists_isConnection_continued h isConnection_zero hf le_rfl
    (half_pos one_pos) fun k p _ hp => by
      show Real.smoothTransition _ • _ = _
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
      rfl
  refine ⟨B, hB, fun k t y ht => (hBf k (t, y) (one_pos.trans ht)).trans ?_⟩
  show Real.smoothTransition _ • _ = _
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

variable [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {x : ∀ k, (Φ k).term.CriticalClass}

/-- **Connections with given limits.**  It is enough that the limits are right in a gauge which is
defined far out. -/
theorem mem_withLimits_of_far (h : IsEndSystem τ fun k => (Φ k).toEnd) (hA : F.IsConnection A)
    (hB : ∀ k, (Φ k).IsConstantAfter B (x k) R)
    (hw : ∀ x, t < τ x → (F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ ‖F.gaugeTransform w A x - B x‖ ≤ C)
    (hL : MemLp (fun x => F.gaugeTransform w A x - B x) 2 (T.volume.restrict {x | t < τ x})) :
    A ∈ withLimits Φ x := by
  obtain ⟨g, hg, v, hv, R', hR', hgv⟩ := exists_farGauge h fun x hx => (hw x hx).1
  choose b hb hBb using hB
  obtain ⟨A₀, hA₀, hAb⟩ := exists_isConnection_eq h fun k => (b k).2.1.gaugeTransform (hv k)
  set r := max R' (max R 1)
  have htr : t ≤ r := ((le_max_left t 0).trans hR').trans (le_max_left _ _)
  have key (y : M) (hy : r < τ y) :
      ‖F.gaugeTransform g A y - A₀ y‖ = ‖F.gaugeTransform w A y - B y‖ := by
    obtain ⟨hy', hyR, hy1⟩ := (max_lt_iff.1 hy).imp_right max_lt_iff.1
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := y) (by linarith)
    rw [h.apply_map k p hp] at hy' hyR hy1
    rw [hAb k p.1 p.2 hy1, hBb k p.1 p.2 hyR]
    exact hgv k A _ p hy'
  have hs : F.forms.IsSmooth (F.gaugeTransform g A - A₀) := (hA.gaugeTransform hg).1.sub hA₀.1
  have hK : IsCompact {y | τ y ≤ r} := h.isCompact_le r
  refine ⟨A₀, r, hA₀, ⟨g, hg, ?_, ?_⟩, fun k => ⟨⟨_, (b k).2.gaugeTransform (hv k)⟩,
    (Quotient.sound (IsGaugeEquivalent.symm ⟨v k, hv k, rfl⟩)).trans (hb k), fun t y ht =>
      hAb k t y (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht)⟩⟩
  · have h1 : MemLp (F.gaugeTransform g A - A₀) 2 (T.volume.restrict {y | τ y ≤ r}ᶜ) := by
      have hr : {y | τ y ≤ r}ᶜ ⊆ {y | t < τ y} := fun y hy => htr.trans_lt (not_le.1 hy)
      exact (hL.mono_measure (Measure.restrict_mono hr le_rfl)).of_le
        hs.stronglyMeasurable.aestronglyMeasurable ((ae_restrict_mem hK.measurableSet.compl).mono
          fun y hy => (key y (not_le.1 hy)).le)
    have h2 := ((memLp_indicator_iff_restrict hK.measurableSet).2 (hs.memLp_restrict 2 hK)).add
      ((memLp_indicator_iff_restrict hK.measurableSet.compl).2 h1)
    rwa [indicator_self_add_compl] at h2
  · obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hs.continuous_norm.continuousOn
    refine ⟨max C D, fun y => ?_⟩
    rcases le_or_gt (τ y) r with hy | hy
    · exact ((norm_norm _).symm.trans_le (hD y hy)).trans (le_max_right _ _)
    · exact ((key y hy).trans_le (hw y (htr.trans_lt hy)).2).trans (le_max_left _ _)

end FurtherProofs.InstantonKnot

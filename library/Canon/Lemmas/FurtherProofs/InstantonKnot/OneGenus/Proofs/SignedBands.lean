/-
Bands about a level of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.LevelSides
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandLevels

/-!
# Bands about a level of a map to the circle

Let a map from a surface to the circle have no logarithm and a simple closed curve as level `-1`.
Then the argument jumps in opposite directions on the two sides of the curve, so the map has the
class of the map across a band about the curve, and the curve does not separate the surface.

## Main definitions and results

* `InstantonKnot.across`: the map across a band.
* `InstantonKnot.exists_signed_band`: the band, in a given neighbourhood of the curve.
* `InstantonKnot.cls_across_eq`: the two maps have one class.
* `InstantonKnot.isPreconnected_compl_core`, `InstantonKnot.isPreconnected_compl_band`: the core,
  and a closed part of the band about it, do not separate.
-/

open Set Filter Topology Bruschlinsky
open scoped Manifold ContDiff
open Canon (IsAnnularBand SimpleClosedCurve bandHeight)
open Canon.IsAnnularBand (dualMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S]

/-- Two maps to the circle with the same level `-1`, whose imaginary parts have the same sign next
to it, have one class. -/
theorem cls_eq_of_im_mul_im_pos {u v : C(S, Circle)} (h : ∀ x, u x = -1 ↔ v x = -1)
    (hs : ∀ x, u x = -1 → ∀ᶠ y in 𝓝 x, u y ≠ -1 → 0 < (u y : ℂ).im * (v y : ℂ).im) :
    cls u = cls v := by
  have hv : ∀ v : Circle, (v : ℂ) = -1 ↔ v = -1 := fun v => by rw [← Circle.coe_inj]; rfl
  obtain ⟨η, hη, hη'⟩ := PropertyP.exists_angle_of_sign (f := fun x => (u x : ℂ))
    (g := fun x => (v x : ℂ)) (continuous_subtype_val.comp u.continuous)
    (continuous_subtype_val.comp v.continuous) (fun x => Circle.norm_coe _)
    (fun x => Circle.norm_coe _) (fun x => by rw [hv, hv, h]) fun x hx => by
      simpa only [Ne, hv] using hs x ((hv _).1 hx)
  refine cls_eq_cls_iff.2 ⟨⟨η, hη⟩, fun x => ?_⟩
  rw [ContinuousMap.div_apply, div_eq_iff_eq_mul']
  exact Circle.ext (by rw [Circle.coe_mul, Circle.coe_exp]; exact (hη' x).symm)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S] {e : ℝ × ℝ → S}

/-- A curve that is the level `-1` of a map to the circle without a logarithm is the core of a band
in which the imaginary part of the map is negative above the core and positive beneath it. -/
theorem exists_signed_band [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)
    {u : C(S, Circle)} (hu : ¬IsNull u) {γ : SimpleClosedCurve (𝓡 2) S}
    (hγ : ∀ x, u x = -1 ↔ x ∈ γ.range) {U : Set S} (hU : IsOpen U) (hγU : γ.range ⊆ U) :
    ∃ e : ℝ × ℝ → S, IsAnnularBand (𝓡 2) e ∧ (∀ t, e (t, 0) = γ t) ∧ range e ⊆ U ∧
      ∀ q : ℝ × ℝ, q.2 ≠ 0 → q.2 * (u (e q) : ℂ).im < 0 := by
  have huc : Continuous fun x => (u x : ℂ) := continuous_subtype_val.comp u.continuous
  obtain ⟨e, he, h0, heU⟩ := γ.exists_band_subset o.toOther
    (hU.inter (isOpen_lt (Complex.continuous_re.comp huc) (continuous_const (y := (0 : ℝ)))))
    (U := U ∩ {x | (u x : ℂ).re < 0}) fun x hx => ⟨hγU hx, by simp [(hγ x).2 hx]⟩
  have hcore : ∀ q : ℝ × ℝ, u (e q) = -1 ↔ q.2 = 0 := fun q => by
    rw [hγ]
    refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ⟨q.1, by rw [← h0, ← h]⟩⟩
    exact (he.injective_mod q (t, 0) ((h0 t).trans ht).symm).1
  have him : ∀ q : ℝ × ℝ, (u (e q) : ℂ).im = 0 → q.2 = 0 := fun q h => by
    refine (hcore q).1 (Circle.ext (Complex.ext ?_ (by simpa using h)))
    have h1 := Complex.sq_norm_sub_sq_re (u (e q) : ℂ)
    rw [Circle.norm_coe, h] at h1
    have h2 : (u (e q) : ℂ).re < 0 := (heU (mem_range_self q)).2
    simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
    nlinarith
  have key : ∀ s : Set ℝ, IsPreconnected s → 0 ∉ s →
      (∀ q : ℝ × ℝ, q.2 ∈ s → 0 < (u (e q) : ℂ).im) ∨
        ∀ q : ℝ × ℝ, q.2 ∈ s → (u (e q) : ℂ).im < 0 := by
    intro s hs h
    by_contra! hc
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hc
    obtain ⟨r, hr, hr0⟩ := (isPreconnected_univ.prod hs).intermediate_value
      (mk_mem_prod (mem_univ p.1) hp) (mk_mem_prod (mem_univ q.1) hq)
      (Complex.continuous_im.comp (huc.comp he.contMDiff.continuous)).continuousOn ⟨hp', hq'⟩
    exact h (him r hr0 ▸ hr.2)
  have hnear : ∀ x, u x = -1 → ∀ᶠ y in 𝓝 x, y ∈ range e := fun x hx => by
    obtain ⟨t, rfl⟩ := (hγ x).1 hx
    exact he.isOpen_range.mem_nhds ⟨(t, 0), h0 t⟩
  have hΩ : IsOpen {x | u x ≠ -1} := isOpen_ne.preimage u.continuous
  rcases key (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with h1 | h1 <;>
    rcases key (Iio 0) isPreconnected_Iio self_notMem_Iio with h2 | h2
  · refine absurd (isNull_of_sides isOpen_empty hΩ (empty_disjoint _) (fun x hx => .inr hx)
      fun x hx => ?_) hu
    filter_upwards [hnear x hx] with y ⟨q, hq⟩
    subst hq
    exact ⟨False.elim, fun h => (lt_or_gt_of_ne (mt (hcore q).2 h)).elim (h2 q) (h1 q)⟩
  · refine ⟨_, he.flip, fun t => by simp [h0], ?_, fun q hq => ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact (heU (mem_range_self _)).1
    · rcases lt_or_gt_of_ne hq with h | h
      · exact mul_neg_of_neg_of_pos h (h1 (q.1, -q.2) (neg_pos.2 h))
      · exact mul_neg_of_pos_of_neg h (h2 (q.1, -q.2) (neg_lt_zero.2 h))
  · refine ⟨e, he, h0, fun x hx => (heU hx).1, fun q hq => ?_⟩
    rcases lt_or_gt_of_ne hq with h | h
    · exact mul_neg_of_neg_of_pos h (h2 q h)
    · exact mul_neg_of_pos_of_neg h (h1 q h)
  · refine absurd (isNull_of_sides hΩ isOpen_empty (disjoint_empty _) (fun x hx => .inl hx)
      fun x hx => ?_) hu
    filter_upwards [hnear x hx] with y ⟨q, hq⟩
    subst hq
    exact ⟨fun h => (lt_or_gt_of_ne (mt (hcore q).2 h)).elim (h2 q) (h1 q), False.elim⟩

/-- The map across a band, as a continuous map. -/
def across (he : IsAnnularBand (𝓡 2) e) : C(S, Circle) :=
  ⟨dualMap e, continuous_induced_rng.2 he.contMDiff_dualMap.continuous⟩

/-- The map across a band is `-1` on the core only. -/
theorem across_eq_neg_one_iff (he : IsAnnularBand (𝓡 2) e) {x : S} :
    across he x = -1 ↔ ∃ t, e (t, 0) = x := by
  rw [← he.dualMap_eq_exp_pi_iff, (Circle.ext (by simp) : Circle.exp Real.pi = -1)]
  rfl

/-- Near the core of a band the imaginary part of the map across has the sign opposite to the
height. -/
theorem eventually_mul_im_across_neg (he : IsAnnularBand (𝓡 2) e) (t : ℝ) :
    ∀ᶠ y in 𝓝 (e (t, 0)), ∃ q, e q = y ∧ (q.2 ≠ 0 → q.2 * (across he y : ℂ).im < 0) := by
  have h1 := (he.contMDiffAt_bandHeight (t, 0)).continuousAt.tendsto
  rw [he.bandHeight_apply] at h1
  filter_upwards [he.isOpen_range.mem_nhds (mem_range_self (t, 0)),
    h1.eventually (eventually_abs_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 2))] with y ⟨q, hq⟩ hy
  subst hq
  rw [he.bandHeight_apply, sub_zero] at hy
  refine ⟨q, rfl, fun h => ?_⟩
  show q.2 * (dualMap e (e q) : ℂ).im < 0
  rw [he.dualMap_apply]
  exact PropertyP.mul_im_phase_neg hy h

/-- A map to the circle with the core of a band as level `-1`, whose imaginary part is negative
above the core and positive beneath it, has the class of the map across the band. -/
theorem cls_across_eq (he : IsAnnularBand (𝓡 2) e) {u : C(S, Circle)}
    (h1 : ∀ x, u x = -1 ↔ ∃ t, e (t, 0) = x)
    (h : ∀ q : ℝ × ℝ, q.2 ≠ 0 → q.2 * (u (e q) : ℂ).im < 0) : cls (across he) = cls u := by
  refine cls_eq_of_im_mul_im_pos (fun x => by rw [across_eq_neg_one_iff, h1]) fun x hx => ?_
  obtain ⟨t, rfl⟩ := (across_eq_neg_one_iff he).1 hx
  filter_upwards [eventually_mul_im_across_neg he t] with y ⟨q, hq, hy⟩ hy1
  subst hq
  have hq : q.2 ≠ 0 := fun h => hy1 ((across_eq_neg_one_iff he).2 ⟨q.1, by rw [← h]⟩)
  refine pos_of_mul_pos_left (b := q.2 * q.2) ?_ (mul_self_nonneg _)
  calc _ < _ := mul_pos_of_neg_of_neg (hy hq) (h q hq)
    _ = _ := by ring

/-- The core of a band does not separate if the map across the band has no logarithm. -/
theorem isPreconnected_compl_core [ConnectedSpace S] (he : IsAnnularBand (𝓡 2) e)
    (h : ¬IsNull (across he)) : IsPreconnected (he.parallel 0).rangeᶜ := by
  have hΩ : ∀ x, x ∈ (he.parallel 0).range ↔ ∃ t, e (t, 0) = x := fun x => Iff.rfl
  have hcore : ∀ q : ℝ × ℝ, e q ∈ (he.parallel 0).range ↔ q.2 = 0 := fun q =>
    ⟨fun ⟨t, ht⟩ => (he.injective_mod q (t, 0) ht.symm).1, fun h => ⟨q.1, by
      show e (q.1, 0) = e q
      rw [← h]⟩⟩
  have hopen : IsOpen (he.parallel 0).rangeᶜ :=
    (he.parallel 0).isCompact_range.isClosed.isOpen_compl
  have hN : ∀ s : Set ℝ, IsPreconnected s → IsPreconnected (e '' (univ ×ˢ s)) := fun s hs =>
    (isPreconnected_univ.prod hs).image _ he.contMDiff.continuous.continuousOn
  by_contra hc
  simp only [IsPreconnected, not_forall] at hc
  obtain ⟨A, B, hA, hB, hcov, hAn, hBn, hAB⟩ := hc
  -- the parts above and beneath the core
  have hmem : ∀ {s : Set ℝ}, 0 ∉ s → e '' (univ ×ˢ s) ⊆ (he.parallel 0).rangeᶜ := by
    rintro s hs _ ⟨q, ⟨-, hq⟩, rfl⟩ h
    exact hs ((hcore q).1 h ▸ hq)
  have hsub : ∀ {P Q : Set S}, IsOpen P → IsOpen Q → Disjoint P Q → P ∪ Q = (he.parallel 0).rangeᶜ →
      Q.Nonempty → e '' (univ ×ˢ Ioi 0) ⊆ P → e '' (univ ×ˢ Iio 0) ⊆ P → False := by
    intro P Q hP hQ hPQ hu hQn h1 h2
    have hcl : IsClosed Q := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      by_cases hxc : x ∈ (he.parallel 0).range
      · obtain ⟨t, rfl⟩ := hxc
        filter_upwards [he.isOpen_range.mem_nhds (mem_range_self (t, 0))] with y ⟨q, hq⟩
        subst hq
        rcases lt_trichotomy q.2 0 with h | h | h
        · exact disjoint_left.1 hPQ (h2 ⟨q, ⟨mem_univ _, h⟩, rfl⟩)
        · exact fun hy => (hu.subset (.inr hy)) ((hcore q).2 h)
        · exact disjoint_left.1 hPQ (h1 ⟨q, ⟨mem_univ _, h⟩, rfl⟩)
      · exact mem_of_superset (hP.mem_nhds ((hu.superset hxc).resolve_right hx))
          fun y hy => disjoint_left.1 hPQ hy
    have := IsClopen.eq_univ ⟨hcl, hQ⟩ hQn
    exact hu.subset (.inr (this ▸ mem_univ (e (0, 0)))) ⟨0, rfl⟩
  have hsep : ∀ {P Q : Set S}, IsOpen P → IsOpen Q → Disjoint P Q → P ∪ Q = (he.parallel 0).rangeᶜ →
      e '' (univ ×ˢ Ioi 0) ⊆ P → e '' (univ ×ˢ Iio 0) ⊆ Q → False := by
    intro P Q hP hQ hPQ hu h1 h2
    refine h (isNull_of_sides hP hQ hPQ (fun x hx => hu.superset fun h' => hx ?_) fun x hx => ?_)
    · exact (across_eq_neg_one_iff he).2 h'
    · obtain ⟨t, rfl⟩ := (across_eq_neg_one_iff he).1 hx
      filter_upwards [eventually_mul_im_across_neg he t] with y ⟨q, hq, hy⟩
      subst hq
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact ⟨fun h' => (disjoint_left.1 hPQ h' (h2 ⟨q, ⟨mem_univ _, h⟩, rfl⟩)).elim,
          fun _ => pos_of_mul_neg_right (hy h.ne) h.le⟩
      · have h3 : e q ∉ P ∪ Q := fun h' => hu.subset h' ((hcore q).2 h)
        exact ⟨fun h' => (h3 (.inl h')).elim, fun h' => (h3 (.inr h')).elim⟩
      · exact ⟨fun _ => neg_of_mul_neg_right (hy h.ne') h.le,
          fun h' => (disjoint_left.1 hPQ (h1 ⟨q, ⟨mem_univ _, h⟩, rfl⟩) h').elim⟩
  have hP := hopen.inter hA
  have hQ := hopen.inter hB
  have hPQ : Disjoint ((he.parallel 0).rangeᶜ ∩ A) ((he.parallel 0).rangeᶜ ∩ B) :=
    disjoint_left.2 fun x hx hx' => hAB ⟨x, hx.1, hx.2, hx'.2⟩
  have hu : (he.parallel 0).rangeᶜ ∩ A ∪ (he.parallel 0).rangeᶜ ∩ B = (he.parallel 0).rangeᶜ := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hcov]
  rcases (hN _ isPreconnected_Ioi).subset_or_subset hP hQ hPQ (hu ▸ hmem self_notMem_Ioi)
    with h1 | h1 <;>
    rcases (hN _ isPreconnected_Iio).subset_or_subset hP hQ hPQ (hu ▸ hmem self_notMem_Iio)
      with h2 | h2
  · exact hsub hP hQ hPQ hu hBn h1 h2
  · exact hsep hP hQ hPQ hu h1 h2
  · exact hsep hQ hP hPQ.symm ((union_comm _ _).trans hu) h1 h2
  · exact hsub hQ hP hPQ.symm ((union_comm _ _).trans hu) hAn h1 h2

/-- A closed part of a band about a core that does not separate does not separate. -/
theorem isPreconnected_compl_band (he : IsAnnularBand (𝓡 2) e)
    (hc : IsPreconnected (he.parallel 0).rangeᶜ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected {x | ∀ q, e q = x → r < |q.2|} := by
  have hne : (he.parallel 0).rangeᶜ.Nonempty := ⟨e (0, 1), fun ⟨t, ht⟩ => by
    simpa using (he.injective_mod (t, 0) (0, 1) ht).1⟩
  have key : ∀ a, 0 < a → IsPreconnected {x | ∀ q, e q = x → a ≤ |q.2|} := fun a ha => by
    have h2 : 0 < 2 * a := by positivity
    have hb := Canon.Band.isAnnularBand_comp_prod he (u := id) (σ := fun s => 2 * a * s) contDiff_id
      (fun _ => rfl) (fun x => by simp) (contDiff_const.mul contDiff_id) fun x => by simpa using ha
    have h0 : (hb.parallel 0).range = (he.parallel 0).range := congrArg range (funext fun t => by
      show e (t, 2 * a * 0) = e (t, 0)
      rw [mul_zero])
    convert (PropertyP.isConnected_dualMap_eq_one hb ⟨h0 ▸ hne, h0 ▸ hc⟩).isPreconnected using 1
    ext x
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      have h1 : e q = (e ∘ Prod.map id fun s => 2 * a * s) (q.1, q.2 / (2 * a)) := by
        simp [mul_div_cancel₀ q.2 h2.ne']
      rw [mem_ofPred_eq, mem_ofPred_eq, h1, hb.dualMap_apply, PropertyP.phase_eq_one_iff, ← h1,
        abs_div, abs_of_pos h2, le_div_iff₀ h2]
      refine ⟨fun h => by linarith [h q rfl], fun h q' hq' => ?_⟩
      rw [(he.injective_mod q' q hq').1]
      linarith
    · refine iff_of_true (fun q hq => (hx ⟨q, hq⟩).elim) (Function.extend_apply' _ _ _ ?_)
      rintro ⟨q, rfl⟩
      exact hx ⟨_, rfl⟩
  have hu : {x | ∀ q, e q = x → r < |q.2|} =
      ⋃ a : Ioo r (r + 1), {x | ∀ q, e q = x → (a : ℝ) ≤ |q.2|} := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro h
      by_cases hx : x ∈ range e
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨a, ha, ha'⟩ := exists_between (lt_min (h q rfl) (lt_add_one r))
        refine ⟨⟨a, ha, ha'.trans_le (min_le_right _ _)⟩, fun q' hq' => ?_⟩
        rw [(he.injective_mod q' q hq').1]
        exact ha'.le.trans (min_le_left _ _)
      · exact ⟨⟨r + 1 / 2, by linarith, by linarith⟩, fun q hq => (hx ⟨q, hq⟩).elim⟩
    · rintro ⟨a, ha⟩ q hq
      exact a.2.1.trans_le (ha q hq)
  rw [hu]
  refine isPreconnected_iUnion ⟨e (0, r + 1), mem_iInter.2 fun a q hq => ?_⟩
    fun a => key a (hr.trans a.2.1)
  rw [(he.injective_mod q (0, r + 1) hq).1]
  exact a.2.2.le.trans (le_abs_self _)

end FurtherProofs.InstantonKnot

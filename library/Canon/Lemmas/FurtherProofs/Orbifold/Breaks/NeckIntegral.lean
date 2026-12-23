/-
Integrals over a four-manifold whose ends are joined in long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Integral
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume

/-!
# Integrals over joined manifolds

Some of the ends of two four-manifolds are joined in long necks.  An integral over the result is the
sum of those over a piece of each half, over the other ends and over the necks between the pieces.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.setIntegral_piece`: integrals over a piece of a
  cylinder.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.integral_eq_add`: integrals over the result.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_of_ge monotone_lateTime)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- Integrals over one half of the cylinder of functions which vanish from the time `b` on. -/
theorem SliceDatum.setIntegral_piece {N : SliceDatum J} {σ : ℝ} (hσ : σ * σ = 1)
    {f g : ℝ × N.Slice → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g {p | σ * p.1 ∈ Icc a b})
    (h1 : ∀ p : ℝ × N.Slice, a < σ * p.1 → σ * p.1 < b → f p = g p)
    (h2 : ∀ p : ℝ × N.Slice, b < σ * p.1 → f p = 0) :
    ∫ p in {p | a < σ * p.1}, f p ∂N.frame.cylinder.volume =
      ∫ u in a..b, ∫ y, g (σ * u, y) ∂N.frame.volume := by
  have := OrbifoldSpace.secondCountableTopology_quotient J N.Slice
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  have h0 : ∀ᵐ t : ℝ, σ * t ≠ b := (Measure.ae_ne volume (σ * b)).mono fun t ht h => ht <| by
    rw [← h, ← mul_assoc, hσ, one_mul]
  replace h0 : ∀ᵐ p ∂N.frame.cylinder.volume, σ * p.1 ≠ b := by
    rw [N.frame.volume_cylinder]
    exact Measure.quasiMeasurePreserving_fst.ae h0
  set S : Set (ℝ × N.Slice) := ((σ * ·) ⁻¹' Ioc a b) ×ˢ univ
  have hS : MeasurableSet S := (measurableSet_Ioc.preimage (measurable_const_mul σ)).prod .univ
  have h3 : {p : ℝ × N.Slice | a < σ * p.1} ∩ S = S := inter_eq_right.2 fun p hp => hp.1.1
  rw [setIntegral_congr_ae (g := S.indicator g) (measurableSet_lt measurable_const
    (measurable_fst.const_mul σ)) (h0.mono fun p hp hp' => ?_), setIntegral_indicator hS, h3]
  · have h4 : IntegrableOn g S N.frame.cylinder.volume :=
      ((hg.mono fun p hp => hp.1).integrableOn_compact
        (((Homeomorph.mulLeft₀ σ hσ0).isCompact_preimage.2 (isCompact_Icc (a := a) (b := b))).prod
          isCompact_univ)).mono_set (prod_mono_left (preimage_mono Ioc_subset_Icc_self))
    rw [N.frame.volume_cylinder] at h4 ⊢
    rw [setIntegral_prod _ h4]
    simp only [Measure.restrict_univ]
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · simp only [one_mul]
      exact (intervalIntegral.integral_of_le hab).symm
    · have h5 : (fun x : ℝ => -1 * x) ⁻¹' Ioc a b = Ico (-b) (-a) := by
        ext x
        simp only [mem_preimage, neg_one_mul, mem_Ioc, mem_Ico]
        constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
      simp only [neg_one_mul] at h5 ⊢
      rw [h5, intervalIntegral.integral_comp_neg (fun u => ∫ y, g (u, y) ∂N.frame.volume),
        intervalIntegral.integral_of_le (neg_le_neg hab), integral_Ioc_eq_integral_Ioo,
        integral_Ico_eq_integral_Ioo]
  · rcases lt_or_gt_of_ne hp with h | h
    · rw [indicator_of_mem (show p ∈ S from ⟨⟨hp', h.le⟩, mem_univ _⟩), h1 p hp' h]
    · rw [indicator_of_notMem fun h' : p ∈ S => h'.1.2.not_gt h, h2 p h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I L] {T : MetricFrame I L 4} {F : QuaternionBundle T}
  {η κ : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {σ : ℝ} {ε : κ → ℝ}
  {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)} {s : L → ℝ}

section Time

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time on the neck. -/
theorem IsEndTime.apply_inl (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (k : η)
    {p : ℝ × (K k).Slice} (hp : 0 < σ * p.1) :
    s ((W.endAt (.inl k)).map p) = lateTime (σ * p.1 - 1) :=
  hs.apply_map k p (((W.endAt (.inl k)).mem_source_map p).2 hp)

omit [J.Boundaryless] [I.Boundaryless] in
/-- At the times up to `c + 3` the time of the neck is at most `c`. -/
theorem IsEndTime.apply_inl_le (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {c : ℝ}
    (hc : 0 ≤ c) (k : η) {p : ℝ × (K k).Slice} (h0 : 0 < σ * p.1) (hp : σ * p.1 ≤ c + 3) :
    s ((W.endAt (.inl k)).map p) ≤ c := by
  rw [hs.apply_inl k h0]
  refine (monotone_lateTime (by linarith : σ * p.1 - 1 ≤ c + 2)).trans_eq ?_
  rw [lateTime_of_ge (by linarith), add_sub_cancel_right]

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time of the neck is constant on the other ends. -/
theorem IsEndTime.apply_inr (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (k : κ)
    {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : s ((W.endAt (.inr k)).map p) = -1 := by
  refine hs.eq_neg_one _ fun h => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (W.isEndSystem.disjoint (Sum.inl_ne_inr (a := j) (b := k))) hj
    ((W.endAt (.inr k)).map.map_source (((W.endAt (.inr k)).mem_source_map p).2 hp))

omit [J.Boundaryless] [I.Boundaryless] in
/-- Before the time `c + 3` on all ends the time of the neck is less than `c`. -/
theorem IsEndTime.lt_of_lt {κ' : Type*} {N : κ' → SliceDatum J} {ε : κ' → ℝ} {W : F.Ends N ε}
    {f : η → κ'} (h : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) {c : ℝ} (hc : 0 < c) {x : L}
    (hx : W.time x < c + 3) : s x < c := by
  by_cases hx' : x ∈ ⋃ k, (W.toEnd (f k)).toEnd.map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    set p := (W.toEnd (f k)).toEnd.map.symm x
    have h1 : p ∈ (W.toEnd (f k)).toEnd.map.source := (W.toEnd (f k)).toEnd.map.map_target hk
    have h2 : W.time ((W.toEnd (f k)).toEnd.map p) = (W.toEnd (f k)).toEnd.sign * p.1 :=
      W.isEndSystem.apply_map (f k) p h1
    rw [← (W.toEnd (f k)).toEnd.map.right_inv hk, h2] at hx
    rw [← (W.toEnd (f k)).toEnd.map.right_inv hk, h.apply_map k _ h1, lateTime_lt_iff hc]
    linarith
  · rw [h.eq_neg_one x hx']
    linarith

end Time

section Half

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L] [Fintype η]
  [Fintype κ]

/-- Integrals up to a time on the neck. -/
private theorem setIntegral_eq_of_lt (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s)
    {g : L → ℝ} {b t : ℝ} (hg : ContinuousOn g {x | s x ≤ b}) (ht : 0 < t) (htb : t < b + 3)
    (hb : 0 < b) {U : Set L} (hU : MeasurableSet U) (h1 : ∀ x, s x < b → x ∈ U)
    (h2 : ∀ x ∈ U, s x ≤ b) (hi : IntegrableOn g U T.volume) :
    ∫ x in U, g x ∂T.volume = ∫ x in {x | W.time x ≤ t}, g x ∂T.volume +
      ∑ k, ∫ p in {p | t < ε k * p.1}, g ((W.endAt (.inr k)).map p) ∂(N k).frame.cylinder.volume +
      ∑ k, ∫ u in t..(b + 3), ∫ y, g ((W.endAt (.inl k)).map (σ * u, y)) ∂(K k).frame.volume := by
  have h3 := W.isEndSystem.integral_eq_add (hi.integrable_indicator hU) ht.le
  rw [integral_indicator hU, Fintype.sum_sum_type, add_comm (∑ k : η, _), ← add_assoc] at h3
  rw [h3]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact setIntegral_congr_fun (measurableSet_le W.isEndSystem.contMDiff.continuous.measurable
      measurable_const) fun x hx => indicator_of_mem (h1 x (hs.lt_of_lt hb (hx.trans_lt htb))) _
  · refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun
      (measurableSet_lt measurable_const (measurable_fst.const_mul (ε k))) fun p hp =>
        indicator_of_mem (h1 _ ?_) _
    exact (hs.apply_inr k (ht.trans hp)).trans_lt (by linarith)
  · refine Finset.sum_congr rfl fun k _ => SliceDatum.setIntegral_piece (N := K k)
      (f := fun p => U.indicator g ((W.endAt (.inl k)).map p)) (W.sign_mul_self (.inl k)) htb.le
      (hg.comp ((W.endAt (.inl k)).map.continuousOn.mono fun p hp =>
        ((W.endAt (.inl k)).mem_source_map p).2 (ht.trans_le hp.1)) fun p hp =>
          hs.apply_inl_le hb.le k (ht.trans_le hp.1) hp.2)
      (fun p hp hp' => indicator_of_mem (h1 _ ?_) _) fun p hp => indicator_of_notMem (fun h => ?_) _
    · rw [hs.apply_inl k (ht.trans hp), lateTime_lt_iff hb]
      exact (sub_lt_sub_right hp' 1).trans_eq (by ring)
    · have h5 := h2 _ h
      rw [hs.apply_inl k (ht.trans (htb.trans hp)),
        lateTime_of_ge (by linarith [show b + 3 < σ * p.1 from hp])] at h5
      linarith [show b + 3 < σ * p.1 from hp]

end Half

section Neck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I₁ M] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {T₁ : MetricFrame I₁ M 4}
  {T₂ : MetricFrame I₂ R 4} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {s' : R → ℝ}
  {r : ℝ} {X : LongNeck T s T₂ s' T₁ r} {κ' : Type*} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W' : F₂.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

omit [I₁.Boundaryless] [I₂.Boundaryless] [I.Boundaryless] in
/-- Functions on a neck are integrable between two times. -/
private theorem LongNeck.intervalIntegrable (hX : X.JoinsEnds F₁ W W') {f : M → ℝ}
    (hf : Continuous f) (k : η) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 2 * r + 3) :
    IntervalIntegrable (fun u => ∫ y, f (X.left ((W.endAt (.inl k)).map (u, y)))
      ∂(K k).frame.volume) volume a b := by
  have := OrbifoldSpace.secondCountableTopology_quotient J (K k).Slice
  set g : ℝ × (K k).Slice → ℝ := fun p => f (X.left ((W.endAt (.inl k)).map p))
  have h1 : ContinuousOn g (Icc a b ×ˢ univ) := by
    refine hf.comp_continuousOn (X.left.continuousOn.comp ((W.endAt (.inl k)).map.continuousOn.mono
      fun p hp => ((W.endAt (.inl k)).mem_source_map p).2 ?_) fun p hp => ?_)
    · exact (ha.trans_le hp.1.1).trans_eq (one_mul p.1).symm
    · have hp0 : 0 < 1 * p.1 := (ha.trans_le hp.1.1).trans_eq (one_mul p.1).symm
      rw [X.isNeckHalf_left.source_eq]
      show s _ < 2 * r
      rw [hX.isEndTime_left.apply_inl k hp0, lateTime_lt_iff (by linarith [X.pos])]
      linarith [hp.1.2]
  have h2 : Integrable g ((volume.restrict (Icc a b)).prod (K k).frame.volume) := by
    rw [← Measure.restrict_univ (μ := (K k).frame.volume), Measure.prod_restrict]
    exact h1.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 h2.integral_prod_left

omit [J.Boundaryless] [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- The right half of a neck, seen from the left. -/
private theorem LongNeck.integral_right (hX : X.JoinsEnds F₁ W W') (f : M → ℝ) {t : ℝ} (ht : 3 < t)
    (htr : t ≤ r + 3) (k : η) :
    ∫ u in t..(r + 3), ∫ y, f (X.right ((W'.endAt (.inl k)).map (-1 * u, y))) ∂(K k).frame.volume =
      ∫ u in (r + 3)..(2 * r + 6 - t), ∫ y, f (X.left ((W.endAt (.inl k)).map (u, y)))
        ∂(K k).frame.volume := by
  have h1 : 2 * r + 6 - (r + 3) = r + 3 := by ring
  rw [← h1, ← intervalIntegral.integral_comp_sub_left _ (2 * r + 6), h1]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le htr] at hu
  refine integral_congr_ae (.of_forall fun y => congrArg f ?_)
  rw [hX.apply_neck k _ y ⟨by linarith [hu.2, X.pos], by linarith [hu.1]⟩,
    show 2 * r + 6 - u - (2 * r + 6) = -1 * u by ring]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E₂]
  [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [Fintype η] [Fintype κ]
  [Fintype κ']

omit [SigmaCompactSpace L] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] in
/-- **Integrable functions** are integrable on the source of an identification. -/
theorem MetricFrame.IsIdentification.integrableOn_comp {j : OpenPartialHomeomorph L M}
    (h : T.IsIdentification T₁ j) {f : M → ℝ} (hf : Integrable f T₁.volume) :
    IntegrableOn (fun x => f (j x)) j.source T.volume :=
  (integrable_indicator_iff j.open_source.measurableSet).1 (memLp_one_iff_integrable.1
    (h.memLp_indicator_comp (memLp_one_iff_integrable.2 hf)))

omit [SigmaCompactSpace L] [SigmaCompactSpace R] in
/-- **Integrals over a manifold with joined ends**: over a piece of each half, the other ends and
the necks. -/
theorem LongNeck.JoinsEnds.integral_eq_add (hX : X.JoinsEnds F₁ W W') {f : M → ℝ}
    (hf : Continuous f) (hi : Integrable f T₁.volume) {t t' : ℝ} (ht : t ∈ Ioo 0 (r + 3))
    (ht' : t' ∈ Ioo 3 (r + 3)) :
    ∫ y, f y ∂T₁.volume = (∫ x in {x | W.time x ≤ t}, f (X.left x) ∂T.volume +
        ∑ k, ∫ p in {p | t < ε k * p.1}, f (X.left ((W.endAt (.inr k)).map p))
          ∂(N k).frame.cylinder.volume) +
      (∫ x in {x | W'.time x ≤ t'}, f (X.right x) ∂T₂.volume +
        ∑ k, ∫ p in {p | t' < ε' k * p.1}, f (X.right ((W'.endAt (.inr k)).map p))
          ∂(N' k).frame.cylinder.volume) +
      ∑ k, ∫ u in t..(2 * r + 6 - t'), ∫ y, f (X.left ((W.endAt (.inl k)).map (u, y)))
        ∂(K k).frame.volume := by
  have := J.secondCountableTopology
  have hr := X.pos
  have hm := X.isNeckTime_left.contMDiff.continuous
  have hm' := X.isNeckTime_right.contMDiff.continuous
  have hL : {x | s x ≤ r} ⊆ X.left.source := fun x hx => by
    rw [X.isNeckHalf_left.source_eq]
    exact (show s x ≤ r from hx).trans_lt (by linarith)
  have hR : {x | s' x ≤ r} ⊆ X.right.source := fun x hx => by
    rw [X.isNeckHalf_right.source_eq]
    exact (show s' x ≤ r from hx).trans_lt (by linarith)
  rw [X.integral_eq_add hi, setIntegral_eq_of_lt hX.isEndTime_left (g := fun x => f (X.left x))
      (hf.comp_continuousOn (X.left.continuousOn.mono hL)) ht.1 ht.2 hr
      (measurableSet_le hm.measurable measurable_const) (fun x hx => hx.le) (fun x hx => hx) ?_,
    setIntegral_eq_of_lt hX.isEndTime_right (g := fun x => f (X.right x))
      (hf.comp_continuousOn (X.right.continuousOn.mono hR)) (by linarith [ht'.1]) ht'.2 hr
      (measurableSet_lt hm'.measurable measurable_const) (fun x hx => hx) (fun x hx => hx.le) ?_,
    add_add_add_comm, ← Finset.sum_add_distrib]
  · refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [LongNeck.integral_right hX f ht'.1 ht'.2.le k]
    simp only [one_mul]
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact LongNeck.intervalIntegrable hX hf k ht.1 ht.2.le (by linarith)
    · exact LongNeck.intervalIntegrable hX hf k (by linarith) (by linarith [ht'.2])
        (by linarith [ht'.1])
  · exact (X.isNeckHalf_right.toIsIdentification.integrableOn_comp hi).mono_set fun x hx =>
      hR (show s' x < r from hx).le
  · exact (X.isNeckHalf_left.toIsIdentification.integrableOn_comp hi).mono_set hL

end Neck

end FurtherProofs.Orbifold

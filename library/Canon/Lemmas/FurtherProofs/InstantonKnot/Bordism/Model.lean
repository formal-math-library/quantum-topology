/-
Metrics and connections on bordisms which are products on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeOnEnds

/-!
# Product ends exist

The metric and the connection of a bordism may be changed so that they are products on the ends.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_lateEnds_of_agreesAlong`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.exists_ends_of_agreesAlong`: the same for a bundle
  on any manifold with ends.
* `FurtherProofs.InstantonKnot.Bordism.exists_model`,
  `FurtherProofs.InstantonKnot.Bordism.nonempty_model`: bordisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A manifold is σ-compact if it is compact up to the late parts of its ends. -/
private theorem sigmaCompactSpace_of_isCompact_compl {M κ : Type*} [TopologicalSpace M]
    {Y : κ → Type*} [∀ k, TopologicalSpace (Y k)] {ε : κ → ℝ}
    {e : ∀ k, OpenPartialHomeomorph (ℝ × Y k) M} (hs : ∀ k p, p ∈ (e k).source ↔ 0 < ε k * p.1)
    (hd : Pairwise (onFun Disjoint fun k => (e k).target))
    (hK : ∀ r, 0 ≤ r → IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ) : SigmaCompactSpace M := by
  refine ⟨fun n : ℕ => (⋃ k, e k '' {p | (n : ℝ) < ε k * p.1})ᶜ, fun n => hK n n.cast_nonneg,
    eq_univ_of_forall fun x => ?_⟩
  simp only [← compl_iInter, mem_compl_iff, mem_iInter, mem_iUnion]
  push Not
  by_cases h : ∃ k, x ∈ (e k).target
  · obtain ⟨k, hk⟩ := h
    obtain ⟨n, hn⟩ := exists_nat_ge (ε k * ((e k).symm x).1)
    refine ⟨n, ?_⟩
    rintro l ⟨p, hp, rfl⟩
    have hp' : p ∈ (e l).source := (hs l p).2 (n.cast_nonneg.trans_lt hp)
    obtain rfl : l = k := by_contra fun h => disjoint_left.1 (hd h) ((e l).map_source hp') hk
    rw [(e l).left_inv hp'] at hn
    exact absurd hp hn.not_gt
  · refine ⟨0, ?_⟩
    rintro k ⟨p, hp, rfl⟩
    exact h ⟨k, (e k).map_source ((hs k p).2 (by simpa using hp))⟩

/-- The time on an end, made later near the beginning. -/
private theorem exists_endTime {ε ρ : ℝ} (hε : ε * ε = 1) (hρ : 0 ≤ ρ) :
    ∃ φ : OpenPartialHomeomorph ℝ ℝ, φ.source = univ ∧ φ.target = univ ∧ ContDiff ℝ ∞ φ ∧
      ContDiff ℝ ∞ φ.symm ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, ρ + 1 ≤ ε * φ t ↔ -1 ≤ ε * t) ∧
        ∀ t, ρ + 4 ≤ ε * t → φ t = t := by
  obtain ⟨τ, hs, ht, hm, hτ, hτ', h1, h2⟩ := exists_timeShift (c := ρ / 2 + 1) (by positivity)
  let φ : OpenPartialHomeomorph ℝ ℝ := (Homeomorph.addRight
    (-((ρ / 2 + 1) * ε))).transOpenPartialHomeomorph
      (τ.transHomeomorph (Homeomorph.addRight ((ρ + 2) * ε)))
  have hφ (t : ℝ) : φ t = τ (t + -((ρ / 2 + 1) * ε)) + (ρ + 2) * ε := rfl
  have hs' : φ.source = univ := (congrArg (_ ⁻¹' ·) hs).trans preimage_univ
  have ht' : φ.target = univ := (congrArg (_ ⁻¹' ·) ht).trans preimage_univ
  have hφ1 : ContDiff ℝ ∞ φ := (hτ.comp (contDiff_id.add contDiff_const)).add contDiff_const
  have hφ2 : ContDiff ℝ ∞ φ.symm := (hτ'.comp (contDiff_id.add contDiff_const)).add contDiff_const
  have hφm : StrictMono φ := fun s t h => by
    simp only [hφ]
    exact add_lt_add_left (hm (add_lt_add_left h _)) _
  refine ⟨φ, hs', ht', hφ1, hφ2, fun t => deriv_pos_of_strictMonoOn (hφm.strictMonoOn _)
    hφ1.contDiffOn hφ2.contDiffOn (hs' ▸ mem_univ t), fun t => ?_, fun t ht => ?_⟩
  · rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · have h3 : φ (-1) = ρ + 1 := by
        rw [hφ, h1 _ (by linarith)]
        ring
      simpa only [one_mul, h3] using hφm.le_iff_le (a := -1) (b := t)
    · have h3 : φ 1 = -(ρ + 1) := by
        rw [hφ, h2 _ (by linarith)]
        ring
      rw [neg_one_mul, neg_one_mul, neg_le_neg_iff, le_neg, ← h3, hφm.le_iff_le]
  · rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · rw [hφ, h2 _ (by linarith)]
      ring
    · rw [hφ, h1 _ (by linarith)]
      ring

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Finite κ] {ε : κ → ℝ}

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {N : κ → SliceDatum J}

/-- **Metrics and connections which are products on the ends**, and these ends begin late. -/
theorem QuaternionBundle.exists_lateEnds_of_agreesAlong {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hε : ∀ k, ε k * ε k = 1) {e : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) M}
    (hs : ∀ k p, p ∈ (e k).source ↔ 0 < ε k * p.1)
    (he : ∀ k, (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (e k))
    (hC : ∀ k, IsClosed (e k '' {p | 1 ≤ ε k * p.1}))
    (hd : Pairwise (onFun Disjoint fun k => (e k).target))
    (hK : ∀ r, 0 ≤ r → IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (W : F₁.Ends N ε),
      F.AgreesAlong F₁.toMetricBundle (.refl M) ∧
        (∀ k p, ρ + 4 ≤ ε k * p.1 → (W.endAt k).map p = e k p) ∧
          ∀ k, (W.endAt k).map.target ⊆ e k '' {p | ρ < ε k * p.1} := by
  have := sigmaCompactSpace_of_isCompact_compl hs hd hK
  replace hC (k : κ) : IsClosed (e k '' {p | ρ + 1 ≤ ε k * p.1}) := by
    have h1 : e k '' {p | ρ + 1 ≤ ε k * p.1} =
        e k '' {p | 1 ≤ ε k * p.1} ∩ (e k).symm ⁻¹' {p | ρ + 1 ≤ ε k * p.1} := by
      have h2 {p : ℝ × (N k).Slice} (hp : 1 ≤ ε k * p.1) : (e k).symm (e k p) = p :=
        (e k).left_inv ((hs k p).2 (one_pos.trans_le hp))
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have h3 : 1 ≤ ε k * p.1 := (le_add_of_nonneg_left hρ).trans hp
        exact ⟨⟨p, h3, rfl⟩, by rwa [mem_preimage, h2 h3]⟩
      · rintro ⟨⟨p, hp, rfl⟩, h3⟩
        exact ⟨p, h2 hp ▸ h3, rfl⟩
    rw [h1]
    refine ((e k).symm.continuousOn.mono ?_).preimage_isClosed_of_isClosed (hC k)
      (isClosed_le continuous_const (continuous_const.mul continuous_fst))
    rintro _ ⟨p, hp, rfl⟩
    exact (e k).map_source ((hs k p).2 (one_pos.trans_le hp))
  choose φ hφs hφt hφ hφ' hφd hφ1 hφ4 using fun k => exists_endTime (hε k) hρ
  let j (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M := ((φ k).prod (.refl _)).trans (e k)
  have hjs (k : κ) (p : ℝ × (N k).Slice) (hp : -1 ≤ ε k * p.1) : p ∈ (j k).source :=
    ⟨⟨hφs k ▸ mem_univ _, mem_univ _⟩, (hs k _).2 (by
      have h1 := (hφ1 k p.1).2 hp
      exact (by positivity : 0 < ρ + 1).trans_le h1)⟩
  have hjC (k : κ) : j k '' {p | -1 ≤ ε k * p.1} = e k '' {p | ρ + 1 ≤ ε k * p.1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (hφ1 k p.1).2 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have h1 : φ k ((φ k).symm p.1) = p.1 := (φ k).right_inv (hφt k ▸ mem_univ _)
      exact ⟨((φ k).symm p.1, p.2), (hφ1 k _).1 (h1.symm ▸ hp), congrArg (fun t => e k (t, p.2)) h1⟩
  have hja (k : κ) : (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (j k) :=
    ((MetricBundle.AgreesAlong.refl (N k).bundle.toMetricBundle).prod (hφ k).contDiffOn
      (hφ' k).contDiffOn fun t _ => hφd k t).trans (he k)
  have hjd : Pairwise (onFun Disjoint fun k => (j k).target) := fun k l hkl =>
    (hd hkl).mono inter_subset_left inter_subset_left
  obtain ⟨T₁, F₁, hF₁, hid⟩ := exists_forall_isIdentification hja hjd hC fun k x hx => by
    rw [← hjC k] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (j k).map_source (hjs k p hp)
  choose s hso hCs hid using hid
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds one_pos
    (fun k => (hja k).isPositive.contMDiffOn_symm) hjd hjs fun k => (hjC k).symm ▸ hC k
  let m (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
    ((j k).restrOpen (s k) (hso k)).restrOpen {p | 0 < ε k * p.1}
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hm (k : κ) (p : ℝ × (N k).Slice) : p ∈ (m k).source ↔ 0 < ε k * p.1 := by
    refine ⟨fun h => h.2, fun h => ?_⟩
    have h1 : -1 ≤ ε k * p.1 := by linarith
    have h2 := hCs k (hjC k ▸ mem_image_of_mem (j k) h1)
    exact ⟨⟨hjs k p h1, by simpa only [mem_preimage, (j k).left_inv (hjs k p h1)] using h2.2⟩, h⟩
  refine ⟨T₁, F₁, ⟨fun k => ⟨m k, hm k, (hid k).restrOpen _⟩, hε, τ, hτ, fun R => ?_,
    fun k p hp => hτ1 k p ((hm k p).1 hp).le, ?_, fun k l hkl => ?_⟩, hF₁, fun k p hp => ?_,
      fun k x hx => ?_⟩
  · refine (hK (max R (ρ + 4)) (by positivity)).of_isClosed_subset
      (isClosed_le hτ.continuous continuous_const) fun x (hx : τ x ≤ R) => ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro k ⟨p, hp, rfl⟩
    have hp' : max R (ρ + 4) < ε k * p.1 := hp
    have h1 : ρ + 4 ≤ ε k * p.1 := (le_max_right R (ρ + 4)).trans hp'.le
    have h2 : j k p = e k p := congrArg (fun t => e k (t, p.2)) (hφ4 k p.1 h1)
    rw [← h2, hτ1 k p (by linarith)] at hx
    exact ((le_max_left R (ρ + 4)).trans_lt hp').not_ge hx
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hx⟩
      obtain ⟨p, hp, rfl⟩ := (m k).image_source_eq_target.symm ▸ hx
      have h1 := (hm k p).1 hp
      exact h1.trans_eq (hτ1 k p h1.le).symm
    · intro (hx : 0 < τ x)
      obtain ⟨k, p, hp, rfl⟩ := hτ2 x hx.le
      exact ⟨k, (m k).map_source ((hm k p).2 (hτ1 k p hp ▸ hx))⟩
  · exact (hjd hkl).mono (fun _ hx => hx.1.1) fun _ hx => hx.1.1
  · exact congrArg (fun t => e k (t, p.2)) (hφ4 k p.1 hp)
  · obtain ⟨p, hp, rfl⟩ := (m k).image_source_eq_target.symm ▸ hx
    have h1 := (hφ1 k p.1).2 (by linarith [(hm k p).1 hp])
    exact ⟨(φ k p.1, p.2), (lt_add_one ρ).trans_le h1, rfl⟩

/-- **Metrics and connections which are products on the ends.** -/
theorem QuaternionBundle.exists_ends_of_agreesAlong (hε : ∀ k, ε k * ε k = 1)
    {e : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) M}
    (hs : ∀ k p, p ∈ (e k).source ↔ 0 < ε k * p.1)
    (he : ∀ k, (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (e k))
    (hC : ∀ k, IsClosed (e k '' {p | 1 ≤ ε k * p.1}))
    (hd : Pairwise (onFun Disjoint fun k => (e k).target))
    (hK : ∀ r, 0 ≤ r → IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (W : F₁.Ends N ε),
      F.AgreesAlong F₁.toMetricBundle (.refl M) ∧
        ∀ k p, 4 ≤ ε k * p.1 → (W.endAt k).map p = e k p := by
  obtain ⟨T₁, F₁, W, h1, h2, -⟩ := exists_lateEnds_of_agreesAlong le_rfl hε hs he hC hd hK
  exact ⟨T₁, F₁, W, h1, by simpa only [zero_add] using h2⟩

end

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} (X : Bordism N N')

/-- All ends of a bordism. -/
private def endMap : ∀ e : ι ⊕ κ, OpenPartialHomeomorph (ℝ × (slice N N' e).Slice) X.Space
  | .inl i => X.incoming i
  | .inr k => X.outgoing k

private theorem mem_source_endMap : ∀ e p, p ∈ (X.endMap e).source ↔ 0 < endSign ι κ e * p.1
  | .inl i, p => (X.source_incoming i ▸ Iff.rfl : p ∈ (X.incoming i).source ↔ p.1 < 0).trans
      (by simp [endSign])
  | .inr k, p => (X.source_outgoing k ▸ Iff.rfl : p ∈ (X.outgoing k).source ↔ 0 < p.1).trans
      (by simp [endSign])

private theorem disjoint_endMap : Pairwise (onFun Disjoint fun e => (X.endMap e).target) := by
  rintro (i | k) (i' | k') h
  all_goals exact X.disjoint h

private theorem isCompact_compl_endMap (r : ℝ) (hr : 0 ≤ r) :
    IsCompact (⋃ e, X.endMap e '' {p | r < endSign ι κ e * p.1})ᶜ := by
  rw [iUnion_sum]
  show IsCompact ((⋃ i, X.incoming i '' {p | r < -1 * p.1}) ∪
    ⋃ k, X.outgoing k '' {p | r < 1 * p.1})ᶜ
  simpa only [neg_one_mul, one_mul, lt_neg] using X.isCompact r hr

instance : SigmaCompactSpace X.Space :=
  sigmaCompactSpace_of_isCompact_compl X.mem_source_endMap X.disjoint_endMap
    X.isCompact_compl_endMap

/-- **Every bordism** has a metric and a connection which are products on the ends, and these ends
may begin late. -/
theorem exists_model [Finite ι] [Finite κ] (ρ : ℝ) : ∃ m : X.Model,
    (∀ i, (m.ends.endAt (.inl i)).map.target ⊆ X.incoming i '' {p | p.1 < -ρ}) ∧
      ∀ k, (m.ends.endAt (.inr k)).map.target ⊆ X.outgoing k '' {p | ρ < p.1} := by
  obtain ⟨T₁, F₁, W, h1, h2, h3⟩ := QuaternionBundle.exists_lateEnds_of_agreesAlong (F := X.bundle)
    (N := slice N N') (ε := endSign ι κ) (le_max_right ρ 0) (by rintro (i | k) <;> simp [endSign])
      X.mem_source_endMap
      (by
        rintro (i | k)
        exacts [X.agreesAlong_incoming i, X.agreesAlong_outgoing k])
      (by
        rintro (i | k)
        · show IsClosed (X.incoming i '' {p | 1 ≤ -1 * p.1})
          simpa only [neg_one_mul, le_neg] using X.isClosed_incoming i
        · show IsClosed (X.outgoing k '' {p | 1 ≤ 1 * p.1})
          simpa only [one_mul] using X.isClosed_outgoing k) X.disjoint_endMap
      X.isCompact_compl_endMap
  refine ⟨⟨T₁, F₁, h1, W, fun i => ⟨max ρ 0 + 4, fun p hp => h2 (.inl i) p ?_⟩,
    fun k => ⟨max ρ 0 + 4, fun p hp => h2 (.inr k) p ?_⟩⟩, fun i => (h3 (.inl i)).trans ?_,
      fun k => (h3 (.inr k)).trans ?_⟩
  · show max ρ 0 + 4 ≤ -1 * p.1
    linarith
  · show max ρ 0 + 4 ≤ 1 * p.1
    linarith
  · refine image_mono fun p (hp : max ρ 0 < -1 * p.1) => ?_
    show p.1 < -ρ
    linarith [le_max_left ρ 0]
  · refine image_mono fun p (hp : max ρ 0 < 1 * p.1) => ?_
    show ρ < p.1
    linarith [le_max_left ρ 0]

theorem nonempty_model [Finite ι] [Finite κ] : Nonempty X.Model :=
  ⟨(X.exists_model 0).choose⟩

end Bordism

end FurtherProofs.InstantonKnot

/-
Integrals over the part of a four-manifold before given times on its ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral

/-!
# Parts of manifolds with ends

The ends of a four-manifold are cut off at given times, which may differ.  An integral over the
manifold is the sum of those over the rest and over the ends.  If some of the ends are joined in a
long neck, the necks are cut at two times each.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.before W t`: the part before the times `t`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.swap W`: the ends in the other order.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.integral_eq_before_add`: manifolds with ends.
* `FurtherProofs.InstantonKnot.LongNeck.setIntegral_before`: manifolds with a long neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle.Ends

/-- The ends in the other order. -/
def swap (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) :
    F.Ends (Sum.elim N' N) (Sum.elim ε' ε) where
  endAt
    | .inl k => W.endAt (.inr k)
    | .inr k => W.endAt (.inl k)
  sign_mul_self
    | .inl k => W.sign_mul_self (.inr k)
    | .inr k => W.sign_mul_self (.inl k)
  time := W.time
  isEndSystem := by
    convert W.isEndSystem.comp (Equiv.sumComm κ' κ).bijective using 2 with k
    rcases k with k | k <;> rfl

/-- The part of a manifold with ends before the times `t k` on the ends `k`. -/
def before (W : F.Ends N ε) (t : κ → ℝ) : Set M :=
  (⋃ k, (W.endAt k).map '' {p | t k < ε k * p.1})ᶜ

theorem before_swap (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) (t : κ → ℝ) (t' : κ' → ℝ) :
    W.swap.before (Sum.elim t' t) = W.before (Sum.elim t t') := by
  rw [before, before, iUnion_sum, iUnion_sum, union_comm]
  rfl

variable {W : F.Ends N ε} {t : κ → ℝ}

theorem mem_before {x : M} :
    x ∈ W.before t ↔ ∀ (k : κ) (p : ℝ × (N k).Slice), t k < ε k * p.1 → (W.endAt k).map p ≠ x := by
  simp only [before, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_exists, not_and]

/-- The points of the ends. -/
theorem map_mem_before (ht : ∀ k, 0 ≤ t k) {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    (W.endAt k).map p ∈ W.before t ↔ ε k * p.1 ≤ t k := by
  refine ⟨fun h => not_lt.1 fun h' => mem_before.1 h k p h' rfl, fun h => mem_before.2 ?_⟩
  intro l q hq hqp
  have h1 := ((W.endAt k).mem_source_map p).2 hp
  have h2 := ((W.endAt l).mem_source_map q).2 ((ht l).trans_lt hq)
  rcases eq_or_ne l k with rfl | hl
  · rw [(W.endAt l).map.injOn h2 h1 hqp] at hq
    exact h.not_gt hq
  · refine disjoint_left.1 (W.isEndSystem.disjoint hl) ((W.endAt l).map.map_source h2) ?_
    exact hqp ▸ (W.endAt k).map.map_source h1

theorem subset_source_map (ht : ∀ k, 0 ≤ t k) (k : κ) :
    {p : ℝ × (N k).Slice | t k < ε k * p.1} ⊆ (W.endAt k).map.source :=
  fun p hp => ((W.endAt k).mem_source_map p).2 ((ht k).trans_lt hp)

theorem isOpen_image_map (ht : ∀ k, 0 ≤ t k) (k : κ) :
    IsOpen ((W.endAt k).map '' {p | t k < ε k * p.1}) :=
  (W.endAt k).map.isOpen_image_of_subset_source
    (isOpen_lt continuous_const (continuous_fst.const_mul _)) (subset_source_map ht k)

theorem isClosed_before (W : F.Ends N ε) (ht : ∀ k, 0 ≤ t k) : IsClosed (W.before t) :=
  (isOpen_iUnion fun k => isOpen_image_map ht k).isClosed_compl

theorem before_mono {t' : κ → ℝ} (h : ∀ k, t k ≤ t' k) : W.before t ⊆ W.before t' :=
  fun _ hx => mem_before.2 fun k p hp => mem_before.1 hx k p ((h k).trans_lt hp)

/-- The part before one time on all ends. -/
theorem before_const (W : F.Ends N ε) {t : ℝ} (ht : 0 ≤ t) :
    (W.before fun _ => t) = {x | W.time x ≤ t} := by
  ext x
  refine mem_before.trans ⟨fun h => ?_, fun h k p hp hx => ?_⟩
  · by_contra hx
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (ht.trans_lt (lt_of_not_ge hx))
    have h1 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
    exact h k p ((lt_of_not_ge hx).trans_eq h1) rfl
  · have h1 : W.time ((W.endAt k).map p) = ε k * p.1 :=
      W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 (ht.trans_lt hp))
    exact (hp.trans_eq (h1.symm.trans (congrArg W.time hx))).not_ge h

end QuaternionBundle.Ends

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- Images of closed sets are measurable. -/
private theorem measurableSet_image {L : Type*} [TopologicalSpace L] {j : OpenPartialHomeomorph L M}
    {S : Set L} (hS : S ⊆ j.source) (hc : IsClosed S) : MeasurableSet (j '' S) := by
  have h1 : j '' S = j.target \ (j.target ∩ j.symm ⁻¹' Sᶜ) := by
    rw [j.image_eq_target_inter_inv_preimage hS, sdiff_self_inter, preimage_compl, sdiff_compl]
  rw [h1]
  exact j.open_target.measurableSet.diff
    (j.isOpen_inter_preimage_symm hc.isOpen_compl).measurableSet

section Image

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] {T' : MetricFrame I₁ L 4} {j : OpenPartialHomeomorph L M}
  (h : T'.IsIdentification T j) {S : Set L} (hS : S ⊆ j.source) (hm : MeasurableSet (j '' S))
  {f : M → ℝ} (hf : IntegrableOn f (j '' S) T.volume)
include h hS hm

private theorem map_restrict_image :
    (T'.volume.restrict S).map j = T.volume.restrict (j '' S) := by
  have h1 := congrArg (fun μ => μ.restrict (j '' S)) h.map_restrict
  simpa only [Measure.restrict_map_of_aemeasurable h.aemeasurable hm,
    Measure.restrict_restrict' j.open_source.measurableSet, j.injOn.preimage_image_inter hS,
    Measure.restrict_restrict_of_subset (j.mapsTo.mono_left hS).image_subset] using h1

include hf

private theorem integrableOn_comp : IntegrableOn (fun x => f (j x)) S T'.volume := by
  rw [IntegrableOn, ← map_restrict_image h hS hm] at hf
  exact hf.comp_aemeasurable (h.aemeasurable.mono_set hS)

/-- Integrals over sets carried along. -/
private theorem setIntegral_image :
    ∫ y in j '' S, f y ∂T.volume = ∫ x in S, f (j x) ∂T'.volume := by
  have h1 := hf.aestronglyMeasurable
  rw [← map_restrict_image h hS hm] at h1 ⊢
  exact integral_map (h.aemeasurable.mono_set hS) h1

end Image

variable [J.Boundaryless]

/-- The slices of an end have measure zero. -/
private theorem QuaternionBundle.EndAt.ae_ne [BoundarylessManifold I M] [SigmaCompactSpace M]
    {N : SliceDatum J} {ε : ℝ} (e : F.EndAt N ε) (c : ℝ) :
    ∀ᵐ x ∂T.volume, x ∈ e.map.target → (e.map.symm x).1 ≠ c := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N.Slice
  have h1 : ∀ᵐ p ∂N.frame.cylinder.volume, p.1 ≠ c := by
    rw [N.frame.volume_cylinder]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume _)
  have h2 := e.isIdentification.toIsIdentification.symm
  exact h2.ae_comp (p := fun q : ℝ × N.Slice => q.1 ≠ c) h1

namespace QuaternionBundle.Ends

/-- **Integrals over a manifold with ends**, with different times on the ends. -/
theorem integral_eq_before_add [Finite κ] (W : F.Ends N ε) {f : M → ℝ} (hf : Integrable f T.volume)
    {t : κ → ℝ} (ht : ∀ k, 0 ≤ t k) :
    ∫ x, f x ∂T.volume = ∫ x in W.before t, f x ∂T.volume + ∑ᶠ k,
      ∫ p in {p | t k < ε k * p.1}, f ((W.endAt k).map p) ∂(N k).frame.cylinder.volume := by
  cases nonempty_fintype κ
  have hs (k : κ) := subset_source_map (W := W) ht k
  have hm (k : κ) := (isOpen_image_map (W := W) ht k).measurableSet
  rw [← integral_add_compl (W.isClosed_before ht).measurableSet hf, before, compl_compl,
    finsum_eq_sum_of_fintype]
  refine congrArg (_ + ·) ?_
  rw [integral_iUnion_fintype hm (fun k l hkl => (W.isEndSystem.disjoint hkl).mono
    ((W.endAt k).map.mapsTo.mono_left (hs k)).image_subset
    ((W.endAt l).map.mapsTo.mono_left (hs l)).image_subset) fun k => hf.integrableOn]
  exact Finset.sum_congr rfl fun k _ =>
    setIntegral_image (W.endAt k).isIdentification.toIsIdentification (hs k) (hm k) hf.integrableOn

/-- Integrals over the part between two times on each end. -/
theorem setIntegral_before_eq_add [Finite κ] (W : F.Ends N ε) {f : M → ℝ} {t t' : κ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (htt' : ∀ k, t k ≤ t' k) (hf : IntegrableOn f (W.before t') T.volume) :
    ∫ x in W.before t', f x ∂T.volume = ∫ x in W.before t, f x ∂T.volume + ∑ᶠ k,
      ∫ p in {p | t k < ε k * p.1 ∧ ε k * p.1 ≤ t' k}, f ((W.endAt k).map p)
        ∂(N k).frame.cylinder.volume := by
  have ht' (k : κ) : 0 ≤ t' k := (ht k).trans (htt' k)
  have hm := (W.isClosed_before ht').measurableSet
  have h1 := W.integral_eq_before_add (hf.integrable_indicator hm) ht
  rw [integral_indicator hm] at h1
  rw [h1]
  refine congrArg₂ (· + ·) (setIntegral_congr_fun (W.isClosed_before ht).measurableSet fun x hx =>
    indicator_of_mem (before_mono htt' hx) f) (finsum_congr fun k => ?_)
  have h2 : MeasurableSet {p : ℝ × (N k).Slice | ε k * p.1 ≤ t' k} :=
    measurableSet_le (measurable_fst.const_mul _) measurable_const
  have h3 : {p : ℝ × (N k).Slice | t k < ε k * p.1 ∧ ε k * p.1 ≤ t' k} =
      {p | t k < ε k * p.1} ∩ {p | ε k * p.1 ≤ t' k} := rfl
  rw [h3, ← setIntegral_indicator h2]
  refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_fst.const_mul _))
    fun p hp => ?_
  have h4 := map_mem_before (W := W) ht' ((ht k).trans_lt hp)
  by_cases hp' : ε k * p.1 ≤ t' k
  · rw [indicator_of_mem (h4.2 hp'), indicator_of_mem (show p ∈ {p | ε k * p.1 ≤ t' k} from hp')]
  · rw [indicator_of_notMem (mt h4.1 hp'),
      indicator_of_notMem (show p ∉ {p | ε k * p.1 ≤ t' k} from hp')]

omit [J.Boundaryless] in
/-- Continuous functions are integrable before given times. -/
theorem integrableOn_before [BoundarylessManifold I M] [T2Space M] [Finite κ] (W : F.Ends N ε)
    {f : M → ℝ} (hf : Continuous f) (t : κ → ℝ) : IntegrableOn f (W.before t) T.volume := by
  obtain ⟨c, hc⟩ := (finite_range t).bddAbove
  refine (hf.continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le (max 0 c))).mono_set ?_
  rw [← W.before_const (le_max_left _ _)]
  exact before_mono fun k => (hc (mem_range_self k)).trans (le_max_right _ _)

end QuaternionBundle.Ends

end One

section Neck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

namespace LongNeck

open QuaternionBundle.Ends

variable {X : LongNeck T' s T'' s' T r} {a b : η → ℝ} {t : κ → ℝ} {t' : κ' → ℝ}

/-- The part of a half before times on the neck lies in the manifold with the neck. -/
theorem lt_of_mem_before {σ : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (hr : 0 < r)
    (ha : ∀ k, a k < 2 * r + 3) (ht : ∀ k, 0 ≤ Sum.elim a t k) {x : L}
    (hx : x ∈ W'.before (Sum.elim a t)) : s x < 2 * r := by
  by_cases h : x ∈ ⋃ k, (W'.toEnd (.inl k)).toEnd.map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨p, hp, rfl⟩ := (W'.toEnd (.inl k)).toEnd.map.surjOn hk
    have hp' := ((W'.endAt (.inl k)).mem_source_map p).1 hp
    rw [hs.apply_map k p hp, lateTime_lt_iff (by linarith)]
    have h1 := (W'.map_mem_before ht hp').1 hx
    have h2 : σ * p.1 ≤ a k := h1
    show σ * p.1 - 1 < _
    linarith [ha k]
  · rw [hs.eq_neg_one x h]
    linarith

/-- The points of one half before given times on the outer ends. -/
theorem left_mem_before {σ σ' : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => σ') ε')}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s')
    (hW : ∀ (k : κ) (p : ℝ × (N k).Slice), 0 < ε k * p.1 →
      (W.endAt (.inl k)).map p = X.left ((W'.endAt (.inr k)).map p))
    (hW' : ∀ (k : κ') (p : ℝ × (N' k).Slice), 0 < ε' k * p.1 →
      (W.endAt (.inr k)).map p = X.right ((W''.endAt (.inr k)).map p))
    (ht : ∀ k, 0 ≤ t k) (ht' : ∀ k, 0 ≤ t' k) {x : L} (hx : s x < 2 * r) :
    X.left x ∈ W.before (Sum.elim t t') ↔
      ∀ (k : κ) (p : ℝ × (N k).Slice), t k < ε k * p.1 → (W'.endAt (.inr k)).map p ≠ x := by
  have hx' : x ∈ X.left.source := X.isNeckHalf_left.source_eq.symm ▸ hx
  rw [mem_before, Sum.forall]
  refine ⟨fun h k p hp hpx => h.1 k p hp ?_, fun h => ⟨fun k p hp hpx => h k p hp ?_,
    fun k p hp hpx => ?_⟩⟩
  · rw [hW k p ((ht k).trans_lt hp), hpx]
  · have hp' : 0 < ε k * p.1 := (ht k).trans_lt hp
    rw [hW k p hp'] at hpx
    refine X.left.injOn ?_ hx' hpx
    rw [X.isNeckHalf_left.source_eq]
    exact (hs.apply_inr k hp').trans_lt (by linarith [X.pos])
  · have hp' : 0 < ε' k * p.1 := (ht' k).trans_lt hp
    have h1 := hs'.apply_inr k hp'
    have h2 := X.isNeckHalf_right.apply_eq _ (h1.trans_lt (by linarith [X.pos]))
    have h3 := X.isNeckHalf_left.apply_eq x hx
    rw [← hW' k p hp', hpx, h1] at h2
    linarith

variable (hX : X.JoinsEnds F W' W'') (hb : ∀ k, 3 < b k) (hb' : ∀ k, b k < 2 * r + 3)
  (ht : ∀ k, 0 ≤ t k) (ht' : ∀ k, 0 ≤ t' k)
include hX hb hb' ht ht'

/-- The neck is cut into two parts, which meet in a slice. -/
private theorem before_eq_union (hW : X.HasOuterEnds W' W'' W) : W.before (Sum.elim t t') =
    X.left '' W'.before (Sum.elim (fun k => 2 * r + 6 - b k) t) ∪
      X.right '' W''.before (Sum.elim b t') := by
  have h0 : ∀ l, 0 ≤ Sum.elim b t' l := Sum.forall.2 ⟨fun k => zero_le_three.trans (hb k).le, ht'⟩
  have h0' : ∀ l, 0 ≤ Sum.elim (fun k => 2 * r + 6 - b k) t l :=
    Sum.forall.2 ⟨fun k => sub_nonneg.2 (by linarith [hb' k]), ht⟩
  have h1 {x : L} (hx : s x < 2 * r) := left_mem_before (W := W) hX.isEndTime_left
    hX.isEndTime_right hW.apply_left hW.apply_right ht ht' hx
  have h2 {x : R} (hx : s' x < 2 * r) := left_mem_before (X := X.swap) (W := W.swap)
    hX.isEndTime_right hX.isEndTime_left hW.apply_right hW.apply_left ht' ht hx
  rw [before_swap] at h2
  refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
  · by_cases hy' : y ∈ X.left.target
    · obtain ⟨x, hx, rfl⟩ := X.left.surjOn hy'
      rw [X.isNeckHalf_left.source_eq] at hx
      by_cases h3 : ∀ (k : η) (p : ℝ × (K k).Slice), 2 * r + 6 - b k < 1 * p.1 →
          (W'.endAt (.inl k)).map p ≠ x
      · exact .inl ⟨x, mem_before.2 (Sum.forall.2 ⟨h3, (h1 hx).1 hy⟩), rfl⟩
      · push Not at h3
        obtain ⟨k, p, hp, rfl⟩ := h3
        have h4 : s _ < 2 * r := hx
        rw [hX.isEndTime_left.apply_inl k (by linarith [hb' k]),
          lateTime_lt_iff (by linarith [X.pos])] at h4
        refine .inr ⟨_, (map_mem_before h0 ?_).2 ?_,
          (hX.apply_neck k p.1 p.2 ⟨by linarith [hb' k], by linarith⟩).symm⟩
        · show 0 < -1 * (p.1 - (2 * r + 6))
          linarith
        · show -1 * (p.1 - (2 * r + 6)) ≤ b k
          linarith
    · rw [X.isNeckHalf_left.target_eq] at hy'
      have h3 : r ≤ X.time y := not_lt.1 hy'
      obtain ⟨x, hx, rfl⟩ := X.right.surjOn (by
        rw [X.isNeckHalf_right.target_eq]
        show -X.time y < r
        linarith [X.pos] : y ∈ X.right.target)
      rw [X.isNeckHalf_right.source_eq] at hx
      have h4 := X.isNeckHalf_right.apply_eq x hx
      refine .inr ⟨x, mem_before.2 (Sum.forall.2 ⟨fun k p hp hpx => ?_, (h2 hx).1 hy⟩), rfl⟩
      have h5 : b k < -1 * p.1 := hp
      have h6 := hX.isEndTime_right.apply_inl k (p := p) (by linarith [hb k])
      rw [hpx, lateTime_of_ge (by linarith [hb k])] at h6
      linarith [hb k]
  · rintro _ ⟨x, hx, rfl⟩
    exact (h1 (lt_of_mem_before hX.isEndTime_left X.pos (fun k => by linarith [hb k]) h0' hx)).2
      (Sum.forall.1 (mem_before.1 hx)).2
  · rintro _ ⟨x, hx, rfl⟩
    exact (h2 (lt_of_mem_before hX.isEndTime_right X.pos hb' h0 hx)).2
      (Sum.forall.1 (mem_before.1 hx)).2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [J.Boundaryless] [Finite η]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L]

/-- The two parts meet in a set of measure zero. -/
private theorem ae_notMem : ∀ᵐ y ∂T.volume,
    y ∉ X.left '' W'.before (Sum.elim (fun k => 2 * r + 6 - b k) t) ∩
      X.right '' W''.before (Sum.elim b t') := by
  have h0 : ∀ l, 0 ≤ Sum.elim b t' l := Sum.forall.2 ⟨fun k => zero_le_three.trans (hb k).le, ht'⟩
  have h0' : ∀ l, 0 ≤ Sum.elim (fun k => 2 * r + 6 - b k) t l :=
    Sum.forall.2 ⟨fun k => sub_nonneg.2 (by linarith [hb' k]), ht⟩
  have h2 : ∀ᵐ x ∂T'.volume, ∀ k : η, x ∈ (W'.endAt (.inl k)).map.target →
      ((W'.endAt (.inl k)).map.symm x).1 ≠ 2 * r + 6 - b k :=
    ae_all_iff.2 fun k => (W'.endAt (.inl k)).ae_ne _
  filter_upwards [X.isNeckHalf_left.toIsIdentification.symm.ae_comp h2] with y hy
  rintro ⟨⟨x, hx, rfl⟩, x', hx', hxx'⟩
  have h3 := lt_of_mem_before hX.isEndTime_left X.pos (fun k => by linarith [hb k]) h0' hx
  have h4 := lt_of_mem_before hX.isEndTime_right X.pos hb' h0 hx'
  have h5 : x ∈ X.left.source := X.isNeckHalf_left.source_eq.symm ▸ h3
  have h6 := X.isNeckHalf_left.apply_eq x h3
  have h7 := X.isNeckHalf_right.apply_eq x' h4
  rw [hxx', h6] at h7
  have h8 : x ∈ ⋃ k, (W'.toEnd (.inl k)).toEnd.map.target := by
    by_contra h
    linarith [hX.isEndTime_left.eq_neg_one x h]
  obtain ⟨k, hk⟩ := mem_iUnion.1 h8
  refine hy (X.left.map_source h5) k ((X.left.left_inv h5).symm ▸ hk) ?_
  rw [X.left.left_inv h5]
  obtain ⟨p, hp, rfl⟩ := (W'.endAt (.inl k)).map.surjOn hk
  have h9 : 0 < 1 * p.1 := ((W'.endAt (.inl k)).mem_source_map p).1 hp
  have h10 : 1 * p.1 ≤ 2 * r + 6 - b k := (map_mem_before h0' h9).1 hx
  have h11 : 2 < 1 * p.1 - 1 := by
    rw [← lateTime_pos_iff, ← hX.isEndTime_left.apply_inl k h9]
    linarith
  have h12 := hX.apply_neck k p.1 p.2 ⟨by linarith, by linarith [hb k]⟩
  have h13 : 0 < -1 * (p.1 - (2 * r + 6)) := by linarith [hb k]
  have h14 : x' = (W''.endAt (.inl k)).map (p.1 - (2 * r + 6), p.2) := by
    refine X.right.injOn (X.isNeckHalf_right.source_eq.symm ▸ h4) ?_ (hxx'.trans h12)
    rw [X.isNeckHalf_right.source_eq]
    refine (hX.isEndTime_right.apply_inl k (p := (p.1 - (2 * r + 6), p.2)) h13).trans_lt
      ((lateTime_lt_iff (by linarith [X.pos])).2 ?_)
    show -1 * (p.1 - (2 * r + 6)) - 1 < _
    linarith
  have h15 : -1 * (p.1 - (2 * r + 6)) ≤ b k := (map_mem_before h0 h13).1 (h14 ▸ hx')
  rw [(W'.endAt (.inl k)).map.left_inv hp]
  linarith

omit hX hb hb' ht ht'

variable [Finite κ] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I R]
  [SigmaCompactSpace R]

/-- **Integrals over a manifold with a neck**: the halves and the part between them. -/
theorem setIntegral_before (X : LongNeck T' s T'' s' T r) (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) {f : M → ℝ} {a b : η → ℝ} {t : κ → ℝ} {t' : κ' → ℝ}
    (ha : ∀ k, 3 < a k) (hb : ∀ k, 3 < b k) (hab : ∀ k, a k + b k ≤ 2 * r + 6)
    (ht : ∀ k, 0 ≤ t k) (ht' : ∀ k, 0 ≤ t' k)
    (hf : IntegrableOn f (W.before (Sum.elim t t')) T.volume) :
    ∫ x in W.before (Sum.elim t t'), f x ∂T.volume =
      ∫ x in W'.before (Sum.elim a t), f (X.left x) ∂T'.volume +
      ∫ x in W''.before (Sum.elim b t'), f (X.right x) ∂T''.volume +
      ∑ᶠ k, ∫ p in {p : ℝ × (K k).Slice | a k < p.1 ∧ p.1 ≤ 2 * r + 6 - b k},
        f (X.left ((W'.endAt (.inl k)).map p)) ∂(K k).frame.cylinder.volume := by
  cases nonempty_fintype η
  cases nonempty_fintype κ
  have hb' (k : η) : b k < 2 * r + 3 := by linarith [ha k, hab k]
  have h0 : ∀ l, 0 ≤ Sum.elim b t' l := Sum.forall.2 ⟨fun k => zero_le_three.trans (hb k).le, ht'⟩
  have h0' : ∀ l, 0 ≤ Sum.elim (fun k => 2 * r + 6 - b k) t l :=
    Sum.forall.2 ⟨fun k => sub_nonneg.2 (by linarith [hb' k]), ht⟩
  have h0'' : ∀ l, 0 ≤ Sum.elim a t l := Sum.forall.2 ⟨fun k => zero_le_three.trans (ha k).le, ht⟩
  have h1 : W'.before (Sum.elim (fun k => 2 * r + 6 - b k) t) ⊆ X.left.source := fun x hx => by
    rw [X.isNeckHalf_left.source_eq]
    exact lt_of_mem_before hX.isEndTime_left X.pos (fun k => by linarith [hb k]) h0' hx
  have h2 : W''.before (Sum.elim b t') ⊆ X.right.source := fun x hx => by
    rw [X.isNeckHalf_right.source_eq]
    exact lt_of_mem_before hX.isEndTime_right X.pos hb' h0 hx
  have h3 := measurableSet_image h1 (W'.isClosed_before h0')
  have h4 := measurableSet_image h2 (W''.isClosed_before h0)
  rw [before_eq_union hX hb hb' ht ht' hW] at hf ⊢
  have h5 := X.isNeckHalf_left.toIsIdentification
  rw [setIntegral_union₀ (measure_eq_zero_iff_ae_notMem.2 (ae_notMem hX hb hb' ht ht'))
    h4.nullMeasurableSet hf.left_of_union hf.right_of_union,
    setIntegral_image h5 h1 h3 hf.left_of_union,
    setIntegral_image X.isNeckHalf_right.toIsIdentification h2 h4 hf.right_of_union,
    W'.setIntegral_before_eq_add h0'' ?_ (integrableOn_comp h5 h1 h3 hf.left_of_union),
    add_right_comm, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, finsum_eq_sum_of_fintype]
  · refine congrArg (_ + ·) ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_eq_zero fun k _ => ?_)).trans (add_zero _))
    · simp only [Sum.elim_inl, one_mul]
      rfl
    · exact setIntegral_eq_zero_of_forall_eq_zero fun p hp => absurd hp.2 (not_le.2 hp.1)
  · exact Sum.forall.2 ⟨fun k => le_sub_iff_add_le.2 (hab k), fun _ => le_rfl⟩

end LongNeck

end Neck

end FurtherProofs.InstantonKnot

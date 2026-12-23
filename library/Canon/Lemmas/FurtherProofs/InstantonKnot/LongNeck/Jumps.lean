/-
Gauge transformations of the halves of a long neck which differ by given ones on the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.SectionPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ExtendGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Matched

/-!
# Gauge transformations with given jumps on the necks

Let some of the ends of two four-manifolds be joined in long necks.  Given gauge transformations
`h k` of the slices of the necks, the two manifolds have gauge transformations `g` and `g'` which do
not depend on the time far out on the ends and satisfy `g = h k g'` on the necks.  For the pairs of
such sections are the sections of one bundle over the joined manifold.  The zeros of a section can
be moved into the ends which are left, and the time is held there before they come.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.AreJumps`: gauge transformations of the
  slices of the necks which are such quotients.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.CanBeJoined`: pairs of connections on the
  halves such that all gauge transformations between their limits are jumps.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.areJumps`: all gauge transformations are jumps.
* `FurtherProofs.InstantonKnot.LongNeck.canBeJoined`: all pairs can be joined.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace lateTime)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'} {s : L → ℝ}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''} {s' : R → ℝ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {r : ℝ}

/-- The time on the necks is constant on the other ends. -/
private theorem endTime_map_inr {δ : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) {k : κ} {p : ℝ × (N k).Slice}
    (hp : 0 < ε k * p.1) : s ((W'.endAt (.inr k)).map p) = -1 := by
  refine hs.eq_neg_one _ fun h1 => ?_
  obtain ⟨l, hl⟩ := mem_iUnion.1 h1
  exact disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl l) (j := .inr k) (by simp)) hl
    ((W'.endAt (.inr k)).map.map_source (((W'.endAt (.inr k)).mem_source_map p).2 hp))

/-- **A gauge transformation of one half**, from one on the joined manifold which is defined up to
the middle of the neck and up to the time `3` on the ends that are left. -/
private theorem exists_gauge_half {δ : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (hr : 0 < r)
    {j : OpenPartialHomeomorph L M} (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hjs : j.source = {x | s x < 2 * r}) {p : M → ℍ[ℝ]} {O : Set M}
    (hO : ∀ x ∈ j.source, j x ∈ O → ∃ k, ∃ q : ℝ × (N k).Slice, 3 < ε k * q.1 ∧
      (W'.endAt (.inr k)).map q = x)
    (hp : ∀ x, s x ≤ r → j x ∉ O → F.IsSmoothAt p (j x) ∧ ‖p (j x)‖ = 1) :
    ∃ g ∈ F'.gaugeGroup, ∃ v : ∀ k, (Sum.elim K N k).Slice → ℍ[ℝ],
      (∀ k, v k ∈ (Sum.elim K N k).bundle.gaugeGroup) ∧
      (∀ k t y, 2 < Sum.elim (fun _ => δ) ε k * t → g ((W'.endAt k).map (t, y)) = v k y) ∧
      ∀ k y, v (.inl k) y = p (j ((W'.endAt (.inl k)).map (δ * (r + 3), y))) := by
  obtain ⟨g, hg, hv⟩ := exists_mem_gaugeGroup_held (Φ := W'.toEnd) W'.isEndSystem
    (c := Sum.elim (fun _ => r + 3) fun _ => 3) (w := p ∘ j) (fun k => by
      rcases k with k | k
      · show 2 ≤ r + 3
        linarith
      · show (2 : ℝ) ≤ 3
        norm_num) fun x hx => by
    have hxr : s x ≤ r := by
      by_cases hxK : x ∈ ⋃ k, (W'.toEnd (.inl k)).toEnd.map.target
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxK
        obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (W'.endAt (.inl k)).map.source, (W'.endAt (.inl k)).map q = x :=
          ⟨_, (W'.endAt (.inl k)).map.map_target hk, (W'.endAt (.inl k)).map.right_inv hk⟩
        have h1 : δ * q.1 ≤ r + 3 := (W'.isEndSystem.apply_map (.inl k) q hq).symm.trans_le
          (hx (.inl k) hk)
        refine (hs.apply_map k q hq).trans_le
          ((PropertyP.monotone_lateTime (?_ : _ ≤ r + 2)).trans_eq ?_)
        · show δ * q.1 - 1 ≤ _
          linarith
        · rw [PropertyP.lateTime_of_ge (by linarith), add_sub_cancel_right]
      · rw [hs.eq_neg_one x hxK]
        linarith
    have hxs : x ∈ j.source := by
      rw [hjs]
      exact hxr.trans_lt (by linarith)
    have h1 := hp x hxr fun h1 => by
      obtain ⟨k, q, hq, rfl⟩ := hO x hxs h1
      have hq' : q ∈ (W'.endAt (.inr k)).map.source :=
        ((W'.endAt (.inr k)).mem_source_map q).2 (three_pos.trans hq)
      exact hq.not_ge ((W'.isEndSystem.apply_map (.inr k) q hq').symm.trans_le
        (hx (.inr k) ((W'.endAt (.inr k)).map.map_source hq')))
    exact ⟨(hj.isSmoothAt_comp_iff hxs).2 h1.1, h1.2⟩
  exact ⟨g, hg, _, fun k => (hv k).1, fun k t y ht => (hv k).2 t y (le_of_lt ht), fun k y => rfl⟩

/-- **Jumps on the necks**: there are gauge transformations `g` and `g'` of the halves which do not
depend on the time far out and satisfy `g = h k g'` on the neck `k`. -/
def QuaternionBundle.Ends.AreJumps (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (h : ∀ k, (K k).Slice → ℍ[ℝ]) : Prop :=
  ∃ g ∈ F'.gaugeGroup, ∃ g' ∈ F''.gaugeGroup, ∃ (v : ∀ k, (Sum.elim K N k).Slice → ℍ[ℝ])
    (v' : ∀ k, (Sum.elim K N' k).Slice → ℍ[ℝ]) (c : ℝ),
    (∀ k, v k ∈ (Sum.elim K N k).bundle.gaugeGroup) ∧
    (∀ k, v' k ∈ (Sum.elim K N' k).bundle.gaugeGroup) ∧
    (∀ k t y, c < Sum.elim (fun _ => 1) ε k * t → g ((W'.endAt k).map (t, y)) = v k y) ∧
    (∀ k t y, c < Sum.elim (fun _ => -1) ε' k * t → g' ((W''.endAt k).map (t, y)) = v' k y) ∧
    ∀ k y, v (.inl k) y = h k y * v' (.inl k) y

/-- The connections `a` and `b` on the halves **can be joined**: gauge transformations which carry
the limits of a transform of `a` on the neck to those of a transform of `b` are jumps. -/
def QuaternionBundle.Ends.CanBeJoined [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [MeasurableSpace R] [BorelSpace R] (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (a : L → FormSpace)
    (b : R → FormSpace) : Prop :=
  ∀ A A' B B', F'.IsGaugeEquivalent a A → F''.IsGaugeEquivalent b A' → W'.IsAsymptotic A B →
    W''.IsAsymptotic A' B' → ∀ h : ∀ k, (K k).Slice → ℍ[ℝ], (∀ k, h k ∈ (K k).bundle.gaugeGroup) →
      (∀ k, (K k).bundle.gaugeTransform (h k) (B (.inl k)) = B' (.inl k)) → W'.AreJumps W'' h

/-- Transforms of connections which can be joined can be joined. -/
theorem QuaternionBundle.Ends.CanBeJoined.of_isGaugeEquivalent [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a a₁ : L → FormSpace}
    {b b₁ : R → FormSpace} (h : W'.CanBeJoined W'' a b) (ha : F'.IsGaugeEquivalent a a₁)
    (hb : F''.IsGaugeEquivalent b b₁) : W'.CanBeJoined W'' a₁ b₁ := fun _ _ _ _ h₁ h₂ =>
  h _ _ _ _ (ha.trans h₁) (hb.trans h₂)

namespace LongNeck

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} (X : LongNeck T' s T'' s' T r)
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

/-- The ends which are left are ends of the one or the other half. -/
private theorem exists_outer_eq (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) {z : M}
    (hz : 0 < W.time z) :
    (∃ k, ∃ p : ℝ × (N k).Slice, ε k * p.1 = W.time z ∧
      (W'.endAt (.inr k)).map p ∈ X.left.source ∧ X.left ((W'.endAt (.inr k)).map p) = z ∧
      X.time z = -1 - r) ∨
    ∃ k, ∃ p : ℝ × (N' k).Slice, ε' k * p.1 = W.time z ∧
      (W''.endAt (.inr k)).map p ∈ X.right.source ∧ X.right ((W''.endAt (.inr k)).map p) = z ∧
      -X.time z = -1 - r := by
  have hr := X.pos
  obtain ⟨k, p, hp, hpz⟩ := W.isEndSystem.exists_map_eq hz
  have ht := W.isEndSystem.apply_map k p hp
  rw [hpz] at ht
  rcases k with k | k
  · have hp0 : 0 < ε k * p.1 := hz.trans_eq ht
    have h1 := endTime_map_inr hX.isEndTime_left hp0
    have h2 : X.left ((W'.endAt (.inr k)).map p) = z := (hW.apply_left k p hp0).symm.trans hpz
    refine .inl ⟨k, p, ht.symm, ?_, h2, ?_⟩
    · rw [X.isNeckHalf_left.source_eq]
      show s _ < _
      linarith
    · rw [← h2, X.isNeckHalf_left.apply_eq _ (by linarith), h1]
  · have hp0 : 0 < ε' k * p.1 := hz.trans_eq ht
    have h1 := endTime_map_inr hX.isEndTime_right hp0
    have h2 : X.right ((W''.endAt (.inr k)).map p) = z := (hW.apply_right k p hp0).symm.trans hpz
    refine .inr ⟨k, p, ht.symm, ?_, h2, ?_⟩
    · rw [X.isNeckHalf_right.source_eq]
      show s' _ < _
      linarith
    · rw [← h2, X.isNeckHalf_right.apply_eq _ (by linarith), h1]

/-- Each component contains late points if it contains points of the ends. -/
private theorem exists_mem_connectedComponent {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} (hM : ∀ x : M, ∃ y ∈ connectedComponent x, ∃ k, y ∈ (W.endAt k).map.target)
    (x : M) : ∃ y ∈ connectedComponent x, 3 < W.time y := by
  obtain ⟨y, hy, k, hk⟩ := hM x
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (W.endAt k).map.source, (W.endAt k).map q = y :=
    ⟨_, (W.endAt k).map.map_target hk, (W.endAt k).map.right_inv hk⟩
  have hsq (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hc {t : ℝ} (ht : 0 < t) : (ε k * t, q.2) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 (by rwa [hsq])
  have h1 : IsPreconnected ((fun t => (W.endAt k).map (ε k * t, q.2)) '' Ioi 0) :=
    isPreconnected_Ioi.image _ fun t ht => (ContinuousAt.comp (f := fun t => (ε k * t, q.2))
      ((W.endAt k).map.continuousAt (hc ht)) (by fun_prop)).continuousWithinAt
  refine ⟨(W.endAt k).map (ε k * 4, q.2), ?_, ?_⟩
  · rw [connectedComponent_eq hy]
    exact h1.subset_connectedComponent ⟨ε k * q.1, ((W.endAt k).mem_source_map q).1 hq, by
      beta_reduce
      rw [hsq]⟩ ⟨4, mem_Ioi.2 four_pos, rfl⟩
  · refine lt_of_lt_of_eq ?_ (W.isEndSystem.apply_map k _ (hc four_pos)).symm
    show (3 : ℝ) < ε k * (ε k * 4)
    rw [hsq]
    norm_num

/-- **Jumps from gauge transformations on the joined manifold**: `p` is defined on the left and `p'`
on the right, up to the time `3` on the ends that are left. -/
theorem areJumps_of_gaugePair (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    {h : ∀ k, (K k).Slice → ℍ[ℝ]} {p p' : M → ℍ[ℝ]}
    (hp : ∀ z, X.time z ≤ 0 → W.time z ≤ 3 → F.IsSmoothAt p z ∧ ‖p z‖ = 1)
    (hp' : ∀ z, 0 ≤ X.time z → W.time z ≤ 3 → F.IsSmoothAt p' z ∧ ‖p' z‖ = 1)
    {f : M → ℍ[ℝ]} (hpp : ∀ z, X.time z = 0 → p z = f z * p' z)
    (hf : ∀ k, ∀ p ∈ (W'.endAt (.inl k)).map.source, (W'.endAt (.inl k)).map p ∈ X.left.source →
      f (X.left ((W'.endAt (.inl k)).map p)) = h k p.2) : W'.AreJumps W'' h := by
  have hr := X.pos
  obtain ⟨g, hg, v, hv, hgv, hvp⟩ := exists_gauge_half hX.isEndTime_left hr
    hX.isIdentification_left X.isNeckHalf_left.source_eq (p := p) (O := {z | 3 < W.time z})
    (fun x hx h3 => by
      have h1 := X.left.map_source hx
      rw [X.isNeckHalf_left.target_eq] at h1
      rcases X.exists_outer_eq hX hW (three_pos.trans h3.out) with
        ⟨k, q, hq, hqs, hqx, -⟩ | ⟨-, -, -, -, -, h2⟩
      · exact ⟨k, q, hq ▸ h3, X.left.injOn hqs hx hqx⟩
      · linarith [show X.time (X.left x) < r from h1]) fun x hx h3 => hp _ (by
        rw [X.isNeckHalf_left.apply_eq x (by linarith)]
        linarith) (not_lt.1 h3)
  obtain ⟨g', hg', v', hv', hgv', hvp'⟩ := exists_gauge_half hX.isEndTime_right hr
    hX.isIdentification_right X.isNeckHalf_right.source_eq (p := p') (O := {z | 3 < W.time z})
    (fun x hx h3 => by
      have h1 := X.right.map_source hx
      rw [X.isNeckHalf_right.target_eq] at h1
      rcases X.exists_outer_eq hX hW (three_pos.trans h3.out) with
        ⟨-, -, -, -, -, h2⟩ | ⟨k, q, hq, hqs, hqx, -⟩
      · linarith [show -X.time (X.right x) < r from h1]
      · exact ⟨k, q, hq ▸ h3, X.right.injOn hqs hx hqx⟩) fun x hx h3 => hp' _ (by
        have h1 := X.isNeckHalf_right.apply_eq x (by linarith)
        linarith) (not_lt.1 h3)
  refine ⟨g, hg, g', hg', v, v', 2, hv, hv', hgv, hgv', fun k y => ?_⟩
  have hq : (r + 3, y) ∈ (W'.endAt (.inl k)).map.source :=
    ((W'.endAt (.inl k)).mem_source_map _).2 (show 0 < 1 * (r + 3) by linarith)
  have hs : s ((W'.endAt (.inl k)).map (r + 3, y)) = r := by
    refine (hX.isEndTime_left.apply_map k _ hq).trans ?_
    show lateTime (1 * (r + 3) - 1) = r
    rw [PropertyP.lateTime_of_ge (by linarith)]
    ring
  have h1 := hf k _ hq (by
    rw [X.isNeckHalf_left.source_eq]
    exact hs.trans_lt (by linarith))
  have h2 := hpp (X.left ((W'.endAt (.inl k)).map (r + 3, y))) (by
    rw [X.isNeckHalf_left.apply_eq _ (by linarith), hs, sub_self])
  have h3 := hX.apply_neck k (r + 3) y ⟨by linarith, by linarith⟩
  refine (hvp k y).trans (Eq.trans ?_ (congrArg (h k y * ·) (hvp' k y).symm))
  rw [one_mul, h2, h1, h3, show r + 3 - (2 * r + 6) = -1 * (r + 3) by ring]

/-- Gauge transformations of the slices on the neck, as sections over the joined manifold. -/
theorem exists_neckSection (hX : X.JoinsEnds F W' W'') {h : ∀ k, (K k).Slice → ℍ[ℝ]}
    (hh : ∀ k, h k ∈ (K k).bundle.gaugeGroup) : ∃ f : M → ℍ[ℝ],
      (∀ x ∈ X.left.target ∩ X.right.target, F.IsSmoothAt f x ∧ ‖f x‖ = 1) ∧
      ∀ k, ∀ p ∈ (W'.endAt (.inl k)).map.source, (W'.endAt (.inl k)).map p ∈ X.left.source →
        f (X.left ((W'.endAt (.inl k)).map p)) = h k p.2 := by
  obtain ⟨f, hf⟩ := W'.isEndSystem.exists_map_eq_apply (V := ℍ[ℝ]) fun k p => match k, p with
    | .inl k, p => h k p.2
    | .inr _, _ => 1
  refine ⟨f ∘ X.left.symm, fun x hx => ?_, fun k p hp hpX =>
    (congrArg f (X.left.left_inv hpX)).trans (hf (.inl k) p hp)⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ X.left.source, X.left w = x :=
    ⟨_, X.left.map_target hx.1, X.left.right_inv hx.1⟩
  have hsw : s w < 2 * r := by rwa [X.isNeckHalf_left.source_eq] at hw
  have h1 := hx.2
  rw [X.isNeckHalf_right.target_eq] at h1
  replace h1 : -X.time (X.left w) < r := h1
  rw [X.isNeckHalf_left.apply_eq w hsw] at h1
  have h2 : w ∈ ⋃ k, (W'.toEnd (.inl k)).toEnd.map.target := by
    by_contra h2
    rw [hX.isEndTime_left.eq_neg_one w h2] at h1
    linarith [X.pos]
  obtain ⟨k, hk⟩ := mem_iUnion.1 h2
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (W'.endAt (.inl k)).map.source, (W'.endAt (.inl k)).map q = w :=
    ⟨_, (W'.endAt (.inl k)).map.map_target hk, (W'.endAt (.inl k)).map.right_inv hk⟩
  have h3 : F'.IsSmoothAt f ((W'.endAt (.inl k)).map q) :=
    (W'.toEnd (.inl k)).isSmoothAt_of_eventuallyEq hq (hh k).1 <| by
      filter_upwards [(W'.endAt (.inl k)).map.open_source.mem_nhds hq] with p hp
      exact hf (.inl k) p hp
  refine ⟨(hX.isIdentification_left.isSmoothAt_comp_iff hw).1 (h3.congr_of_eventuallyEq ?_), ?_⟩
  · filter_upwards [X.left.open_source.mem_nhds hw] with y hy
    exact congrArg f (X.left.left_inv hy)
  · rw [Function.comp_apply, X.left.left_inv hw]
    exact (congrArg _ (hf (.inl k) q hq)).trans ((hh k).2 q.2)

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **All gauge transformations of the slices of the necks are jumps** if the joined manifold has an
end on each component. -/
theorem areJumps (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, ∃ k, y ∈ (W.endAt k).map.target)
    {h : ∀ k, (K k).Slice → ℍ[ℝ]} (hh : ∀ k, h k ∈ (K k).bundle.gaugeGroup) :
    W'.AreJumps W'' h := by
  have hr := X.pos
  have hl {z : M} : z ∈ X.left.target ↔ X.time z < r := by rw [X.isNeckHalf_left.target_eq]; rfl
  have hl' {z : M} : z ∈ X.right.target ↔ -X.time z < r := by
    rw [X.isNeckHalf_right.target_eq]
    rfl
  obtain ⟨f, hf, hfh⟩ := X.exists_neckSection hX hh
  obtain ⟨p, hp, hpp⟩ := exists_sectionPair (F := F) W.isEndSystem.contMDiff
    (W.isEndSystem.isCompact_le 1) (A := fun b => cond b X.left.target X.right.target)
    (Bool.forall_bool.2 ⟨X.right.open_target, X.left.open_target⟩)
    (fun x => by
      rcases lt_or_ge (X.time x) r with h1 | h1
      exacts [⟨true, hl.2 h1⟩, ⟨false, hl'.2 (by linarith)⟩])
    (fun x hx => not_lt.1 fun h0 => by
      have h1 := hl.1 hx.1
      have h2 := hl'.1 hx.2
      rcases X.exists_outer_eq hX hW h0 with ⟨-, -, -, -, -, h3⟩ | ⟨-, -, -, -, -, h3⟩ <;> linarith)
    hf (isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous)
    (exists_mem_connectedComponent hM)
  have hp' (b : Bool) (z : M) (hz : z ∈ cond b X.left.target X.right.target) (h3 : W.time z ≤ 3) :
      F.IsSmoothAt (fun y => ‖p b y‖⁻¹ • p b y) z ∧ ‖‖p b z‖⁻¹ • p b z‖ = 1 :=
    have h0 : p b z ≠ 0 := (hp b z hz).2 h3.not_gt
    ⟨QuaternionBundle.isSmoothAt_normalize (hp b z hz).1 h0, norm_smul_inv_norm h0⟩
  refine X.areJumps_of_gaugePair hX hW (fun z hz => hp' true z (hl.2 (by linarith)))
    (fun z hz => hp' false z (hl'.2 (by linarith))) (fun z hz => ?_) hfh
  have h1 : z ∈ X.left.target ∩ X.right.target := ⟨hl.2 (by linarith), hl'.2 (by linarith)⟩
  rw [hpp z h1, norm_mul, (hf z h1).2, one_mul, mul_smul_comm]

/-- **Connections on the halves can be joined** if the joined manifold has an end on each
component. -/
theorem canBeJoined [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [MeasurableSpace R] [BorelSpace R] (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, ∃ k, y ∈ (W.endAt k).map.target) (a : L → FormSpace)
    (b : R → FormSpace) : W'.CanBeJoined W'' a b := fun _ _ _ _ _ _ _ _ _ hh _ =>
  X.areJumps hX hW hM hh

end LongNeck

end FurtherProofs.InstantonKnot

/-
Gauge equivalent pairs of monopoles on the halves of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedGauge

/-!
# Matched pairs of gauge classes

Gauge transformations between fields with limits do not depend on the time far out.  As no gauge
transformation fixes a monopole, transformations of the halves which carry matched solutions to
matched solutions agree on the neck.  So they carry the glued pairs to each other: matched pairs in
the same classes are glued to pairs in the same class.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.exists_gauge_map_eq`: gauge transformations between
  fields with limits.
* `FurtherProofs.MonopoleKnot.IsNeckOf.exists_map_eq`: the points of a neck on both halves.
* `FurtherProofs.MonopoleKnot.IsMatched.eventually_exists_gauge`: glued pairs.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Gauge transformations which carry a pair with a spinor to the same pair are equal. -/
theorem eq_of_gaugeField_eq {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : ∀ x, u x ≠ 0) {x : MonopoleFloer.Field Y}
    {g h : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hh : h ∈ gaugeGroup Y) (hx : x.2 ≠ 0)
    (hgh : gaugeField he u g x = gaugeField he u h x) : g = h := by
  have h1 := inv_mem_gaugeGroup hh
  have h0 (y : Y) : h y ≠ 0 := norm_ne_zero_iff.1 ((hh.2 y).trans_ne one_ne_zero)
  have h2 := congrArg (gaugeField he u fun y => (h y)⁻¹) hgh
  rw [gaugeField_gaugeField hu h1 hg, gaugeField_gaugeField hu h1 hh] at h2
  simp only [mul_inv_cancel₀ (h0 _), gaugeField_one] at h2
  funext y
  have h3 := congrFun (eq_one_of_gaugeField_eq (mul_mem_gaugeGroup hg h1) hx h2) y
  rwa [mul_inv_eq_one₀ (h0 y)] at h3

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u : M → PairSpace}

/-- **Gauge transformations between fields with limits** do not depend on the time far out, and
carry one limit to the other. -/
theorem SpincBundle.End.exists_gauge_map_eq (e : S.End) (hu : S.pairs.IsSmooth u) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    {x x' : MonopoleFloer.Field e.datum.Slice} (hx : IsSmoothField x) (hx' : IsSmoothField x')
    {r r' δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (h : e.IsAsymptotic u x r δ)
    (h' : e.IsAsymptotic (gauge T g u) x' r' δ') : ∃ k ∈ gaugeGroup e.datum.Slice,
      gaugeField e.datum.isLocalFrameOn e.datum.field k x = x' ∧
        ∃ t₀, ∀ t y, t₀ ≤ e.sign * t → g (e.map (t, y)) = k y := by
  set R := max (max r r') 0
  have hR {t : ℝ} (ht : R < e.sign * t) : r < e.sign * t ∧ r' < e.sign * t ∧ t ∈ e.times :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht,
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht,
      (e.mem_times t).2 ((le_max_right _ _).trans_lt ht)⟩
  have hs (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h0 : R < e.sign * (e.sign * (R + 1)) := (lt_add_one R).trans_eq (hs _).symm
  set k : e.datum.Slice → ℂ := fun y => g (e.map (e.sign * (R + 1), y))
  have hk : k ∈ gaugeGroup e.datum.Slice := e.mem_gaugeGroup hg hg1 (hR h0).2.2
  have hgk (t : ℝ) (ht : R < e.sign * t) (y : e.datum.Slice) : g (e.map (t, y)) = k y := by
    refine eq_of_im_inv_mul_deriv_eq_zero (f := fun t => g (e.map (t, y)))
      (s := {t | R < e.sign * t}) (fun t ht => ?_) (fun t => hg1 _)
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))
      (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul e.sign) R).isPreconnected
      (fun t ht => ?_) ht h0
    · have h1 := ((hg _).comp t ((e.isIdentification_plus.toIsIdentification.contMDiffAt
        (e.source_map ▸ ⟨(hR ht).2.2, trivial⟩ : (t, y) ∈ e.map.source)).comp t
          (contMDiffAt_id.prodMk contMDiffAt_const)))
      exact (h1.contDiffAt.differentiableAt (by simp)).differentiableWithinAt
    · have h1 := e.time_gauge hg (v := u) (hR ht).2.2 y
      rw [h'.time_eq_zero t (hR ht).2.1, h.time_eq_zero t (hR ht).1, Pi.zero_apply, zero_sub] at h1
      exact neg_eq_zero.1 h1.symm
  refine ⟨k, hk, ?_, R + 1, fun t y ht => hgk t ((lt_add_one R).trans_le ht) y⟩
  have he := e.datum.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction he e.datum.field e.datum.contMDiff_field
    e.datum.field_ne_zero
  refine eq_of_fieldNorm_sub_le_zero he (isSmoothField_gaugeField hn hk hx) hx' (k := 0)
    (le_of_forall_pos_le_add fun η hη => ?_)
  obtain ⟨c, -, hc⟩ := h.exists_fieldNorm_slice_sub_le_of_pos hδ hu hx 0 (half_pos hη)
  obtain ⟨c', -, hc'⟩ := h'.exists_fieldNorm_slice_sub_le_of_pos hδ'
    (isSmooth_gauge hu hg hg1) hx' 0 (half_pos hη)
  set t := e.sign * (max (max c c') R + 1)
  obtain ⟨⟨h1, h2⟩, h3⟩ : (c < e.sign * t ∧ c' < e.sign * t) ∧ R < e.sign * t := by
    rw [hs, ← max_lt_iff, ← max_lt_iff]
    exact lt_add_one _
  have h4 := (hR h3).2.2
  have hus := e.isSmoothField_slice hu h4
  have h5 : e.slice (gauge T g u) t = gaugeField he e.datum.field k (e.slice u t) :=
    (e.slice_gauge hg h4).trans
      (congrArg (gaugeField he e.datum.field · _) (funext fun y => hgk t h3 y))
  have h6 : gaugeField he e.datum.field k x - gaugeField he e.datum.field k (e.slice u t) =
      turnField he e.datum.field k (x - e.slice u t) := by
    have h7 := gaugeField_add_smul (he := he) (u := e.datum.field) (g := k) (e.slice u t)
      (x - e.slice u t) 1
    rw [one_smul, one_smul, add_sub_cancel] at h7
    rw [h7, add_sub_cancel_left]
  refine (fieldNorm_sub_le he (isSmoothField_gaugeField hn hk hx)
    (isSmoothField_gaugeField hn hk hus) hx' 0).trans ?_
  rw [h6, fieldNorm_zero_turnField e.datum.field_ne_zero hk, fieldNorm_sub_comm he hx hus, ← h5]
  linarith [hc t h1, hc' t h2]

end End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- **The points of a neck** on both halves. -/
theorem IsNeckOf.exists_map_eq {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {r : ℝ}
    {X : LongNeck T' s T'' s' T r} (hX : IsNeckOf X S W' W'') {x : L} (hx : 0 < s x)
    (hx' : s x < 2 * r) : ∃ (k : K) (t : ℝ) (y : (N k).Slice), W'.map (.inl k) (ε k * t, y) = x ∧
      s x = t - 3 ∧ X.right.symm (X.left x) = W''.map (.inl k) (ε' k * (2 * r + 6 - t), y) := by
  obtain ⟨k, t, y, h1, rfl, h2, -⟩ := hX.isEndTime_left.exists_map_eq
    (Φ := fun k => (W'.toEnd k).toMetricEnd) W'.isEndSystem hx
  have h3 : ε k * (ε k * t) = t := by
    rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
  change 3 < ε k * t at h1
  change s (W'.map (.inl k) (t, y)) = ε k * t - 3 at h2
  change s (W'.map (.inl k) (t, y)) < 2 * r at hx'
  refine ⟨k, ε k * t, y, congrArg (fun t => W'.map (.inl k) (t, y)) h3, h2, ?_⟩
  have h4 := hX.apply_neck k (ε k * t) y ⟨h1, by linarith⟩
  rw [h3] at h4
  have h5 : ε k * (ε k * t - (2 * r + 6)) = ε' k * (2 * r + 6 - ε k * t) := by
    rw [hX.sign_eq k]
    ring
  have h6 : 0 < 2 * r + 6 - ε k * t := by linarith
  have h7 : ε' k * (ε' k * (2 * r + 6 - ε k * t)) = 2 * r + 6 - ε k * t := by
    rw [← mul_assoc, show ε' k * ε' k = 1 from W''.sign_mul_self (.inl k), one_mul]
  change X.right.symm (X.left (W'.map (.inl k) (t, y))) = _
  rw [h4, h5]
  refine X.swap.left_symm_left ?_
  have h8 := hX.isEndTime_right.apply_map k (ε' k * (2 * r + 6 - ε k * t), y)
    (((W''.toEnd (.inl k)).toMetricEnd.mem_source_map _).2 (h6.trans_eq h7.symm))
  change s' (W''.map (.inl k) (ε' k * (2 * r + 6 - ε k * t), y)) =
    PropertyP.lateTime (ε' k * (ε' k * (2 * r + 6 - ε k * t)) - 1) at h8
  rw [h7, PropertyP.lateTime_of_ge (by linarith)] at h8
  exact h8.trans_lt (by linarith)

variable {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Φ] [NormedAddCommGroup Φ']
  {P' : Problem S'.theory Λ Φ} {P'' : Problem S''.theory Λ' Φ'}
  {c d : ∀ k, (N₁ k).CriticalClass} {c' d' : ∀ k, (N₂ k).CriticalClass}
  {z w : Λ × (L → PairSpace)} {z' w' : Λ' × (R → PairSpace)}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- **Matched pairs in the same classes** are glued to gauge equivalent pairs, by the gauge
transformation which consists of those on the halves. -/
theorem IsMatched.eventually_exists_gauge [Finite K]
    (h : IsMatched W' W'' P' P'' c c' z z') (h' : IsMatched W' W'' P' P'' d d' w w')
    (hX : ∀ i, IsNeckOf (X i) (S i) W' W'') (hr : Tendsto r l atTop) {g : L → ℂ} {g' : R → ℂ}
    (hg : ContMDiff I' 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1)
    (hg' : ContMDiff I'' 𝓘(ℝ, ℂ) ∞ g' ∧ ∀ x, ‖g' x‖ = 1) (hgz : gauge T' g z.2 = w.2)
    (hgz' : gauge T'' g' z'.2 = w'.2) :
    ∀ᶠ i in l, ∃ G : M i → ℂ, (ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧ ∀ y, ‖G y‖ = 1) ∧
      (∀ x, s x ≤ 3 / 2 * r i → G ((X i).left x) = g x) ∧
      (∀ x, s' x ≤ 3 / 2 * r i → G ((X i).right x) = g' x) ∧
      gauge (T i) G ((X i).glue z.2 z'.2) = (X i).glue w.2 w'.2 := by
  obtain ⟨x, y, y', hx, -, -, ha, hb⟩ := h.exists_limits
  obtain ⟨x₁, y₁, y₁', hx₁, -, -, ha₁, hb₁⟩ := h'.exists_limits
  -- the limits of the gauge transformations on the neck
  have h1 (k : K) : ∃ q ∈ gaugeGroup (N k).Slice,
      gaugeField (N k).isLocalFrameOn (N k).field q (x k) = x₁ k ∧
        ∃ t₀, ∀ t y, t₀ ≤ ε k * t → g (W'.map (.inl k) (t, y)) = q y := by
    obtain ⟨r, δ, hδ, h2⟩ := ha.2 (.inl k)
    obtain ⟨r₁, δ₁, hδ₁, h3⟩ := ha₁.2 (.inl k)
    exact (W'.toEnd (.inl k)).exists_gauge_map_eq ha.1 hg.1 hg.2 (hx k).1.smooth (hx₁ k).1.smooth
      hδ hδ₁ h2 (hgz ▸ h3)
  have h2 (k : K) : ∃ q ∈ gaugeGroup (N k).Slice,
      gaugeField (N k).isLocalFrameOn (N k).field q (x k) = x₁ k ∧
        ∃ t₀, ∀ t y, t₀ ≤ ε' k * t → g' (W''.map (.inl k) (t, y)) = q y := by
    obtain ⟨r, δ, hδ, h2⟩ := hb.2 (.inl k)
    obtain ⟨r₁, δ₁, hδ₁, h3⟩ := hb₁.2 (.inl k)
    exact (W''.toEnd (.inl k)).exists_gauge_map_eq hb.1 hg'.1 hg'.2 (hx k).1.smooth
      (hx₁ k).1.smooth hδ hδ₁ h2 (hgz' ▸ h3)
  choose q hq hqx t₀ ht₀ using h1
  choose q' hq' hqx' t₀' ht₀' using h2
  -- they agree
  have h3 (k : K) : q k = q' k := eq_of_gaugeField_eq (N k).field_ne_zero (hq k) (hq' k)
    (hx k).1.spinor_ne_zero ((hqx k).trans (hqx' k).symm)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range t₀
  obtain ⟨B', hB'⟩ := Finite.bddAbove_range t₀'
  filter_upwards [hr.eventually_ge_atTop (2 * max B B')] with i hi
  have hri := (X i).pos
  obtain ⟨G, hG, hl, hr, h4⟩ := exists_gauge_glue (X i) hg hg' fun p hp hp' => by
    obtain ⟨k, t, y, rfl, h4, h5⟩ := (hX i).exists_map_eq (x := p) (by linarith) (by linarith)
    rw [h5]
    refine (ht₀ k _ y ?_).trans ((congrFun (h3 k) y).trans (ht₀' k _ y ?_).symm)
    · rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
      linarith [hB ⟨k, rfl⟩, le_max_left B B']
    · rw [← mul_assoc, show ε' k * ε' k = 1 from W''.sign_mul_self (.inl k), one_mul]
      linarith [hB' ⟨k, rfl⟩, le_max_right B B']
  exact ⟨G, hG, hl, hr, by rw [h4, hgz, hgz']⟩

end FurtherProofs.MonopoleKnot

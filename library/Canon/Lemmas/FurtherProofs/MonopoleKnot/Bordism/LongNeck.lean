/-
Longer necks between the parts of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Later
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretched
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Union
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.OuterEnds

/-!
# Longer necks

Let a four-manifold be the union of two parts along necks.  The necks are made longer: there is a
metric with necks of any given length.  For each spin-c structure which is a union of structures on
the parts there is one for this metric which is the union of the same structures.  Both structures
agree.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsOverlap.exists_isNeckOf`: longer necks.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot Bordism
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_nonpos lateTime_of_ge)

variable {L R M : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

/-- If ends start one unit later, so does the time, and off the ends it is as before. -/
private theorem isLaterTime {K : Type*} {Z : K → FramedSlice} {ε : K → ℝ}
    {e f : ∀ k, (Z k).EndOf T₁ (ε k)} (hε : ∀ k, ε k * ε k = 1)
    (hf : ∀ k p, 0 < ε k * p.1 → (f k).map p = (e k).map (p.1 + ε k, p.2)) {s₀ s : L → ℝ}
    (hs₀ : IsEndTime (fun k => (e k).toEnd (hε k)) s₀)
    (hs : IsEndTime (fun k => (f k).toEnd (hε k)) s) :
    IsLaterTime 1 s₀ s ∧ ∀ x ∉ ⋃ k, (e k).map.target, s x = -1 := by
  have hf (k : K) {t : ℝ} (ht : 0 < t) (y : (Z k).Slice) :
      (f k).map (ε k * t, y) = (e k).map (ε k * (t + 1), y) := by
    rw [hf k _ (by rwa [← mul_assoc, hε, one_mul]), mul_add, mul_one]
  have h1 (k : K) {t : ℝ} (ht : 0 < t) (y : (Z k).Slice) :
      s₀ ((e k).map (ε k * t, y)) = lateTime (t - 1) := hs₀.apply_map_sign_mul k ht y
  have h2 (k : K) {t : ℝ} (ht : 0 < t) (y : (Z k).Slice) :
      s ((e k).map (ε k * (t + 1), y)) = lateTime (t - 1) :=
    hf k ht y ▸ hs.apply_map_sign_mul k ht y
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => hs.eq_neg_one x fun h => hx ?_⟩
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (Φ := fun k => (e k).toEnd (hε k)) (x := x)
      (by_contra fun h => by linarith [hs₀.eq_neg_one x h])
    have h3 : 3 ≤ t - 1 := not_lt.1 fun h => (hx.trans_eq (h1 k ht y)).not_gt
      ((lateTime_lt_iff one_pos).2 (by linarith))
    have h4 := h2 k (t := t - 1) (by linarith) y
    rw [sub_add_cancel, lateTime_of_ge (by linarith)] at h4
    refine h4.trans (Eq.trans ?_ (congrArg (· - 1) (h1 k ht y)).symm)
    rw [lateTime_of_ge (by linarith)]
    ring
  · by_cases h : x ∈ ⋃ k, (f k).map.target
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (Φ := fun k => (f k).toEnd (hε k)) h
      have h3 : s₀ ((f k).map (ε k * t, y)) = lateTime (t + 1 - 1) :=
        (congrArg s₀ (hf k ht y)).trans (h1 k (by linarith) y)
      rw [add_sub_cancel_right] at h3
      refine (hs.apply_map_sign_mul k ht y).trans_le (lateTime_nonpos (not_lt.1 fun h => ?_))
      have h4 := h3.symm.trans_le hx
      rw [lateTime_of_ge (by linarith)] at h4
      linarith
    · exact (hs.eq_neg_one x h).trans_le (by norm_num)
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (Φ := fun k => (f k).toEnd (hε k)) h
    exact mem_iUnion.2 ⟨k, (hf k ht y).symm ▸ (e k).map.map_source
      ((map_mem_source_iff hε).2 (ht.trans (lt_add_one t)))⟩

/-- A structure which is that of a cylinder at the times of a neck is so at its places. -/
private theorem isScaledAt_aux {N : SliceDatum} {S : SpincBundle T} {c : ℝ × N.Slice → M}
    {γ : M → ℂ} {ε ℓ : ℝ} (hε : ε * ε = 1) {b : ℝ → ℝ} (hb : IsNeckPlace ℓ b) {t : ℝ}
    (ht : t ∈ Ioo 0 ℓ) {A : Set ℝ} (hA : IsOpen A) (htA : t ∈ A)
    {i : OpenPartialHomeomorph (ℝ × N.Slice) M} {f : ℝ × N.Slice → ℂ} (h : N.spinc.IsIso S i f)
    (hf : ∀ p, f p = γ (i p))
    (hi : ∀ t ∈ A, ∀ y, (ε * t, y) ∈ i.source ∧ i (ε * t, y) = c (ε * b t, y)) (y : N.Slice) :
    N.spinc.IsScaledAt S c (fun p => γ (c p)) (ε * b t, y) := by
  have hε' (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  have h1 : ContDiffOn ℝ ∞ (fun t => ε * b (ε * t)) {t | ε * t ∈ Ioo 0 ℓ} := fun t ht =>
    (contDiffAt_const.mul ((hb.contDiffAt _ ht).comp t
      (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt
  have h2 (t : ℝ) (ht : ε * t ∈ Ioo 0 ℓ) : HasDerivAt (fun t => ε * b (ε * t))
      (deriv b (ε * t)) t := by
    have h3 := ((hb.contDiffAt _ ht).differentiableAt (by simp)).hasDerivAt
    have h4 := (h3.comp t ((hasDerivAt_id t).const_mul ε)).const_mul ε
    have h5 : ε * (deriv b (ε * t) * (ε * 1)) = deriv b (ε * t) := by
      linear_combination deriv b (ε * t) * hε
    rwa [h5] at h4
  obtain ⟨φ, hφ, -, hφb, hφs⟩ := PropertyP.exists_smooth_inverse
    (isOpen_Ioo.preimage (continuous_const_mul ε))
    ((convex_Ioo 0 ℓ).linear_preimage (LinearMap.mulLeft ℝ ε)) h1 fun t ht =>
      (h2 t ht).deriv.symm ▸ hb.deriv_pos _ ht
  have ht' : ε * t ∈ φ.source := by rwa [hφ, mem_preimage, hε']
  have h3 : φ (ε * t) = ε * b t := (congrFun hφb _).trans (by rw [hε'])
  have h4 := φ.map_source ht'
  rw [h3] at h4
  have h5 : φ.symm (ε * b t) = ε * t := by rw [← h3, φ.left_inv ht']
  have h6 := SpincBundle.IsScaledAt.comp_time (θ := φ.symm) (p := (ε * b t, y)) hφs
    (by rwa [φ.symm_symm, φ.symm_target, hφb, hφ]) h4 (by
      have h7 := φ.hasDerivAt_symm h4 (hb.deriv_pos t ht).ne' (by
        rw [h5, hφb]
        simpa only [hε'] using h2 (ε * t) ((hε' t).symm ▸ ht))
      exact h7.deriv.symm ▸ inv_pos.2 (hb.deriv_pos t ht)) (h5.symm ▸ h.isScaledAt (hi t htA y).1)
  have h7 : ∀ᶠ p : ℝ × N.Slice in 𝓝 (ε * b t, y), c p = i (φ.symm p.1, p.2) := by
    have h8 : Filter.Tendsto (fun p : ℝ × N.Slice => ε * φ.symm p.1) (𝓝 (ε * b t, y)) (𝓝 t) := by
      have h8 := ((φ.continuousAt_symm h4).const_mul ε).tendsto.comp
        (continuous_fst.tendsto (ε * b t, y))
      rwa [h5, hε'] at h8
    filter_upwards [(φ.open_target.preimage continuous_fst).mem_nhds h4,
      h8.eventually (hA.mem_nhds htA)] with p hp hp'
    have h9 := (hi _ hp' p.2).2
    have h10 : ε * b (ε * φ.symm p.1) = p.1 := (congrFun hφb _).symm.trans (φ.right_inv hp)
    rw [hε', h10] at h9
    exact h9.symm
  exact h6.congr h7 (h7.mono fun p hp => (congrArg γ hp).trans (hf _).symm)

/-- Structures which come from the same part have the same spinors there. -/
private theorem isScaledAt_of_part {S₁ : SpincBundle T₁} {S : SpincBundle T}
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {S' : SpincBundle T'} {γ : M → ℂ}
    {i j : OpenPartialHomeomorph L M} {a : L → M} {A : Set L} (hA : IsClosed A)
    (hj : ∀ x ∉ A, x ∈ j.source ∧ j x = a x) (hi : ∀ x ∉ A, x ∈ i.source ∧ i x = a x)
    (h : S₁.IsIso S j fun x => γ (j x)) (h' : S₁.IsIso S' i 1) {x : L} (hx : x ∉ A) :
    S'.IsScaledAt S id γ (a x) := by
  have h1 := hA.isOpen_compl.mem_nhds hx
  refine ((h'.isScaledAt (hi x hx).1).congr (f := 1) ?_ .rfl).id_of_common
    ((h.isScaledAt (hj x hx).1).congr (f := fun y => γ (a y)) ?_ ?_) (.of_forall fun y => one_mul _)
  · filter_upwards [h1] with y hy using (hi y hy).2.symm
  · filter_upwards [h1] with y hy using (hj y hy).2.symm
  · filter_upwards [h1] with y hy using congrArg γ (hj y hy).2.symm

variable {S₁ : SpincBundle T₁} {S₂ : SpincBundle T₂} {S : SpincBundle T} {γ : M → ℂ} {K : Type*}
  {Z : K → FramedSlice} {N : ∀ k, (Z k).Datum} {ε ε' : K → ℝ} {e : ∀ k, (Z k).EndOf T₁ (ε k)}
  {e' : ∀ k, (Z k).EndOf T₂ (ε' k)} {hε : ∀ k, ε k * ε k = 1} {hε' : ∀ k, ε' k * ε' k = 1}
  {a : L → M} {a' : R → M} {c : ∀ k, ℝ × (Z k).Slice → M} {r : ℝ} {b : ℝ → ℝ}
  {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}
  (hJ : IsJoined (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun k => (e k).toEnd (hε k))
    (fun k => (e' k).toEnd (hε' k)) (fun k => .refl (Z k).Slice) a a' c)
  (hst : IsStretched (fun k => (e k).toEnd (hε k)) (fun k => (e' k).toEnd (hε' k))
    (fun k => .refl (Z k).Slice) a a' c r j j' b) (hb : IsNeckPlace (2 * r + 6) b)
  (hr : 0 < r)
include hJ hst hb hr

/-- On the necks the structure is that of the data. -/
private theorem isScaledAt_neck (h₁ : S₁.IsIso S j fun x => γ (j x))
    (h₂ : S₂.IsIso S j' fun x => γ (j' x)) {k : K} (he : S₁.IsExactAt (N k) (e k))
    (he' : S₂.IsExactAt (N k) (e' k)) {u : ℝ} (hu : u ∈ Ioo (-(1 / 2)) (1 / 2)) (y : (Z k).Slice) :
    (N k).toSliceDatum.spinc.IsScaledAt S (c k) (fun p => γ (c k p)) (ε k * u, y) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo 1 (2 * r + 5), b t = u := by
    refine intermediate_value_Ioo (by linarith) (fun t ht => (hb.contDiffAt t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt) ?_
    have h1 := hb.eq_left 1 ⟨by norm_num, by norm_num⟩
    have h2 := hb.eq_right 1 ⟨by norm_num, by norm_num⟩
    rw [show 2 * r + 6 - 1 = 2 * r + 5 by ring] at h2
    rw [h1, h2]
    norm_num at hu ⊢
    exact hu
  have ht0 : t ∈ Ioo 0 (2 * r + 6) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases lt_or_ge t (2 * r + 3) with h | h
  · refine isScaledAt_aux (hε k) hb ht0 isOpen_Ioo ⟨ht.1, h⟩
      ((SpincBundle.IsIso.of_isIdentification he.plus).trans h₁) (fun p => one_mul _)
        (fun t ht y => ?_) y
    obtain ⟨h1, h2⟩ := hst.apply_map_left k t y ⟨by linarith [ht.1], ht.2⟩
    exact ⟨⟨⟨(map_mem_source_iff hε).2 (by linarith [ht.1]), by
      show 1 < ε k * (ε k * t)
      rw [← mul_assoc, hε, one_mul]
      exact ht.1⟩, h1⟩, h2⟩
  · have htr : (N k).toSliceDatum.spinc.plus.IsIdentification (N k).toSliceDatum.spinc.plus
        (translate (Z k).Slice (-(ε k * (2 * r + 6)))) := (sliceSpinors (Z k).isLocalFrameOn
      (N k).contMDiff_field (N k).field_ne_zero).toMetricBundle.isIdentification_translate _
    refine isScaledAt_aux (hε k) hb ht0 isOpen_Ioo ⟨(by linarith : 3 < t), ht.2⟩
      ((SpincBundle.IsIso.of_isIdentification (htr.trans he'.plus)).trans h₂) (fun p => one_mul _)
        (fun t ht y => ?_) y
    obtain ⟨h1, h2⟩ := hst.apply_map_right k t y ⟨ht.1, by linarith [ht.2]⟩
    have hs : ε' k = -ε k := hJ.sign_eq k
    have h3 : translate (Z k).Slice (-(ε k * (2 * r + 6))) (ε k * t, y) =
        (ε k * (t - (2 * r + 6)), y) := Prod.ext (by
      show ε k * t + -(ε k * (2 * r + 6)) = ε k * (t - (2 * r + 6))
      ring) rfl
    have h4 : 1 < ε' k * (ε k * (t - (2 * r + 6))) := by
      rw [hs]
      linarith [show -ε k * (ε k * (t - (2 * r + 6))) = 2 * r + 6 - t by
        linear_combination (2 * r + 6 - t) * hε k, ht.2]
    exact ⟨⟨⟨trivial, (congrArg (· ∈ (e' k).late.source) h3).mpr
      ⟨((e' k).mem_source_map _).2 (one_pos.trans h4), h4⟩⟩,
        (congrArg (fun p => (e' k).late p ∈ j'.source) h3).mpr h1⟩,
          (congrArg (fun p => j' ((e' k).late p)) h3).trans h2⟩

omit [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] in
/-- Before the time two the first half is as it was. -/
private theorem apply_left_eq {x : L} (hx : x ∉ latePart e 2) : x ∈ j.source ∧ j x = a x := by
  by_cases hx' : x ∈ ⋃ k, (e k).map.target
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (Φ := fun k => (e k).toEnd (hε k)) hx'
    have h1 : t < 2 := not_le.1 fun h => hx ⟨k, t, y, h, rfl⟩
    obtain ⟨h2, h3⟩ := hst.apply_map_left k t y ⟨ht, by linarith⟩
    rw [hb.eq_left t ⟨ht, h1.le⟩, ← (hJ.left_map k ht y).2] at h3
    exact ⟨h2, h3⟩
  · exact hst.apply_left x hx'

omit [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] in
/-- Before the time two the second half is as it was. -/
private theorem apply_right_eq {x : R} (hx : x ∉ latePart e' 2) : x ∈ j'.source ∧ j' x = a' x := by
  by_cases hx' : x ∈ ⋃ k, (e' k).map.target
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (Φ := fun k => (e' k).toEnd (hε' k)) hx'
    have h1 : t < 2 := not_le.1 fun h => hx ⟨k, t, y, h, rfl⟩
    have hs : ε' k = -ε k := hJ.sign_eq k
    have h2 : (e' k).map (ε k * (2 * r + 6 - t - (2 * r + 6)), y) ∈ j'.source ∧
        j' ((e' k).map (ε k * (2 * r + 6 - t - (2 * r + 6)), y)) =
          c k (ε k * b (2 * r + 6 - t), y) :=
      hst.apply_map_right k (2 * r + 6 - t) y ⟨by linarith, by linarith⟩
    have h3 : a' ((e' k).map (ε' k * t, y)) = c k (ε' k * -(1 / (1 + t)), y) :=
      (hJ.symm.left_map k ht y).2
    have h4 : ε k * (2 * r + 6 - t - (2 * r + 6)) = ε' k * t := by
      rw [hs]
      ring
    have h5 : ε' k * -(1 / (1 + t)) = ε k * (1 / (1 + t)) := by
      rw [hs]
      ring
    rw [h4, hb.eq_right t ⟨ht, h1.le⟩] at h2
    rw [h5] at h3
    exact ⟨h2.1, h2.2.trans h3.symm⟩
  · exact hst.apply_right x hx'

/-- Structures with necks of two lengths which come from the same parts have the same spinors. -/
private theorem isScaledAt_id {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {S' : SpincBundle T'}
    {r' : ℝ} {b' : ℝ → ℝ} {i : OpenPartialHomeomorph L M} {i' : OpenPartialHomeomorph R M}
    (hst' : IsStretched (fun k => (e k).toEnd (hε k)) (fun k => (e' k).toEnd (hε' k))
      (fun k => .refl (Z k).Slice) a a' c r' i i' b') (hb' : IsNeckPlace (2 * r' + 6) b')
    (hr' : 0 < r') (hc : IsClosed (latePart e 2)) (hc' : IsClosed (latePart e' 2))
    (h₁ : S₁.IsIso S j fun x => γ (j x)) (h₂ : S₂.IsIso S j' fun x => γ (j' x))
    (h₁' : S₁.IsIso S' i 1) (h₂' : S₂.IsIso S' i' 1) (he : ∀ k, S₁.IsExactAt (N k) (e k))
    (he' : ∀ k, S₂.IsExactAt (N k) (e' k)) (p : M) : S'.IsScaledAt S id γ p := by
  have hn (k : K) {u : ℝ} (hu : u ∈ Ioo (-(1 / 2)) (1 / 2)) (y : (Z k).Slice) :
      S'.IsScaledAt S id γ (c k (ε k * u, y)) :=
    (isScaledAt_neck hJ hst' hb' hr' (γ := 1) h₁' h₂' (he k) (he' k) hu y).id_of_common
      (isScaledAt_neck hJ hst hb hr h₁ h₂ (he k) (he' k) hu y) (.of_forall fun q => one_mul _)
  have ht {t : ℝ} (ht : 2 ≤ t) : 0 < 1 / (1 + t) ∧ 1 / (1 + t) < 1 / 2 :=
    ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩
  by_cases hp : p ∈ range a ∪ range a'
  · rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hx : x ∈ latePart e 2
      · obtain ⟨k, t, y, h, rfl⟩ := hx
        have h1 : a ((e k).map (ε k * t, y)) = c k (ε k * -(1 / (1 + t)), y) :=
          (hJ.left_map k (by linarith) y).2
        rw [h1]
        exact hn k ⟨neg_lt_neg (ht h).2, by linarith [(ht h).1]⟩ y
      · exact isScaledAt_of_part hc (fun x => apply_left_eq hJ hst hb hr)
          (fun x => apply_left_eq hJ hst' hb' hr') h₁ h₁' hx
    · by_cases hx : x ∈ latePart e' 2
      · obtain ⟨k, t, y, h, rfl⟩ := hx
        have h1 : a' ((e' k).map (ε' k * t, y)) = c k (ε' k * -(1 / (1 + t)), y) :=
          (hJ.symm.left_map k (by linarith) y).2
        have hs : ε' k = -ε k := hJ.sign_eq k
        have h2 : ε' k * -(1 / (1 + t)) = ε k * (1 / (1 + t)) := by
          rw [hs]
          ring
        rw [h1, h2]
        exact hn k ⟨by linarith [(ht h).1], (ht h).2⟩ y
      · exact isScaledAt_of_part hc' (fun x => apply_right_eq hJ hst hb hr)
          (fun x => apply_right_eq hJ hst' hb' hr') h₂ h₂' hx
  · obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (hJ.compl_eq.le hp)
    have h1 := hn k (u := 0) (by norm_num) y
    rwa [mul_zero] at h1

/-- The spin-c structure of a manifold with longer necks. -/
private theorem exists_isNeckOf_aux [T2Space L] [T2Space R] {κ κ' : Type*} {N₁ : κ → SliceDatum}
    {N₂ : κ' → SliceDatum} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
    {W' : S₁.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₁) (Sum.elim ε ε₁)}
    {W'' : S₂.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)}
    (hW : ∀ k p, 0 < ε k * p.1 → W'.map (.inl k) p = (e k).map (p.1 + ε k, p.2))
    (hW' : ∀ k p, 0 < ε' k * p.1 → W''.map (.inl k) p = (e' k).map (p.1 + ε' k, p.2))
    (he : ∀ k, S₁.IsExactAt (N k) (e k)) (he' : ∀ k, S₂.IsExactAt (N k) (e' k))
    {s₀ s : L → ℝ} {s₀' s' : R → ℝ} (hs₀ : IsEndTime (fun k => (e k).toEnd (hε k)) s₀)
    (hs₀' : IsEndTime (fun k => (e' k).toEnd (hε' k)) s₀')
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toMetricEnd) s') (hlt : IsLaterTime 1 s₀ s)
    (hlt' : IsLaterTime 1 s₀' s') (hc : IsClosed (latePart e 2)) (hc' : IsClosed (latePart e' 2))
    (h₁ : S₁.IsIso S j fun x => γ (j x)) (h₂ : S₂.IsIso S j' fun x => γ (j' x))
    (hγ : ∀ x, ‖γ x‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {b' : ℝ → ℝ} (hb' : IsNeckPlace (2 * (ρ + 1) + 6) b')
    {i : OpenPartialHomeomorph L M} {i' : OpenPartialHomeomorph R M}
    (st : IsStretched (fun k => (e k).toEnd (hε k)) (fun k => (e' k).toEnd (hε' k))
      (fun k => .refl (Z k).Slice) a a' c (ρ + 1) i i' b')
    {hU : T₁.IsUnion (𝓘(ℝ, ℝ).prod (𝓡 3)) T₂ i i'}
    {X : LongNeck T₁ s₀ T₂ s₀' hU.union (ρ + 1)} (hX : X.left = i) (hX' : X.right = i') :
    ∃ S' : SpincBundle hU.union,
      IsNeckOf (X.later hρ zero_le_one hlt hlt' hs.toIsNeckTime hs'.toIsNeckTime) S' W' W'' ∧
        hU.union.IsPositive T (.refl M) ∧ S'.AgreesAlong S (.refl M) := by
  obtain ⟨q, hq⟩ := IsOverlap.exists_hasNecks ⟨a, a', c, s₀, s₀', ρ + 1, b', hJ, hs₀, hs₀', st, hb',
    X, hX, hX'⟩
  have hp : S₁.plus.IsIdentification S₂.plus (i.trans i'.symm) :=
    hq.isIdentification (fun k => (he k).plus) fun k => (he' k).plus
  have hm : S₁.minus.IsIdentification S₂.minus (i.trans i'.symm) :=
    hq.isIdentification (fun k => (he k).minus) fun k => (he' k).minus
  have hl : S₁.plus.IsIdentification (S₁.union hU S₂ hp hm).plus X.left ∧
      S₁.minus.IsIdentification (S₁.union hU S₂ hp hm).minus X.left :=
    ⟨hX.symm ▸ MetricBundle.isIdentification_union_left hU hp,
      hX.symm ▸ MetricBundle.isIdentification_union_left hU hm⟩
  have hl' : S₂.plus.IsIdentification (S₁.union hU S₂ hp hm).plus X.right ∧
      S₂.minus.IsIdentification (S₁.union hU S₂ hp hm).minus X.right :=
    ⟨hX'.symm ▸ MetricBundle.isIdentification_union_right hU hp,
      hX'.symm ▸ MetricBundle.isIdentification_union_right hU hm⟩
  have ho : IsOpen {x | s x < 2 * ρ} := isOpen_lt hs.contMDiff.continuous continuous_const
  have ho' : IsOpen {x | s' x < 2 * ρ} := isOpen_lt hs'.contMDiff.continuous continuous_const
  refine ⟨S₁.union hU S₂ hp hm, ⟨hl.1.restrOpen ho, hl.2.restrOpen ho, hl'.1.restrOpen ho',
    hl'.2.restrOpen ho', hs, hs', hJ.sign_eq, fun k t y ht => ?_⟩,
    SpincBundle.agreesAlong_of_isScaledAt hγ (isScaledAt_id hJ hst hb hr st hb' (by linarith) hc hc'
      h₁ h₂ (SpincBundle.isIso_union_left hU hp hm) (SpincBundle.isIso_union_right hU hp hm) he
        he')⟩
  have h1 : ε' k = -ε k := hJ.sign_eq k
  have h2 : ε' k * (ε k * (t - (2 * ρ + 6))) = 2 * ρ + 6 - t := by
    rw [h1]
    linear_combination (2 * ρ + 6 - t) * hε k
  have h3 := hW k (ε k * t, y) (by
    rw [← mul_assoc, hε, one_mul]
    linarith [ht.1])
  have h4 := hW' k (ε k * (t - (2 * ρ + 6)), y) (by
    rw [h2]
    linarith [ht.2])
  have h5 := (st.apply_map_left k (t + 1) y ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have h6 := (st.apply_map_right k (t + 1) y ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  rw [show ε k * t + ε k = ε k * (t + 1) by ring] at h3
  rw [show ε k * (t - (2 * ρ + 6)) + ε' k = ε k * (t + 1 - (2 * (ρ + 1) + 6)) by
    rw [h1]
    ring] at h4
  show X.left _ = X.right _
  rw [hX, hX']
  exact (congrArg i h3).trans (h5.trans (h6.symm.trans (congrArg i' h4.symm)))

omit hJ hst hb hr in
/-- A long neck does not depend on the gauges. -/
private def reframe {s : L → ℝ} {s' : R → ℝ} (X : LongNeck T₁ s T₂ s' T r)
    {T₁' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {T₂' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} (h₁ : T₁'.frame = T₁.frame)
    (h₂ : T₂'.frame = T₂.frame) (h : T'.frame = T.frame) : LongNeck T₁' s T₂' s' T' r where
  left := X.left
  right := X.right
  time := X.time
  pos := X.pos
  isNeckTime := ⟨X.isNeckTime.contMDiff, h ▸ X.isNeckTime.sum_sq_frameDeriv_le⟩
  isNeckTime_left := ⟨X.isNeckTime_left.contMDiff, h₁ ▸ X.isNeckTime_left.sum_sq_frameDeriv_le⟩
  isNeckTime_right := ⟨X.isNeckTime_right.contMDiff, h₂ ▸ X.isNeckTime_right.sum_sq_frameDeriv_le⟩
  isNeckHalf_left := ⟨⟨X.isNeckHalf_left.contMDiffOn, X.isNeckHalf_left.contMDiffOn_symm,
    h ▸ h₁ ▸ X.isNeckHalf_left.mfderiv_frame⟩, X.isNeckHalf_left.source_eq,
      X.isNeckHalf_left.target_eq, X.isNeckHalf_left.apply_eq⟩
  isNeckHalf_right := ⟨⟨X.isNeckHalf_right.contMDiffOn, X.isNeckHalf_right.contMDiffOn_symm,
    h ▸ h₂ ▸ X.isNeckHalf_right.mfderiv_frame⟩, X.isNeckHalf_right.source_eq,
      X.isNeckHalf_right.target_eq, X.isNeckHalf_right.apply_eq⟩

omit hJ hst hb hr in
/-- The time on the ends of a spin-c structure. -/
private theorem isEndTime_toMetricEnd {S₁ : SpincStructure T₁} {κ : Type*} {N₁ : κ → SliceDatum}
    {ε₁ : κ → ℝ}
    {W : S₁.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₁) (Sum.elim ε ε₁)}
    {f : ∀ k, (Z k).EndOf T₁ (ε k)} (hW : ∀ k p, 0 < ε k * p.1 → W.map (.inl k) p = (f k).map p)
    {s : L → ℝ} (hs : IsEndTime (fun k => (f k).toEnd (hε k)) s) :
    IsEndTime (fun k => (W.toEnd (.inl k)).toMetricEnd) s where
  contMDiff := hs.contMDiff
  sum_sq_frameDeriv_le := (MetricFrame.isIdentification_refl_iff.1 S₁.isIdentification).symm ▸
    hs.sum_sq_frameDeriv_le
  apply_map k p hp := by
    have h1 : 0 < ε k * p.1 := (W.mem_source_map (.inl k) p).1 hp
    exact (congrArg s (hW k p h1)).trans (hs.apply_map k p (((f k).mem_source_map p).2 h1))
  eq_neg_one x hx := hs.eq_neg_one x fun h => hx <| by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    have h1 := ((f k).mem_source_map _).1 ((f k).map.map_target hk)
    have h2 := (W.map (.inl k)).map_source ((W.mem_source_map (.inl k) _).2 h1)
    exact mem_iUnion.2 ⟨k, (hW k _ h1).trans ((f k).map.right_inv hk) ▸ h2⟩

omit hJ hst hb hr in
/-- **Longer necks**, which are the same for all spin-c structures. -/
theorem Bordism.IsOverlap.exists_isNeckOf [Finite K] [T2Space L] [T2Space R]
    {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
    {e : ∀ k, (Z k).EndOf T₁ (ε k)} {e' : ∀ k, (Z k).EndOf T₂ (ε' k)}
    (h : IsOverlap (fun k => (e k).toEnd (hε k)) (fun k => (e' k).toEnd (hε' k))
      (fun k => .refl (Z k).Slice) T j j') {f : ∀ k, (Z k).EndOf T₁ (ε k)}
    {f' : ∀ k, (Z k).EndOf T₂ (ε' k)}
    (hf : ∀ k p, 0 < ε k * p.1 → (f k).map p = (e k).map (p.1 + ε k, p.2))
    (hf' : ∀ k p, 0 < ε' k * p.1 → (f' k).map p = (e' k).map (p.1 + ε' k, p.2)) {s : L → ℝ}
    {s' : R → ℝ} (hs : IsEndTime (fun k => (f k).toEnd (hε k)) s)
    (hs' : IsEndTime (fun k => (f' k).toEnd (hε' k)) s') {r : ℝ} (hr : 0 < r) :
    ∃ (T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (X : LongNeck T₁ s T₂ s' T' r),
      (∀ x ∉ ⋃ k, (e k).map.target, x ∈ X.left.source ∧ X.left x = j x) ∧
      (∀ x ∉ ⋃ k, (e' k).map.target, x ∈ X.right.source ∧ X.right x = j' x) ∧
      ∀ {κ κ' : Type} {N : ∀ k, (Z k).Datum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum}
        {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {S₁ : SpincStructure T₁} {S₂ : SpincStructure T₂}
        {S : SpincStructure T}
        {W' : S₁.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₁) (Sum.elim ε ε₁)}
        {W'' : S₂.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)},
        (∀ k p, 0 < ε k * p.1 → W'.map (.inl k) p = (f k).map p) →
        (∀ k p, 0 < ε' k * p.1 → W''.map (.inl k) p = (f' k).map p) →
        S.bundle.IsUnionOf S₁.bundle S₂.bundle j j' → T'.IsPositive T (.refl M) ∧
          ∃ (S' : SpincStructure T') (X' : LongNeck S₁.frame s S₂.frame s' S'.frame r),
            X'.left = X.left ∧ X'.right = X.right ∧ IsNeckOf X' S'.bundle W' W'' ∧
              S'.bundle.AgreesAlong S.bundle (.refl M) := by
  rcases isEmpty_or_nonempty L with hL | hL
  · have hM : IsEmpty M := ⟨fun p => hL.false (j.symm p)⟩
    have hR : IsEmpty R := ⟨fun x => hM.false (j' x)⟩
    have hK : IsEmpty K := ⟨fun k => hL.false ((e k).map (0, Classical.arbitrary _))⟩
    have hI {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
        {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} : T₁.IsNeckHalf T j s 0 r :=
      ⟨⟨fun x => isEmptyElim x, fun p => isEmptyElim p, fun _ x => isEmptyElim x⟩,
        Subsingleton.elim _ _, Subsingleton.elim _ _, fun x => isEmptyElim x⟩
    have hI' {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
        {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} :
        T₂.IsNeckHalf T j' s' (fun y => -(0 : M → ℝ) y) r :=
      ⟨⟨fun x => isEmptyElim x, fun p => isEmptyElim p, fun _ x => isEmptyElim x⟩,
        Subsingleton.elim _ _, Subsingleton.elim _ _, fun x => isEmptyElim x⟩
    refine ⟨T, ⟨j, j', 0, hr, ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩, hs.toIsNeckTime,
      hs'.toIsNeckTime, hI, hI'⟩, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_⟩
    intro κ κ' N N₁ N₂ ε₁ ε₂ S₁ S₂ S W' W'' hW hW' _
    have hs₁ := isEndTime_toMetricEnd hW hs
    have hs₁' := isEndTime_toMetricEnd hW' hs'
    obtain ⟨h5, h6⟩ := SpincBundle.agreesAlong_of_isScaledAt (S := S.bundle) (S' := S.bundle)
      (γ := 1) (fun p => isEmptyElim p) fun p => isEmptyElim p
    exact ⟨(MetricFrame.isIdentification_refl_iff.2 rfl).isPositive, S, ⟨j, j', 0, hr,
      ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩, hs₁.toIsNeckTime, hs₁'.toIsNeckTime, hI,
        hI'⟩, rfl, rfl, ⟨.of_forall_exists fun x => isEmptyElim x,
        .of_forall_exists fun x => isEmptyElim x, .of_forall_exists fun x => isEmptyElim x,
        .of_forall_exists fun x => isEmptyElim x, hs₁, hs₁', fun k => isEmptyElim k,
        fun k => isEmptyElim k⟩, h6⟩
  have : Nonempty R := ⟨j'.symm (j (Classical.arbitrary L))⟩
  obtain ⟨q, hq⟩ := h.exists_hasNecks
  have hc := isClosed_latePart hε two_pos (by linarith [hq.three_lt]) (e := e)
    ⟨hq.source_left ▸ j.open_source⟩
  have hc' := isClosed_latePart hε' two_pos (by linarith [hq.three_lt]) (e := e')
    ⟨hq.source_right ▸ j'.open_source⟩
  obtain ⟨a, a', c, s₀, s₀', r₀, b, hJ, hs₀, hs₀', hst, hb, X₀, rfl, rfl⟩ := h.exists_longNeck
  obtain ⟨b', hb', hb0, hb1⟩ := exists_neckPlace (ℓ := 2 * (r + 1) + 6) (T := 2) (by linarith)
  obtain ⟨i, i', hU, st, X, hX, hX'⟩ := hJ.exists_longNeck_of_neckPlace hs₀ hs₀' (by linarith)
    hb' hb0 hb1
  have hb' : IsNeckPlace (2 * (r + 1) + 6) b' :=
    ⟨fun t ht => (hb' t ht).2.1, fun t ht => (hb' t ht).2.2, hb0, hb1⟩
  obtain ⟨hlt, hl0⟩ := isLaterTime hε hf hs₀ hs
  obtain ⟨hlt', hl0'⟩ := isLaterTime hε' hf' hs₀' hs'
  refine ⟨hU.union, X.later hr zero_le_one hlt hlt' hs.toIsNeckTime hs'.toIsNeckTime,
    fun x hx => ⟨⟨(congrArg (x ∈ ·.source) hX).mpr (st.apply_left x hx).1,
      (hl0 x hx).trans_lt (by linarith)⟩, ?_⟩, fun x hx => ⟨⟨(congrArg (x ∈ ·.source) hX').mpr
        (st.apply_right x hx).1, (hl0' x hx).trans_lt (by linarith)⟩, ?_⟩, ?_⟩
  · show X.left x = X₀.left x
    rw [hX, (st.apply_left x hx).2, (hst.apply_left x hx).2]
  · show X.right x = X₀.right x
    rw [hX', (st.apply_right x hx).2, (hst.apply_right x hx).2]
  intro κ κ' N N₁ N₂ ε₁ ε₂ S₁ S₂ S W' W'' hW hW' ⟨γ, h₁, h₂⟩
  have hγ (p : M) : ‖γ p‖ = 1 := by
    rcases hq.union_target.ge (mem_univ p) with h3 | h3
    · exact (congrArg (‖γ ·‖) (X₀.left.right_inv h3)).symm.trans
        (h₁.norm_eq_one _ (X₀.left.map_target h3))
    · exact (congrArg (‖γ ·‖) (X₀.right.right_inv h3)).symm.trans
        (h₂.norm_eq_one _ (X₀.right.map_target h3))
  have hT₁ := MetricFrame.isIdentification_refl_iff.1 S₁.isIdentification
  have hT₂ := MetricFrame.isIdentification_refl_iff.1 S₂.isIdentification
  have hs₁ := isEndTime_toMetricEnd hW hs
  have hs₁' := isEndTime_toMetricEnd hW' hs'
  have hW (k p) (hp : 0 < ε k * p.1) := (hW k p hp).trans (hf k p hp)
  have hW' (k p) (hp : 0 < ε' k * p.1) := (hW' k p hp).trans (hf' k p hp)
  have he (k : K) : S₁.bundle.IsExactAt (N k) (e k) :=
    SpincBundle.isExactAt_of_map_eq (W'.isIdentification_plus (.inl k))
      (W'.isIdentification_minus (.inl k)) (hε k) fun p hp =>
        ⟨(W'.mem_source_map (.inl k) p).2 hp, hW k p hp⟩
  have he' (k : K) : S₂.bundle.IsExactAt (N k) (e' k) :=
    SpincBundle.isExactAt_of_map_eq (W''.isIdentification_plus (.inl k))
      (W''.isIdentification_minus (.inl k)) (hε' k) fun p hp =>
        ⟨(W''.mem_source_map (.inl k) p).2 hp, hW' k p hp⟩
  have hU' : S₁.frame.IsUnion (𝓘(ℝ, ℝ).prod (𝓡 3)) S₂.frame i i' :=
    ⟨hU.contMDiffOn_left, hU.contMDiffOn_left_symm, hU.contMDiffOn_right, hU.contMDiffOn_right_symm,
      hU.union_target, hU.isIdentification.contMDiffOn, hU.isIdentification.contMDiffOn_symm,
      hT₁.symm ▸ hT₂.symm ▸ hU.isIdentification.mfderiv_frame⟩
  have hT : hU'.union.frame = hU.union.frame := by
    show MetricFrame.unionFrame _ _ _ _ _ = MetricFrame.unionFrame _ _ _ _ _
    unfold MetricFrame.unionFrame
    rw [hT₁, hT₂]
  obtain ⟨S', h3, h4, h5⟩ := exists_isNeckOf_aux (S := S.bundle) (γ := γ)
    (e := fun k => ⟨(e k).map, (e k).mem_source_map, S₁.isIdentification_frame
      (e k).isIdentification⟩)
    (e' := fun k => ⟨(e' k).map, (e' k).mem_source_map, S₂.isIdentification_frame
      (e' k).isIdentification⟩) (hε := hε) (hε' := hε')
    ⟨⟨hJ.disjoint_left, hJ.disjoint_right, hJ.sign_eq, hJ.isIdentification⟩,
      hJ.isLocalDiffeomorph_left, hJ.isLocalDiffeomorph_right, hJ.injective_left,
      hJ.injective_right, hJ.disjoint, hJ.isLocalDiffeomorphAt_neck, hJ.injective_neck,
      hJ.compl_eq, hJ.neck_left, hJ.neck_right⟩
    ⟨hst.apply_left, hst.apply_right, hst.abs_lt_one, hst.apply_map_left, hst.apply_map_right,
      hst.exists_of_mem_source⟩ hb X₀.pos hW hW' (fun k => ⟨(he k).plus, (he k).minus⟩)
    (fun k => ⟨(he' k).plus, (he' k).minus⟩)
    ⟨⟨hs₀.contMDiff, hT₁.symm ▸ hs₀.sum_sq_frameDeriv_le⟩, hs₀.apply_map, hs₀.eq_neg_one⟩
    ⟨⟨hs₀'.contMDiff, hT₂.symm ▸ hs₀'.sum_sq_frameDeriv_le⟩, hs₀'.apply_map, hs₀'.eq_neg_one⟩
    hs₁ hs₁' hlt hlt' hc hc' h₁ h₂ hγ hr hb'
    ⟨st.apply_left, st.apply_right, st.abs_lt_one, st.apply_map_left, st.apply_map_right,
      st.exists_of_mem_source⟩ (hU := hU') (X := reframe X hT₁ hT₂ hT) hX hX'
  have h6 := (MetricFrame.isIdentification_refl_iff.2 hT.symm).isPositive.trans
    (h4.trans S.isIdentification.isPositive)
  rw [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_trans] at h6
  exact ⟨h6, ⟨hU'.union, MetricFrame.isIdentification_refl_iff.2 hT, S'⟩, _, rfl, rfl, h3, h5⟩

end FurtherProofs.MonopoleKnot

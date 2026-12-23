/-
Ends which the halves of necks give.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks

/-!
# Ends of parts

A four-manifold is cut along the slice in the middle of a neck.  The halves of the neck are ends of
the two parts.  With other times than those of `Join.lateEnd` and `Join.earlyEnd` they begin a
little before the time zero.

## Main definitions

* `FurtherProofs.MonopoleKnot.halfLate`: the end which the first half of a neck gives.
* `FurtherProofs.MonopoleKnot.halfEarly`: the end which the second half of a neck gives.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

/-- The times after `-1 / 2` as the first half of a neck. -/
def halfLateTime : OpenPartialHomeomorph ℝ ℝ where
  toFun t := -(1 + t)⁻¹ / 2
  invFun s := -(2 * s)⁻¹ - 1
  source := Ioi (-2⁻¹)
  target := Ioo (-1) 0
  map_source' t ht := by
    have h1 : 2⁻¹ < 1 + t := by linarith [mem_Ioi.1 ht]
    have h2 := inv_strictAnti₀ (by norm_num) h1
    rw [inv_inv] at h2
    have h3 : 0 < (1 + t)⁻¹ := inv_pos.2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  map_target' s hs := by
    have h1 := inv_strictAnti₀ (neg_pos.2 hs.2) (by linarith [hs.1] : -s < 1)
    rw [inv_neg, inv_one] at h1
    rw [mem_Ioi, mul_inv]
    linarith
  left_inv' t _ := by
    rw [show 2 * (-(1 + t)⁻¹ / 2) = -(1 + t)⁻¹ by ring, inv_neg, inv_inv]
    ring
  right_inv' s _ := by
    rw [show 1 + (-(2 * s)⁻¹ - 1) = -(2 * s)⁻¹ by ring, inv_neg, inv_inv]
    ring
  open_source := isOpen_Ioi
  open_target := isOpen_Ioo
  continuousOn_toFun := ((ContinuousOn.inv₀ (by fun_prop) fun t ht => by
    linarith [mem_Ioi.1 ht]).neg).div_const 2
  continuousOn_invFun := (ContinuousOn.inv₀ (by fun_prop) fun s hs =>
    mul_ne_zero two_ne_zero hs.2.ne).neg.sub continuousOn_const

/-- The times before `1 / 2` as the second half of a neck. -/
def halfEarlyTime : OpenPartialHomeomorph ℝ ℝ where
  toFun t := (1 - t)⁻¹ / 2
  invFun s := 1 - (2 * s)⁻¹
  source := Iio 2⁻¹
  target := Ioo 0 1
  map_source' t ht := by
    have h1 : 2⁻¹ < 1 - t := by linarith [mem_Iio.1 ht]
    have h2 := inv_strictAnti₀ (by norm_num) h1
    rw [inv_inv] at h2
    have h3 : 0 < (1 - t)⁻¹ := inv_pos.2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  map_target' s hs := by
    have h1 := inv_strictAnti₀ hs.1 hs.2
    rw [inv_one] at h1
    rw [mem_Iio, mul_inv]
    linarith
  left_inv' t _ := by
    rw [mul_div_cancel₀ _ two_ne_zero, inv_inv, sub_sub_cancel]
  right_inv' s _ := by
    rw [sub_sub_cancel, inv_inv, mul_div_cancel_left₀ _ two_ne_zero]
  open_source := isOpen_Iio
  open_target := isOpen_Ioo
  continuousOn_toFun := (ContinuousOn.inv₀ (by fun_prop) fun t ht => by
    linarith [mem_Iio.1 ht]).div_const 2
  continuousOn_invFun := continuousOn_const.sub (ContinuousOn.inv₀ (by fun_prop) fun s hs =>
    mul_ne_zero two_ne_zero hs.1.ne')

/-! ### Ends -/

section Ends

variable {M : Type*} [TopologicalSpace M] {K : Type*} [TopologicalSpace K]

/-- The end of a part which the first half of a neck gives. -/
def halfLate (c : OpenPartialHomeomorph (ℝ × K) M) : OpenPartialHomeomorph (ℝ × K) M :=
  (halfLateTime.prod (.refl K)).trans c

/-- The end of a part which the second half of a neck gives. -/
def halfEarly (c : OpenPartialHomeomorph (ℝ × K) M) : OpenPartialHomeomorph (ℝ × K) M :=
  (halfEarlyTime.prod (.refl K)).trans c

variable {c : OpenPartialHomeomorph (ℝ × K) M}

theorem halfLate_apply (p : ℝ × K) : halfLate c p = c (-(1 + p.1)⁻¹ / 2, p.2) := rfl

theorem halfEarly_apply (p : ℝ × K) : halfEarly c p = c ((1 - p.1)⁻¹ / 2, p.2) := rfl

theorem source_halfLate (hc : c.source = Ioo (-1) 1 ×ˢ univ) :
    (halfLate c).source = {p | -2⁻¹ < p.1} := by
  ext p
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, mem_univ _⟩, ?_⟩⟩
  rw [mem_preimage, hc]
  have h1 := halfLateTime.map_source h
  exact ⟨⟨h1.1, h1.2.trans one_pos⟩, mem_univ _⟩

theorem source_halfEarly (hc : c.source = Ioo (-1) 1 ×ˢ univ) :
    (halfEarly c).source = {p | p.1 < 2⁻¹} := by
  ext p
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, mem_univ _⟩, ?_⟩⟩
  rw [mem_preimage, hc]
  have h1 := halfEarlyTime.map_source h
  exact ⟨⟨(neg_lt_zero.2 one_pos).trans h1.1, h1.2⟩, mem_univ _⟩

/-- The end in the times of `lateEnd`. -/
theorem halfLate_eq (p : ℝ × K) : halfLate c p = lateEnd c (2 * p.1 + 1, p.2) := by
  rw [halfLate_apply, lateEnd_apply, show 1 + (2 * p.1 + 1) = (1 + p.1) * 2 by ring, mul_inv,
    neg_div, div_eq_mul_inv]

/-- The end in the times of `earlyEnd`. -/
theorem halfEarly_eq (p : ℝ × K) : halfEarly c p = earlyEnd c (2 * p.1 - 1, p.2) := by
  rw [halfEarly_apply, earlyEnd_apply, show 1 - (2 * p.1 - 1) = (1 - p.1) * 2 by ring, mul_inv,
    div_eq_mul_inv]

theorem image_halfLate {s t : Set (ℝ × K)} (h : ∀ p, p ∈ s ↔ (2 * p.1 + 1, p.2) ∈ t) :
    halfLate c '' s = lateEnd c '' t := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (h p).1 hp, (halfLate_eq p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    have h1 : (2 * ((p.1 - 1) / 2) + 1, p.2) = p := Prod.ext (by ring) rfl
    exact ⟨((p.1 - 1) / 2, p.2), (h _).2 (h1.symm ▸ hp), (halfLate_eq _).trans (by rw [h1])⟩

theorem image_halfEarly {s t : Set (ℝ × K)} (h : ∀ p, p ∈ s ↔ (2 * p.1 - 1, p.2) ∈ t) :
    halfEarly c '' s = earlyEnd c '' t := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (h p).1 hp, (halfEarly_eq p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    have h1 : (2 * ((p.1 + 1) / 2) - 1, p.2) = p := Prod.ext (by ring) rfl
    exact ⟨((p.1 + 1) / 2, p.2), (h _).2 (h1.symm ▸ hp), (halfEarly_eq _).trans (by rw [h1])⟩

theorem mem_target_halfLate (hc : c.source = Ioo (-1) 1 ×ˢ univ) {x : M} :
    x ∈ (halfLate c).target ↔ ∃ t y, -1 < t ∧ t < 0 ∧ c (t, y) = x := by
  rw [← (halfLate c).image_source_eq_target, source_halfLate hc, image_halfLate (t := {p | 0 < p.1})
    fun p => by
      show -2⁻¹ < p.1 ↔ 0 < 2 * p.1 + 1
      constructor <;> intro h <;> linarith, ← source_lateEnd hc, (lateEnd c).image_source_eq_target,
    mem_target_lateEnd hc]

theorem mem_target_halfEarly (hc : c.source = Ioo (-1) 1 ×ˢ univ) {x : M} :
    x ∈ (halfEarly c).target ↔ ∃ t y, 0 < t ∧ t < 1 ∧ c (t, y) = x := by
  rw [← (halfEarly c).image_source_eq_target, source_halfEarly hc,
    image_halfEarly (t := {p | p.1 < 0}) fun p => by
      show p.1 < 2⁻¹ ↔ 2 * p.1 - 1 < 0
      constructor <;> intro h <;> linarith, ← source_earlyEnd hc,
    (earlyEnd c).image_source_eq_target, mem_target_earlyEnd hc]

/-- The end has no limits but in the middle of the neck. -/
theorem isClosed_halfLate [T2Space M] [CompactSpace K] (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    {U : Set M} (hU : ∀ y, c (0, y) ∉ U) :
    IsClosed (Subtype.val ⁻¹' (halfLate c '' {p | 0 ≤ p.1}) : Set U) := by
  rw [image_halfLate (t := {p | 1 ≤ p.1}) fun p => by
    show 0 ≤ p.1 ↔ 1 ≤ 2 * p.1 + 1
    constructor <;> intro h <;> linarith]
  exact isClosed_lateEnd hc hU

/-- The end has no limits but in the middle of the neck. -/
theorem isClosed_halfEarly [T2Space M] [CompactSpace K] (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    {U : Set M} (hU : ∀ y, c (0, y) ∉ U) :
    IsClosed (Subtype.val ⁻¹' (halfEarly c '' {p | p.1 ≤ 0}) : Set U) := by
  rw [image_halfEarly (t := {p | p.1 ≤ -1}) fun p => by
    show p.1 ≤ 0 ↔ 2 * p.1 - 1 ≤ -1
    constructor <;> intro h <;> linarith]
  exact isClosed_earlyEnd hc hU

variable {η η' : Type*} {Z : η → Type*} {Z' : η' → Type*} [∀ k, TopologicalSpace (Z k)]
  [∀ k, TopologicalSpace (Z' k)] {b : ∀ k, OpenPartialHomeomorph (ℝ × Z k) M}
  {b' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M} {U V : Set M}

/-- The part of a compact set between the new ends is compact. -/
theorem isCompact_of_isCut (h : IsCut b b' U V) {D : Set M} (hD : IsCompact D) {r : ℝ}
    (hr : 0 ≤ r) : IsCompact ((D ∩ U) \ ((⋃ k, halfEarly (b' k) '' {p | p.1 < -r}) ∪
      ⋃ k, halfLate (b k) '' {p | r < p.1})) := by
  have h1 (k) : halfEarly (b' k) '' {p | p.1 < -r} = earlyEnd (b' k) '' {p | p.1 < -(2 * r + 1)} :=
    image_halfEarly fun p => by
      show p.1 < -r ↔ 2 * p.1 - 1 < -(2 * r + 1)
      constructor <;> intro h <;> linarith
  have h2 (k) : halfLate (b k) '' {p | r < p.1} = lateEnd (b k) '' {p | 2 * r + 1 < p.1} :=
    image_halfLate fun p => by
      show r < p.1 ↔ 2 * r + 1 < 2 * p.1 + 1
      constructor <;> intro h <;> linarith
  simp only [h1, h2]
  exact h.isCompact hD (by linarith)

end Ends

section Positive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {K : Type*} [TopologicalSpace K]
  [ChartedSpace H' K] [IsManifold J ∞ K] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {T' : MetricFrame J K n} {c : OpenPartialHomeomorph (ℝ × K) M}

/-- The new ends have the orientation of the neck. -/
theorem isPositive_halfLate (h : T'.cylinder.IsPositive T c) :
    T'.cylinder.IsPositive T (halfLate c) := by
  have h0 (t : ℝ) (ht : t ∈ halfLateTime.source) : 0 < 1 + t := by
    have : (-2⁻¹ : ℝ) < t := ht
    linarith
  have hs (s : ℝ) (hs : s ∈ halfLateTime.target) : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs.2.ne
  refine ((MetricFrame.isIdentification_refl_iff.2 rfl).isPositive.prod
    (((contDiff_const.add contDiff_id).contDiffOn.inv fun t ht => (h0 t ht).ne').neg.div_const 2)
    (((contDiff_const.mul contDiff_id).contDiffOn.inv hs).neg.sub contDiffOn_const)
    fun t ht => ?_).trans h
  have h2 : HasDerivAt halfLateTime (- -(1 / (1 + t) ^ 2) / 2) t := by
    have h3 := (((hasDerivAt_id t).const_add 1).inv (h0 t ht).ne').neg.div_const 2
    exact h3.congr_deriv (by simp [neg_div])
  rw [h2.deriv, neg_neg]
  have := h0 t ht
  positivity

/-- The new ends have the orientation of the neck. -/
theorem isPositive_halfEarly (h : T'.cylinder.IsPositive T c) :
    T'.cylinder.IsPositive T (halfEarly c) := by
  have h0 (t : ℝ) (ht : t ∈ halfEarlyTime.source) : 0 < 1 - t := by
    have : t < (2⁻¹ : ℝ) := ht
    linarith
  have hs (s : ℝ) (hs : s ∈ halfEarlyTime.target) : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs.1.ne'
  refine ((MetricFrame.isIdentification_refl_iff.2 rfl).isPositive.prod
    (((contDiff_const.sub contDiff_id).contDiffOn.inv fun t ht => (h0 t ht).ne').div_const 2)
    (contDiffOn_const.sub ((contDiff_const.mul contDiff_id).contDiffOn.inv hs))
    fun t ht => ?_).trans h
  have h2 : HasDerivAt halfEarlyTime (1 / (1 - t) ^ 2 / 2) t :=
    (((hasDerivAt_id t).const_sub 1).inv (h0 t ht).ne').div_const 2 |>.congr_deriv (by simp)
  rw [h2.deriv]
  have := h0 t ht
  positivity

end Positive

end FurtherProofs.MonopoleKnot

/-
Spaces cut along the middles of necks.
-/
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Necks

A neck in a space is an open part which is the product of an interval and a slice.  A space is cut
along the slices in the middles of necks.  Each part then has new ends, half cylinders, in place of
the halves of the necks.

## Main definitions

* `FurtherProofs.InstantonKnot.Join.lateEnd`, `FurtherProofs.InstantonKnot.Join.earlyEnd`: the
  ends which the halves of a neck give.
* `FurtherProofs.InstantonKnot.Join.IsCut c c' U V`: the space is cut into the parts `U` and `V`.
-/

open scoped Topology
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- The positive times as the first half of a neck. -/
def lateTime : OpenPartialHomeomorph ℝ ℝ where
  toFun t := -(1 + t)⁻¹
  invFun s := -s⁻¹ - 1
  source := Ioi 0
  target := Ioo (-1) 0
  map_source' t ht := by
    have h1 : 1 < 1 + t := by linarith [mem_Ioi.1 ht]
    exact ⟨neg_lt_neg (inv_lt_one_of_one_lt₀ h1), neg_neg_of_pos (inv_pos.2 (one_pos.trans h1))⟩
  map_target' s hs := by
    have h1 : 1 < (-s)⁻¹ := (one_lt_inv₀ (neg_pos.2 hs.2)).2 (by linarith [hs.1])
    rw [inv_neg] at h1
    exact sub_pos.2 h1
  left_inv' t _ := by simp
  right_inv' s _ := by simp
  open_source := isOpen_Ioi
  open_target := isOpen_Ioo
  continuousOn_toFun := (ContinuousOn.inv₀ (by fun_prop) fun t ht => by
    linarith [mem_Ioi.1 ht]).neg
  continuousOn_invFun := (ContinuousOn.inv₀ continuousOn_id fun s hs => hs.2.ne).neg.sub
    continuousOn_const

/-- The negative times as the second half of a neck. -/
def earlyTime : OpenPartialHomeomorph ℝ ℝ where
  toFun t := (1 - t)⁻¹
  invFun s := 1 - s⁻¹
  source := Iio 0
  target := Ioo 0 1
  map_source' t ht := by
    have h1 : 1 < 1 - t := by linarith [mem_Iio.1 ht]
    exact ⟨inv_pos.2 (one_pos.trans h1), inv_lt_one_of_one_lt₀ h1⟩
  map_target' s hs := sub_neg.2 ((one_lt_inv₀ hs.1).2 hs.2)
  left_inv' t _ := by simp
  right_inv' s _ := by simp
  open_source := isOpen_Iio
  open_target := isOpen_Ioo
  continuousOn_toFun := ContinuousOn.inv₀ (by fun_prop) fun t ht => by linarith [mem_Iio.1 ht]
  continuousOn_invFun := continuousOn_const.sub (ContinuousOn.inv₀ continuousOn_id fun s hs =>
    hs.1.ne')

theorem lateTime_apply (t : ℝ) : lateTime t = -(1 + t)⁻¹ := rfl

theorem earlyTime_apply (t : ℝ) : earlyTime t = (1 - t)⁻¹ := rfl

variable {M : Type*} [TopologicalSpace M] {K : Type*} [TopologicalSpace K]

/-- The end of a part which the first half of a neck gives. -/
def lateEnd (c : OpenPartialHomeomorph (ℝ × K) M) : OpenPartialHomeomorph (ℝ × K) M :=
  (lateTime.prod (.refl K)).trans c

/-- The end of a part which the second half of a neck gives. -/
def earlyEnd (c : OpenPartialHomeomorph (ℝ × K) M) : OpenPartialHomeomorph (ℝ × K) M :=
  (earlyTime.prod (.refl K)).trans c

variable {c : OpenPartialHomeomorph (ℝ × K) M}

theorem lateEnd_apply (p : ℝ × K) : lateEnd c p = c (-(1 + p.1)⁻¹, p.2) := rfl

theorem earlyEnd_apply (p : ℝ × K) : earlyEnd c p = c ((1 - p.1)⁻¹, p.2) := rfl

theorem source_lateEnd (hc : c.source = Ioo (-1) 1 ×ˢ univ) :
    (lateEnd c).source = {p | 0 < p.1} := by
  ext p
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, mem_univ _⟩, ?_⟩⟩
  rw [mem_preimage, hc]
  have h1 := lateTime.map_source h
  exact ⟨⟨h1.1, h1.2.trans one_pos⟩, mem_univ _⟩

theorem source_earlyEnd (hc : c.source = Ioo (-1) 1 ×ˢ univ) :
    (earlyEnd c).source = {p | p.1 < 0} := by
  ext p
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, mem_univ _⟩, ?_⟩⟩
  rw [mem_preimage, hc]
  have h1 := earlyTime.map_source h
  exact ⟨⟨(neg_lt_zero.2 one_pos).trans h1.1, h1.2⟩, mem_univ _⟩

theorem mem_image_lateEnd {r : ℝ} (hr : 0 ≤ r) {x : M} :
    x ∈ lateEnd c '' {p | r < p.1} ↔ ∃ t y, -(1 + r)⁻¹ < t ∧ t < 0 ∧ c (t, y) = x := by
  have h0 : 0 < 1 + r := by linarith
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨lateTime p.1, p.2, neg_lt_neg (inv_strictAnti₀ h0 (add_lt_add_right hp 1)),
      (lateTime.map_source (hr.trans_lt hp)).2, rfl⟩
  · rintro ⟨t, y, h1, h2, rfl⟩
    have h3 : -1 < t := (neg_le_neg (inv_le_one_of_one_le₀ (by linarith))).trans_lt h1
    refine ⟨(lateTime.symm t, y), ?_, congrArg (fun s => c (s, y)) (lateTime.right_inv ⟨h3, h2⟩)⟩
    have h4 := (lt_inv_comm₀ (neg_pos.2 h2) h0).1 (neg_lt.1 h1)
    rw [inv_neg] at h4
    exact lt_sub_iff_add_lt'.2 h4

theorem mem_image_earlyEnd {r : ℝ} (hr : 0 ≤ r) {x : M} :
    x ∈ earlyEnd c '' {p | p.1 < -r} ↔ ∃ t y, 0 < t ∧ t < (1 + r)⁻¹ ∧ c (t, y) = x := by
  have h0 : 0 < 1 + r := by linarith
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.1 < -r := hp
    exact ⟨earlyTime p.1, p.2, (earlyTime.map_source (hp'.trans_le (neg_nonpos.2 hr))).1,
      inv_strictAnti₀ h0 (by linarith), rfl⟩
  · rintro ⟨t, y, h1, h2, rfl⟩
    have h3 : t < 1 := h2.trans_le (inv_le_one_of_one_le₀ (by linarith))
    refine ⟨(earlyTime.symm t, y), ?_, congrArg (fun s => c (s, y)) (earlyTime.right_inv ⟨h1, h3⟩)⟩
    have h4 := (lt_inv_comm₀ h1 h0).1 h2
    show 1 - t⁻¹ < -r
    linarith

theorem mem_target_lateEnd (hc : c.source = Ioo (-1) 1 ×ˢ univ) {x : M} :
    x ∈ (lateEnd c).target ↔ ∃ t y, -1 < t ∧ t < 0 ∧ c (t, y) = x := by
  rw [← (lateEnd c).image_source_eq_target, source_lateEnd hc, mem_image_lateEnd le_rfl, add_zero,
    inv_one]

theorem mem_target_earlyEnd (hc : c.source = Ioo (-1) 1 ×ˢ univ) {x : M} :
    x ∈ (earlyEnd c).target ↔ ∃ t y, 0 < t ∧ t < 1 ∧ c (t, y) = x := by
  have h := mem_image_earlyEnd (c := c) le_rfl (x := x)
  rw [neg_zero, add_zero, inv_one] at h
  rw [← (earlyEnd c).image_source_eq_target, source_earlyEnd hc, h]

/-- The end has no limits but in the middle of the neck. -/
theorem isClosed_lateEnd [T2Space M] [CompactSpace K] (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    {U : Set M} (hU : ∀ y, c (0, y) ∉ U) :
    IsClosed (Subtype.val ⁻¹' (lateEnd c '' {p | 1 ≤ p.1}) : Set U) := by
  have h1 : IsCompact (c '' (Icc (-2⁻¹) 0 ×ˢ univ)) := by
    refine (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (c.continuousOn.mono ?_)
    rw [hc]
    exact prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) subset_rfl
  convert h1.isClosed.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, ht, h2⟩
    have ht : 1 ≤ t := ht
    refine ⟨(-(1 + t)⁻¹, y), ⟨⟨neg_le_neg (inv_anti₀ two_pos (by linarith)), ?_⟩, mem_univ _⟩, h2⟩
    exact neg_nonpos.2 (inv_nonneg.2 (by linarith))
  · rintro ⟨⟨t, y⟩, ⟨⟨h2, h3⟩, -⟩, h4⟩
    have h5 : -1 < t := by linarith [show (-2⁻¹ : ℝ) ≤ t from h2]
    have h6 : t < 0 := h3.lt_of_ne fun h0 => hU y (by
      rw [← show t = 0 from h0, h4]
      exact x.2)
    refine ⟨(lateTime.symm t, y), ?_, (congrArg (fun s => c (s, y))
      (lateTime.right_inv ⟨h5, h6⟩)).trans h4⟩
    have h7 : 2 ≤ (-t)⁻¹ := (le_inv_comm₀ two_pos (neg_pos.2 h6)).2 (neg_le.1 h2)
    rw [inv_neg] at h7
    show 1 ≤ -t⁻¹ - 1
    linarith

/-- The end has no limits but in the middle of the neck. -/
theorem isClosed_earlyEnd [T2Space M] [CompactSpace K] (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    {U : Set M} (hU : ∀ y, c (0, y) ∉ U) :
    IsClosed (Subtype.val ⁻¹' (earlyEnd c '' {p | p.1 ≤ -1}) : Set U) := by
  have h1 : IsCompact (c '' (Icc 0 2⁻¹ ×ˢ univ)) := by
    refine (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (c.continuousOn.mono ?_)
    rw [hc]
    exact prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) subset_rfl
  convert h1.isClosed.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, ht, h2⟩
    have ht : t ≤ -1 := ht
    exact ⟨((1 - t)⁻¹, y), ⟨⟨inv_nonneg.2 (by linarith), inv_anti₀ two_pos (by linarith)⟩,
      mem_univ _⟩, h2⟩
  · rintro ⟨⟨t, y⟩, ⟨⟨h2, h3⟩, -⟩, h4⟩
    have h5 : t < 1 := by linarith [show t ≤ (2⁻¹ : ℝ) from h3]
    have h6 : 0 < t := h2.lt_of_ne' fun h0 => hU y (by
      rw [← show t = 0 from h0, h4]
      exact x.2)
    refine ⟨(earlyTime.symm t, y), ?_, (congrArg (fun s => c (s, y))
      (earlyTime.right_inv ⟨h6, h5⟩)).trans h4⟩
    have h7 : 2 ≤ t⁻¹ := (le_inv_comm₀ two_pos h6).2 h3
    show 1 - t⁻¹ ≤ -1
    linarith

variable {η η' : Type*} {Z : η → Type*} {Z' : η' → Type*} [∀ k, TopologicalSpace (Z k)]
  [∀ k, TopologicalSpace (Z' k)]

/-- The necks `c` lead from the open part `U` to the open part `V`, and the necks `c'` lead back.
The slices in their middles are the rest. -/
structure IsCut (c : ∀ k, OpenPartialHomeomorph (ℝ × Z k) M)
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M) (U V : Set M) : Prop where
  isOpen_left : IsOpen U
  isOpen_right : IsOpen V
  disjoint : Disjoint U V
  compl_eq : (U ∪ V)ᶜ = (⋃ k, range fun y => c k (0, y)) ∪ ⋃ k, range fun y => c' k (0, y)
  source_eq (k : η) : (c k).source = Ioo (-1) 1 ×ˢ univ
  source_eq' (k : η') : (c' k).source = Ioo (-1) 1 ×ˢ univ
  mem_left (k : η) (t : ℝ) (y : Z k) : -1 < t → t < 0 → c k (t, y) ∈ U
  mem_right (k : η) (t : ℝ) (y : Z k) : 0 < t → t < 1 → c k (t, y) ∈ V
  mem_right' (k : η') (t : ℝ) (y : Z' k) : -1 < t → t < 0 → c' k (t, y) ∈ V
  mem_left' (k : η') (t : ℝ) (y : Z' k) : 0 < t → t < 1 → c' k (t, y) ∈ U

namespace IsCut

variable {c : ∀ k, OpenPartialHomeomorph (ℝ × Z k) M}
  {c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M} {U V : Set M}

theorem symm (h : IsCut c c' U V) : IsCut c' c V U :=
  ⟨h.isOpen_right, h.isOpen_left, h.disjoint.symm, by rw [union_comm, h.compl_eq, union_comm],
    h.source_eq', h.source_eq, h.mem_right', h.mem_left', h.mem_left, h.mem_right⟩

theorem mem_or (h : IsCut c c' U V) (x : M) :
    x ∈ U ∨ x ∈ V ∨ (∃ k y, c k (0, y) = x) ∨ ∃ k y, c' k (0, y) = x := by
  by_cases hx : x ∈ U ∪ V
  · exact hx.imp id .inl
  · have h1 := h.compl_eq.le hx
    simp only [mem_union, mem_iUnion, mem_range] at h1
    exact .inr (.inr h1)

theorem notMem (h : IsCut c c' U V) (k : η) (y : Z k) : c k (0, y) ∉ U := fun hy =>
  h.compl_eq.ge (.inl (mem_iUnion.2 ⟨k, y, rfl⟩)) (.inl hy)

theorem notMem' (h : IsCut c c' U V) (k : η') (y : Z' k) : c' k (0, y) ∉ U := fun hy =>
  h.compl_eq.ge (.inr (mem_iUnion.2 ⟨k, y, rfl⟩)) (.inl hy)

/-- The part of a neck that lies in `U`. -/
theorem mem_left_iff (h : IsCut c c' U V) {k : η} {t : ℝ} {y : Z k} (ht : t ∈ Ioo (-1) 1) :
    c k (t, y) ∈ U ↔ t < 0 := by
  refine ⟨fun hx => lt_of_not_ge fun h1 => ?_, h.mem_left k t y ht.1⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact h.notMem k y hx
  · exact disjoint_left.1 h.disjoint hx (h.mem_right k t y h1 ht.2)

/-- The part of a neck that lies in `U`. -/
theorem mem_left_iff' (h : IsCut c c' U V) {k : η'} {t : ℝ} {y : Z' k} (ht : t ∈ Ioo (-1) 1) :
    c' k (t, y) ∈ U ↔ 0 < t := by
  refine ⟨fun hx => lt_of_not_ge fun h1 => ?_, fun h1 => h.mem_left' k t y h1 ht.2⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact h.notMem' k y hx
  · exact disjoint_left.1 h.disjoint hx (h.mem_right' k t y ht.1 h1)

/-- The part of a compact set between the new ends is compact. -/
theorem isCompact (h : IsCut c c' U V) {D : Set M} (hD : IsCompact D) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact ((D ∩ U) \ ((⋃ k, earlyEnd (c' k) '' {p | p.1 < -r}) ∪
      ⋃ k, lateEnd (c k) '' {p | r < p.1})) := by
  have h0 : (1 + r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h0' : 0 < (1 + r)⁻¹ := inv_pos.2 (by linarith)
  have h2 : IsOpen (V ∪ ((⋃ k, c k '' (Ioo (-(1 + r)⁻¹) 1 ×ˢ univ)) ∪
      ⋃ k, c' k '' (Ioo (-1) (1 + r)⁻¹ ×ˢ univ))) := by
    refine h.isOpen_right.union ((isOpen_iUnion fun k => ?_).union (isOpen_iUnion fun k => ?_))
    · refine (c k).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ) ?_
      rw [h.source_eq]
      exact prod_mono (Ioo_subset_Ioo_left (neg_le_neg h0)) subset_rfl
    · refine (c' k).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ) ?_
      rw [h.source_eq']
      exact prod_mono (Ioo_subset_Ioo_right h0) subset_rfl
  convert hD.inter_right h2.isClosed_compl using 1
  ext x
  simp only [mem_sdiff, mem_inter_iff, mem_union, mem_iUnion, mem_image_earlyEnd hr,
    mem_image_lateEnd hr, mem_compl_iff, not_or, not_exists]
  constructor
  · rintro ⟨⟨hxD, hx⟩, h3, h4⟩
    refine ⟨hxD, disjoint_left.1 h.disjoint hx, fun k => ?_, fun k => ?_⟩
    · rintro ⟨⟨t, y⟩, ⟨⟨h5, h6⟩, -⟩, rfl⟩
      exact h4 k t y ⟨h5, (h.mem_left_iff ⟨(neg_le_neg h0).trans_lt h5, h6⟩).1 hx, rfl⟩
    · rintro ⟨⟨t, y⟩, ⟨⟨h5, h6⟩, -⟩, rfl⟩
      exact h3 k t y ⟨(h.mem_left_iff' ⟨h5, h6.trans_le h0⟩).1 hx, h6, rfl⟩
  · rintro ⟨hxD, h3, h4, h5⟩
    refine ⟨⟨hxD, ?_⟩, fun k t y h6 => h5 k ⟨(t, y), ⟨⟨(neg_lt_zero.2 one_pos).trans h6.1, h6.2.1⟩,
      mem_univ _⟩, h6.2.2⟩, fun k t y h6 => h4 k ⟨(t, y), ⟨⟨h6.1, h6.2.1.trans one_pos⟩,
      mem_univ _⟩, h6.2.2⟩⟩
    rcases h.mem_or x with hx | hx | ⟨k, y, rfl⟩ | ⟨k, y, rfl⟩
    · exact hx
    · exact absurd hx h3
    · exact absurd ⟨(0, y), ⟨⟨neg_lt_zero.2 h0', one_pos⟩, mem_univ _⟩, rfl⟩ (h4 k)
    · exact absurd ⟨(0, y), ⟨⟨neg_lt_zero.2 one_pos, h0'⟩, mem_univ _⟩, rfl⟩ (h5 k)

/-- The new ends have no limits in the part. -/
theorem isClosed_late [T2Space M] (h : IsCut c c' U V) (k : η) [CompactSpace (Z k)] :
    IsClosed (Subtype.val ⁻¹' (lateEnd (c k) '' {p | 1 ≤ p.1}) : Set U) :=
  isClosed_lateEnd (h.source_eq k) (h.notMem k)

/-- The new ends have no limits in the part. -/
theorem isClosed_early [T2Space M] (h : IsCut c c' U V) (k : η') [CompactSpace (Z' k)] :
    IsClosed (Subtype.val ⁻¹' (earlyEnd (c' k) '' {p | p.1 ≤ -1}) : Set U) :=
  isClosed_earlyEnd (h.source_eq' k) (h.notMem' k)

/-- A component of a part which meets no neck is a component of the space. -/
theorem exists_mem [LocallyConnectedSpace M] (h : IsCut c c' U V) {x : M} (hx : x ∈ U) :
    connectedComponent x ⊆ connectedComponentIn U x ∨ ∃ y ∈ connectedComponentIn U x,
      (∃ k, y ∈ (earlyEnd (c' k)).target) ∨ ∃ k, y ∈ (lateEnd (c k)).target := by
  by_contra! h1
  obtain ⟨h0, h1⟩ := h1
  have hlate (k : η) (t : ℝ) (y : Z k) (ht : -1 < t) (ht' : t < 0) :
      c k (t, y) ∉ connectedComponentIn U x := fun hy =>
    (h1 _ hy).2 k ((mem_target_lateEnd (h.source_eq k)).2 ⟨t, y, ht, ht', rfl⟩)
  have hearly (k : η') (t : ℝ) (y : Z' k) (ht : 0 < t) (ht' : t < 1) :
      c' k (t, y) ∉ connectedComponentIn U x := fun hy =>
    (h1 _ hy).1 k ((mem_target_earlyEnd (h.source_eq' k)).2 ⟨t, y, ht, ht', rfl⟩)
  have hU := connectedComponentIn_subset U x
  have hopen : IsOpen (connectedComponentIn U x) := h.isOpen_left.connectedComponentIn
  have hclosed : IsClosed (connectedComponentIn U x) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    rcases h.mem_or z with hz' | hz' | ⟨k, y, rfl⟩ | ⟨k, y, rfl⟩
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ h.isOpen_left.connectedComponentIn
        (mem_connectedComponentIn hz')
      rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hz'
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ h.isOpen_right hz'
      exact absurd hw (disjoint_left.1 h.disjoint (hU hw'))
    · have h0 : ((0 : ℝ), y) ∈ (c k).source := by simp [h.source_eq]
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (c k).open_target ((c k).map_source h0)
      have h2 := (c k).map_target hw
      rw [h.source_eq] at h2
      rw [← (c k).right_inv hw] at hw'
      exact absurd hw' (hlate k _ _ h2.1.1 ((h.mem_left_iff h2.1).1 (hU hw')))
    · have h0 : ((0 : ℝ), y) ∈ (c' k).source := by simp [h.source_eq']
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (c' k).open_target ((c' k).map_source h0)
      have h2 := (c' k).map_target hw
      rw [h.source_eq'] at h2
      rw [← (c' k).right_inv hw] at hw'
      exact absurd hw' (hearly k _ _ ((h.mem_left_iff' h2.1).1 (hU hw')) h2.1.2)
  exact h0 (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (mem_connectedComponentIn hx))

end IsCut

end FurtherProofs.InstantonKnot.Join

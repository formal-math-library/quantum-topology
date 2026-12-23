import Canon.Lemmas.Geometry.Manifold.SmoothArc.Arc
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth arcs, curves and stars in the real line

The local pictures of graphs in the real line: affine arcs, subsets containing an interval around a
point, subsets lying on one side of a point, stars with one and with two arcs, and the segment with
its two ends.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A point which is isolated in a set has there a star with no arcs. -/
theorem hasStarAt_zero {Γ V : Set M} {v : M} (h : {v} ∈ 𝓝[Γ] v) :
    Manifold.HasStarAt I Γ V v 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simpa using h, by simp⟩


/-- In a Hausdorff manifold, the least number of arcs of a star of a set at a point is the number
of arcs of any star there. -/
theorem HasStarAt.sInf_eq [T2Space M] {Γ V : Set M} {v : M} {n : ℕ} (h : HasStarAt I Γ V v n) :
    sInf {k | HasStarAt I Γ V v k} = n := by
  have : {k | HasStarAt I Γ V v k} = {n} := by
    ext k
    exact ⟨fun hk => hk.unique h, fun hk => hk ▸ h⟩
  rw [this, csInf_singleton]

/-- A star of a set at one of its points is still a star when a point off the set is added both
to the set and to the set which the arcs avoid. -/
theorem HasStarAt.union_singleton [T1Space M] {Γ V : Set M} {v c : M} {n : ℕ}
    (h : HasStarAt I Γ V v n) (hc : c ∉ Γ) (hvc : v ≠ c) :
    HasStarAt I (Γ ∪ {c}) (V ∪ {c}) v n := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  refine ⟨γ, h1, h2, ?_, fun y hy => ?_⟩
  · have hbot : 𝓝[{c}] v = ⊥ :=
      notMem_closure_iff_nhdsWithin_eq_bot.1 (by rw [closure_singleton]; exact hvc)
    rw [nhdsWithin_union, hbot, sup_bot_eq]
    exact h3
  · have hy' := h4 hy
    exact ⟨Or.inl hy'.1, fun h => h.elim hy'.2 fun h' => hc (h' ▸ hy'.1)⟩

/-- A point added to a closed set which does not contain it is isolated in the union: it has
there a star with no arcs. -/
theorem hasStarAt_zero_union_singleton {Γ V : Set M} {c : M} (hΓ : IsClosed Γ) (hc : c ∉ Γ) :
    HasStarAt I (Γ ∪ {c}) V c 0 :=
  hasStarAt_zero (mem_nhdsWithin.2 ⟨Γᶜ, hΓ.isOpen_compl, hc, fun _ hy =>
    hy.2.elim (fun h => absurd h hy.1) id⟩)

omit [TopologicalSpace M] in
/-- Adding a point off a set both to the set and to a set removed from it does not change what is
left. -/
theorem union_singleton_sdiff_union_singleton {Γ : Set M} (V : Set M) {c : M} (hc : c ∉ Γ) :
    (Γ ∪ {c}) \ (V ∪ {c}) = Γ \ V := by
  ext y
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1, fun h => h2 (Or.inl h)⟩
    · exact absurd (Or.inr h1) h2
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, fun h => h.elim h2 fun h' => hc (h' ▸ h1)⟩

end General

namespace RealLine

/-- An affine map of the real line which is not constant is a smooth embedded arc on every
set of parameters with unique derivatives. -/
theorem isSmoothArcOn_affine {c x : ℝ} (hc : c ≠ 0) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    IsSmoothArcOn 𝓘(ℝ, ℝ) (fun t : ℝ => c * t + x) J :=
  IsSmoothArcOn.of_comp hJ ((contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn)
    contMDiff_id hc fun _ _ => rfl

/-- A subset of the real line which contains an open interval around `x` is a smooth
curve near `x`, with `x` inside. -/
theorem isCurveAt_of_Ioo_subset {S : Set ℝ} {x c : ℝ} (hc : 0 < c)
    (h : Ioo (x - c) (x + c) ⊆ S) : IsCurveAt 𝓘(ℝ, ℝ) S x (Ioo (-1) 1) := by
  refine ⟨Ioo (x - c) (x + c), isOpen_Ioo, fun t => c * t + x, by simp,
    isSmoothArcOn_affine hc.ne' (uniqueDiffOn_Ioo _ _), ?_⟩
  rw [inter_eq_right.2 h, image_affine_Ioo hc]
  congr 1 <;> ring

/-- A subset of the real line lying on one side of its point `x` is not a smooth curve
with `x` inside. -/
theorem not_isCurveAt_of_subset_Ici {S : Set ℝ} {x : ℝ} (h : S ⊆ Ici x) :
    ¬ IsCurveAt 𝓘(ℝ, ℝ) S x (Ioo (-1) 1) := by
  rintro ⟨U, -, γ, hγ0, hγ, hSU⟩
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hge : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), x ≤ γ t := fun t ht =>
    h (hSU ▸ mem_image_of_mem γ (hsub ht) : γ t ∈ S ∩ U).1
  have hm : (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hp : (1 / 2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num)
    (hγ.continuousOn.mono hsub)
    (hγ.injOn.mono hsub) with hmono | hanti
  · have := hmono hm hz (by norm_num)
    rw [hγ0] at this
    exact absurd (hge _ hm) (not_le.2 this)
  · have := hanti hz hp (by norm_num)
    rw [hγ0] at this
    exact absurd (hge _ hp) (not_le.2 this)

/-- A subset of the real line which is a neighbourhood of its point `x` is not a smooth curve
ending at `x`. -/
theorem not_isCurveAt_Ico_of_mem_nhds {S : Set ℝ} {x : ℝ} (hS : S ∈ 𝓝 x) :
    ¬ IsCurveAt 𝓘(ℝ, ℝ) S x (Ico 0 1) := by
  rintro ⟨U, hU, γ, hγ0, hγ, hSU⟩
  have hxU : x ∈ U :=
    (hSU ▸ ⟨0, ⟨le_rfl, zero_lt_one⟩, hγ0⟩ : x ∈ S ∩ U).2
  have hnhds : S ∩ U ∈ 𝓝 x := Filter.inter_mem hS (hU.mem_nhds hxU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hmem : ∀ y : ℝ, |y - x| < ε → ∃ t ∈ Ico (0 : ℝ) 1, γ t = y := by
    intro y hy
    have : y ∈ S ∩ U := hball (by rwa [Metric.mem_ball, Real.dist_eq])
    rw [hSU] at this
    exact this
  obtain ⟨t₁, ht₁, h₁⟩ := hmem (x - ε / 2) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨t₂, ht₂, h₂⟩ := hmem (x + ε / 2) (by rw [abs_lt]; constructor <;> linarith)
  have hT : Icc 0 (max t₁ t₂) ⊆ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, lt_of_le_of_lt ht.2 (max_lt ht₁.2 ht₂.2)⟩
  have h0T : (0 : ℝ) ∈ Icc 0 (max t₁ t₂) := ⟨le_rfl, le_max_of_le_left ht₁.1⟩
  have h1T : t₁ ∈ Icc 0 (max t₁ t₂) := ⟨ht₁.1, le_max_left _ _⟩
  have h2T : t₂ ∈ Icc 0 (max t₁ t₂) := ⟨ht₂.1, le_max_right _ _⟩
  have ht₁pos : 0 < t₁ := by
    rcases ht₁.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hγ0] at h₁
      linarith
  have ht₂pos : 0 < t₂ := by
    rcases ht₂.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hγ0] at h₂
      linarith
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (le_max_of_le_left ht₁.1)
    (hγ.continuousOn.mono hT) (hγ.injOn.mono hT) with hmono | hanti
  · have := hmono h0T h1T ht₁pos
    rw [hγ0, h₁] at this
    linarith
  · have := hanti h0T h2T ht₂pos
    rw [hγ0, h₂] at this
    linarith

/-- The image of the unit interval under a decreasing affine map. -/
theorem image_affine_Icc_of_neg {c : ℝ} (hc : c < 0) (v : ℝ) :
    (fun t : ℝ => c * t + v) '' Icc 0 1 = Icc (c + v) v := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(y - v) / c, ⟨div_nonneg_of_nonpos (by linarith) hc.le, ?_⟩, ?_⟩
    · rw [div_le_one_of_neg hc]
      linarith
    · change c * ((y - v) / c) + v = y
      rw [mul_div_cancel₀ _ hc.ne]
      ring

/-- A star of one arc in the real line, along an affine arc leaving `v`. -/
theorem hasStarAt_one_affine {Γ V : Set ℝ} {v c : ℝ} (hc : c ≠ 0)
    (hnhds : (fun t : ℝ => c * t + v) '' Icc 0 1 ∈ 𝓝[Γ] v)
    (hsub : (fun t : ℝ => c * t + v) '' Icc 0 1 \ {v} ⊆ Γ \ V) :
    HasStarAt 𝓘(ℝ, ℝ) Γ V v 1 := by
  have hv : v ∈ (fun t : ℝ => c * t + v) '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine ⟨fun _ t => c * t + v, fun _ => ⟨by simp,
    isSmoothArcOn_affine hc (uniqueDiffOn_Icc zero_lt_one)⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, ?_, ?_⟩
  · rw [iUnion_const, insert_eq_of_mem hv]
    exact hnhds
  · rw [iUnion_const]
    exact hsub

/-- A star of two arcs in the real line, along the two directions at `v`. -/
theorem hasStarAt_two_line {Γ V : Set ℝ} {v c : ℝ} (hc : 0 < c)
    (hnhds : Icc (v - c) (v + c) ∈ 𝓝[Γ] v) (hsub : Icc (v - c) (v + c) \ {v} ⊆ Γ \ V) :
    HasStarAt 𝓘(ℝ, ℝ) Γ V v 2 := by
  have h0 : (fun t : ℝ => c * t + v) '' Icc 0 1 = Icc v (v + c) := by
    rw [image_affine_Icc' hc]
    congr 1 <;> ring
  have h1 : (fun t : ℝ => -c * t + v) '' Icc 0 1 = Icc (v - c) v := by
    rw [image_affine_Icc_of_neg (by linarith)]
    congr 1
    ring
  have himg : ∀ i : Fin 2, (fun t : ℝ => (if i = 0 then c else -c) * t + v) '' Icc 0 1 =
      if i = 0 then Icc v (v + c) else Icc (v - c) v := by
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hunion : (⋃ i : Fin 2, (fun t : ℝ => (if i = 0 then c else -c) * t + v) '' Icc 0 1) =
      Icc (v - c) (v + c) := by
    simp_rw [himg]
    ext y
    simp only [mem_iUnion, Fin.exists_fin_two, Fin.isValue, ↓reduceIte, one_ne_zero, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by linarith, h2⟩
      · exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      rcases le_total v y with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h1, h⟩
  refine ⟨fun i t => (if i = 0 then c else -c) * t + v, fun i => ⟨by simp,
    isSmoothArcOn_affine (by split_ifs <;> linarith) (uniqueDiffOn_Icc zero_lt_one)⟩, ?_, ?_, ?_⟩
  · intro i j hij
    rw [himg, himg]
    have key : Icc v (v + c) ∩ Icc (v - c) v = {v} := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, -⟩, -, h2⟩
        exact le_antisymm h2 h1
      · rintro rfl
        exact ⟨⟨le_rfl, by linarith⟩, by linarith, le_rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using key
    · simpa [inter_comm] using key
    · exact absurd rfl hij
  · rw [hunion, insert_eq_of_mem (show v ∈ Icc (v - c) (v + c) from ⟨by linarith, by linarith⟩)]
    exact hnhds
  · rw [hunion]
    exact hsub

/-- A segment from `a` to `b` has a star of one arc at `a`, off every set which misses a short
piece of the segment after `a`. -/
theorem hasStarAt_Icc_left {a b d : ℝ} (hd : 0 < d) (hdb : a + d < b) {V : Set ℝ}
    (hV : Disjoint (Ioc a (a + d)) V) : HasStarAt 𝓘(ℝ, ℝ) (Icc a b) V a 1 := by
  have himg : (fun t : ℝ => d * t + a) '' Icc 0 1 = Icc a (a + d) := by
    rw [image_affine_Icc' hd]
    congr 1 <;> ring
  refine hasStarAt_one_affine hd.ne' ?_ ?_
  · rw [himg]
    refine mem_nhdsWithin.2 ⟨Iio (a + d), isOpen_Iio, by simp only [mem_Iio]; linarith, ?_⟩
    exact fun y hy => ⟨hy.2.1, hy.1.le⟩
  · rw [himg]
    rintro y ⟨⟨h1, h2⟩, hy⟩
    have hya : a < y := lt_of_le_of_ne h1 (Ne.symm hy)
    exact ⟨⟨h1, by linarith⟩, fun h => Set.disjoint_left.1 hV ⟨hya, h2⟩ h⟩

/-- A segment from `a` to `b` has a star of one arc at `b`, off every set which misses a short
piece of the segment before `b`. -/
theorem hasStarAt_Icc_right {a b d : ℝ} (hd : 0 < d) (hda : a < b - d) {V : Set ℝ}
    (hV : Disjoint (Ico (b - d) b) V) : HasStarAt 𝓘(ℝ, ℝ) (Icc a b) V b 1 := by
  have hc : -d < 0 := by linarith
  have himg : (fun t : ℝ => -d * t + b) '' Icc 0 1 = Icc (b - d) b := by
    rw [image_affine_Icc_of_neg hc]
    congr 1
    ring
  refine hasStarAt_one_affine hc.ne ?_ ?_
  · rw [himg]
    refine mem_nhdsWithin.2 ⟨Ioi (b - d), isOpen_Ioi, by simp only [mem_Ioi]; linarith, ?_⟩
    exact fun y hy => ⟨hy.1.le, hy.2.2⟩
  · rw [himg]
    rintro y ⟨⟨h1, h2⟩, hy⟩
    have hyb : y < b := lt_of_le_of_ne h2 hy
    exact ⟨⟨by linarith, h2⟩, fun h => Set.disjoint_left.1 hV ⟨h1, hyb⟩ h⟩

/-- The segment from `a` to `b` has a star of one arc at `a`, off its ends. -/
theorem hasStarAt_segment_left {a b : ℝ} (hab : a < b) :
    HasStarAt 𝓘(ℝ, ℝ) (Icc a b) {a, b} a 1 := by
  refine hasStarAt_Icc_left (d := (b - a) / 2) (by linarith) (by linarith)
    (Set.disjoint_left.2 ?_)
  rintro y ⟨h1, h2⟩ (rfl | rfl) <;> linarith

/-- The segment from `a` to `b` has a star of one arc at `b`, off its ends. -/
theorem hasStarAt_segment_right {a b : ℝ} (hab : a < b) :
    HasStarAt 𝓘(ℝ, ℝ) (Icc a b) {a, b} b 1 := by
  refine hasStarAt_Icc_right (d := (b - a) / 2) (by linarith) (by linarith)
    (Set.disjoint_left.2 ?_)
  rintro y ⟨h1, h2⟩ (rfl | rfl) <;> linarith

/-- The segment from `a` to `b` without its ends is a smooth curve near each of its points. -/
theorem isCurveAt_segment {a b x : ℝ} (hx : x ∈ Icc a b \ {a, b}) :
    IsCurveAt 𝓘(ℝ, ℝ) (Icc a b \ {a, b}) x (Ioo (-1) 1) := by
  have hxa : a < x := lt_of_le_of_ne hx.1.1 fun h => hx.2 (Or.inl h.symm)
  have hxb : x < b := lt_of_le_of_ne hx.1.2 fun h => hx.2 (Or.inr h)
  refine isCurveAt_of_Ioo_subset (c := min (x - a) (b - x)) (lt_min (by linarith) (by linarith))
    fun y hy => ?_
  have h1 : a < y := by linarith [hy.1, min_le_left (x - a) (b - x)]
  have h2 : y < b := by linarith [hy.2, min_le_right (x - a) (b - x)]
  exact ⟨⟨h1.le, h2.le⟩, fun h => by rcases h with rfl | rfl <;> linarith⟩

end RealLine

end Manifold

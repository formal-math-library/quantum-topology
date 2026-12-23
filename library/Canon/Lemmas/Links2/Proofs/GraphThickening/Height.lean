import Canon.Lemmas.Links2.GraphThickening.Region

/-!
# The height of a thickened graph

A regular neighbourhood of a finite graph, given by its handles, is the sublevel set of a height. On
a tube the height is the radius, the distance from the axis. In a 0-handle it grows linearly along
every radius, from zero at the centre to the value on the boundary sphere, which is the radius on
the end discs of the tubes and one elsewhere. Outside of the neighbourhood the height is one.

## Main definitions and statements

* `Published2.Links.GraphThickening.region`: the handles without their free boundary.
* `Published2.Links.GraphThickening.height`: the height.
* `Published2.Links.GraphThickening.continuous_height`: it is continuous.
* `Published2.Links.GraphThickening.height_lt_one_iff`: it is less than one exactly on the region.
* `Published2.Links.GraphThickening.height_eq_zero_iff`: it is zero exactly on the graph.
-/

noncomputable section

open Metric Set Topology Function

namespace Published2.Links.GraphThickening

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X]

section Handles

variable {T : Published2.GraphThickening n V E X}

/-- The 0-handles are pairwise disjoint and embedded. -/
theorem ball_inj {v w : V} {y z : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (h : T.ball v y = T.ball w z) : v = w ∧ y = z := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj (T.isEmbedding_ball.injective (a₁ := ⟨v, y⟩) (a₂ := ⟨w, z⟩) h)
  exact ⟨rfl, eq_of_heq h'⟩

/-- The tubes are pairwise disjoint and embedded. -/
theorem tube_inj {e f : E} {p r : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval}
    (h : T.tube e p = T.tube f r) : e = f ∧ p = r := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj (T.isEmbedding_tube.injective (a₁ := ⟨e, p⟩) (a₂ := ⟨f, r⟩) h)
  exact ⟨rfl, eq_of_heq h'⟩

/-- A tube meets the 0-handles in its two end discs, which lie on the boundary spheres of the
0-handles at the ends of its edge. -/
theorem tube_eq_ball {e : E} {p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval}
    {v : V} {y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (h : T.tube e p = T.ball v y) :
    ‖y.1‖ = 1 ∧ ∃ b : Bool, p.2 = (if b then 1 else 0) ∧ T.ends e b = v := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, p.2 = if b then 1 else 0 := by
    rcases T.eq_zero_or_eq_one_of_tube_eq_ball e p v y h with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨y', hy', h'⟩ := T.tube_end_mem e b p.1
  rw [← hb] at h'
  obtain ⟨rfl, rfl⟩ := ball_inj (h'.trans h)
  exact ⟨hy', b, hb, rfl⟩

end Handles

variable (T : Published2.GraphThickening n V E X)

/-- The handles without their free boundary. -/
def region : Set X :=
  (⋃ v, T.ball v '' {y | ‖y.1‖ < 1}) ∪ ⋃ e, T.tube e '' {p | ‖p.1.1‖ < 1}

/-- A point of a tube lies in the region exactly when its distance from the axis is less than
one. -/
theorem tube_mem_region {e : E} {p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval} :
    T.tube e p ∈ region T ↔ ‖p.1.1‖ < 1 := by
  refine ⟨?_, fun h => Or.inr (mem_iUnion.2 ⟨e, p, h, rfl⟩)⟩
  rintro (h | h)
  · obtain ⟨v, y, hy, h⟩ := mem_iUnion.1 h
    exact absurd (tube_eq_ball h.symm).1 (ne_of_lt hy)
  · obtain ⟨f, r, hr, h⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := tube_inj h
    exact hr

/-- The interior of a 0-handle lies in the region. -/
theorem ball_mem_region {v : V} {y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (h : ‖y.1‖ < 1) : T.ball v y ∈ region T :=
  Or.inl (mem_iUnion.2 ⟨v, y, h, rfl⟩)

/-- A point of the region that lies on no tube lies in the interior of a 0-handle. -/
theorem exists_of_mem_region {x : X} (hx : x ∈ region T) (h : ∀ e p, T.tube e p ≠ x) :
    ∃ v y, ‖y.1‖ < 1 ∧ T.ball v y = x := by
  rcases hx with hx | hx
  · obtain ⟨v, y, hy, hx⟩ := mem_iUnion.1 hx
    exact ⟨v, y, hy, hx⟩
  · obtain ⟨e, p, -, hx⟩ := mem_iUnion.1 hx
    exact absurd hx (h e p)

/-! ### The distance from the axes -/

/-- The distance of a point of a tube from the axis, and one outside of the tubes. -/
def radius : X → ℝ :=
  extend (fun z : Σ _ : E, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval =>
    T.tube z.1 z.2) (fun z => ‖z.2.1.1‖) 1

theorem radius_tube (e : E) (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval) :
    radius T (T.tube e p) = ‖p.1.1‖ :=
  T.isEmbedding_tube.injective.extend_apply _ _ ⟨e, p⟩

theorem radius_of_forall_ne {x : X} (h : ∀ e p, T.tube e p ≠ x) : radius T x = 1 :=
  extend_apply' _ _ _ fun ⟨z, hz⟩ => h z.1 z.2 hz

theorem radius_mem_Icc (x : X) : radius T x ∈ Icc 0 1 := by
  by_cases h : ∃ e p, T.tube e p = x
  · obtain ⟨e, p, rfl⟩ := h
    rw [radius_tube]
    exact ⟨norm_nonneg _, mem_closedBall_zero_iff.1 p.1.2⟩
  · push Not at h
    rw [radius_of_forall_ne T h]
    exact ⟨zero_le_one, le_rfl⟩

/-- The radius is one on the free boundary and outside of the region. -/
theorem radius_of_notMem_region {x : X} (hx : x ∉ region T) : radius T x = 1 := by
  by_cases h : ∃ e p, T.tube e p = x
  · obtain ⟨e, p, rfl⟩ := h
    rw [radius_tube]
    exact le_antisymm (mem_closedBall_zero_iff.1 p.1.2) (not_lt.1 (mt (tube_mem_region T).2 hx))
  · push Not at h
    exact radius_of_forall_ne T h

theorem isEmbedding_ball (v : V) : IsEmbedding (T.ball v) :=
  T.isEmbedding_ball.comp .sigmaMk

theorem isEmbedding_tube (e : E) : IsEmbedding (T.tube e) :=
  T.isEmbedding_tube.comp .sigmaMk

/-- The region lies in the regular neighbourhood. -/
theorem region_subset_body : region T ⊆ T.body :=
  union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
    (iUnion_mono fun _ => image_subset_range _ _)

/-! ### The height -/

/-- The point of the boundary sphere of the unit ball on the radius of a point other than the
centre. -/
def toSphere (y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨‖y.1‖⁻¹ • y.1, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one⟩

theorem norm_toSphere {y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y.1 ≠ 0) :
    ‖(toSphere y).1‖ = 1 := by
  rw [toSphere, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

theorem toSphere_of_norm_eq_one {y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hy : ‖y.1‖ = 1) : toSphere y = y :=
  Subtype.ext (by simp [toSphere, hy])

/-- The height: the distance from the axis in a tube, and in a 0-handle the function that grows
linearly from zero at the centre to the radius on the boundary sphere. -/
def height : X → ℝ :=
  extend (fun z : Σ _ : V, closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => T.ball z.1 z.2)
    (fun z => ‖z.2.1‖ * radius T (T.ball z.1 (toSphere z.2))) (radius T)

theorem height_ball (v : V) (y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    height T (T.ball v y) = ‖y.1‖ * radius T (T.ball v (toSphere y)) :=
  T.isEmbedding_ball.injective.extend_apply _ _ ⟨v, y⟩

theorem height_of_forall_ne {x : X} (h : ∀ v y, T.ball v y ≠ x) : height T x = radius T x :=
  extend_apply' _ _ _ fun ⟨z, hz⟩ => h z.1 z.2 hz

theorem height_tube (e : E) (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval) :
    height T (T.tube e p) = ‖p.1.1‖ := by
  rw [← radius_tube T e p]
  by_cases h : ∃ v y, T.ball v y = T.tube e p
  · obtain ⟨v, y, h⟩ := h
    have hy := (tube_eq_ball h.symm).1
    rw [← h, height_ball, toSphere_of_norm_eq_one hy, hy, one_mul]
  · push Not at h
    exact height_of_forall_ne T h

theorem height_mem_Icc (x : X) : height T x ∈ Icc 0 1 := by
  by_cases h : ∃ v y, T.ball v y = x
  · obtain ⟨v, y, rfl⟩ := h
    have h := radius_mem_Icc T (T.ball v (toSphere y))
    rw [height_ball]
    exact ⟨mul_nonneg (norm_nonneg _) h.1, mul_le_one₀ (mem_closedBall_zero_iff.1 y.2) h.1 h.2⟩
  · push Not at h
    rw [height_of_forall_ne T h]
    exact radius_mem_Icc T x

/-- **The height is less than one exactly on the region.** -/
theorem height_lt_one_iff {x : X} : height T x < 1 ↔ x ∈ region T := by
  constructor
  · intro h
    by_contra hx
    refine h.ne ?_
    by_cases h : ∃ v y, T.ball v y = x
    · obtain ⟨v, y, rfl⟩ := h
      have hy : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 y.2)
        (not_lt.1 (mt (ball_mem_region T) hx))
      rw [height_ball, toSphere_of_norm_eq_one hy, hy, one_mul, radius_of_notMem_region T hx]
    · push Not at h
      rw [height_of_forall_ne T h, radius_of_notMem_region T hx]
  · rintro (hx | hx)
    · obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.1 hx
      rw [height_ball]
      exact (mul_le_of_le_one_right (norm_nonneg _) (radius_mem_Icc T _).2).trans_lt hy
    · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hx
      rwa [height_tube]

/-- A function is continuous on the range of an embedding if its composite with the embedding is
continuous. -/
theorem continuousOn_range {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → X}
    (hf : IsEmbedding f) {g : X → Z} (h : Continuous (g ∘ f)) : ContinuousOn g (range f) := by
  rwa [← image_univ, hf.isInducing.continuousOn_image_iff, continuousOn_univ]

/-- The distance from the axis is continuous on a tube. -/
theorem continuous_norm_fst : Continuous
    fun p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval => ‖p.1.1‖ := by
  fun_prop

theorem isClosed_range_ball [T2Space X] (v : V) : IsClosed (range (T.ball v)) :=
  (isCompact_range (isEmbedding_ball T v).continuous).isClosed

theorem isClosed_range_tube [T2Space X] (e : E) : IsClosed (range (T.tube e)) :=
  (isCompact_range (isEmbedding_tube T e).continuous).isClosed

/-- The radius is continuous outside of the interiors of the 0-handles. -/
theorem continuousOn_radius [T2Space X] :
    ContinuousOn (radius T) ((region T)ᶜ ∪ ⋃ e, range (T.tube e)) := by
  have := T.finite_edges
  refine ContinuousOn.union_of_isClosed ?_ ((locallyFinite_of_finite _).continuousOn_iUnion
    (isClosed_range_tube T) fun e => ?_) T.isOpen_region.isClosed_compl
    (isClosed_iUnion_of_finite (isClosed_range_tube T))
  · exact continuousOn_const.congr fun x hx => radius_of_notMem_region T hx
  · exact continuousOn_range (isEmbedding_tube T e)
      (continuous_norm_fst.congr fun p => (radius_tube T e p).symm)

/-- The radius is continuous on the boundary sphere of a 0-handle. -/
theorem continuousOn_radius_ball [T2Space X] (v : V) :
    ContinuousOn (fun y => radius T (T.ball v y)) {y | ‖y.1‖ = 1} := by
  refine (continuousOn_radius T).comp (isEmbedding_ball T v).continuous.continuousOn fun y hy => ?_
  by_cases h : ∃ e p, T.tube e p = T.ball v y
  · obtain ⟨e, h⟩ := h
    exact Or.inr (mem_iUnion.2 ⟨e, h⟩)
  · push Not at h
    refine Or.inl fun h' => ?_
    obtain ⟨w, z, hz, h'⟩ := exists_of_mem_region T h' h
    obtain ⟨rfl, rfl⟩ := ball_inj h'
    exact hz.ne hy

theorem continuousOn_toSphere :
    ContinuousOn (toSphere (n := n)) {y | y.1 ≠ 0} := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact (continuous_subtype_val.norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 hy).smul
    continuous_subtype_val.continuousOn

/-- The height is continuous on every 0-handle. -/
theorem continuous_height_ball [T2Space X] (v : V) : Continuous fun y => height T (T.ball v y) := by
  simp only [height_ball]
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y.1 = 0
  · have h : Filter.Tendsto (fun y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => ‖y.1‖)
        (𝓝 y) (𝓝 0) := by
      have := continuous_subtype_val.norm.tendsto y
      rwa [hy, norm_zero] at this
    rw [ContinuousAt, hy, norm_zero, zero_mul]
    exact squeeze_zero (fun y => mul_nonneg (norm_nonneg _) (radius_mem_Icc T _).1)
      (fun y => mul_le_of_le_one_right (norm_nonneg _) (radius_mem_Icc T _).2) h
  · refine continuous_subtype_val.norm.continuousAt.mul (ContinuousOn.continuousAt
      ((continuousOn_radius_ball T v).comp continuousOn_toSphere fun y hy => norm_toSphere hy)
      (IsOpen.mem_nhds (isOpen_ne_fun continuous_subtype_val continuous_const) hy))

/-- **The height is continuous.** -/
theorem continuous_height [T2Space X] : Continuous (height T) := by
  have := T.finite_edges
  have := T.finite_vertices
  have hb := isClosed_iUnion_of_finite (isClosed_range_ball T)
  have ht := isClosed_iUnion_of_finite (isClosed_range_tube T)
  rw [← continuousOn_univ, ← compl_subset_iff_union.1
    ((compl_compl (region T)).trans_subset (region_subset_body T)), Published2.GraphThickening.body]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed
    ((locallyFinite_of_finite _).continuousOn_iUnion (isClosed_range_ball T) fun v => ?_)
    ((locallyFinite_of_finite _).continuousOn_iUnion (isClosed_range_tube T) fun e => ?_) hb ht)
    T.isOpen_region.isClosed_compl (hb.union ht)
  · exact (continuousOn_const (c := (1 : ℝ))).congr fun x hx =>
      le_antisymm (height_mem_Icc T x).2 (not_lt.1 (mt (height_lt_one_iff T).1 hx))
  · exact continuousOn_range (isEmbedding_ball T v) (continuous_height_ball T v)
  · exact continuousOn_range (isEmbedding_tube T e)
      (continuous_norm_fst.congr fun p => (height_tube T e p).symm)

/-- **The height is zero exactly on the graph.** -/
theorem height_eq_zero_iff {x : X} : height T x = 0 ↔ x ∈ T.core := by
  constructor
  · intro h
    by_cases hx : ∃ v y, T.ball v y = x
    · obtain ⟨v, y, rfl⟩ := hx
      by_cases hy : y.1 = 0
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨v, y, hy, rfl⟩))
      rw [height_ball, mul_eq_zero, norm_eq_zero, or_iff_right hy] at h
      by_cases ht : ∃ e p, T.tube e p = T.ball v (toSphere y)
      · obtain ⟨e, p, ht⟩ := ht
        rw [← ht, radius_tube, norm_eq_zero] at h
        obtain ⟨-, b, hb, rfl⟩ := tube_eq_ball ht
        refine Or.inr (mem_iUnion₂.2 ⟨e, b, y, ⟨p.1, toSphere y, h, hb ▸ ht, ?_⟩, rfl⟩)
        rw [segment_eq_image]
        exact ⟨‖y.1‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 y.2⟩, by
          simp [toSphere, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy)]⟩
      · push Not at ht
        rw [radius_of_forall_ne T ht] at h
        exact absurd h one_ne_zero
    · push Not at hx
      rw [height_of_forall_ne T hx] at h
      by_cases ht : ∃ e p, T.tube e p = x
      · obtain ⟨e, p, rfl⟩ := ht
        rw [radius_tube, norm_eq_zero] at h
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨e, p, h, rfl⟩))
      · push Not at ht
        rw [radius_of_forall_ne T ht] at h
        exact absurd h one_ne_zero
  · rintro ((hx | hx) | hx)
    · obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.1 hx
      rw [height_ball, hy, norm_zero, zero_mul]
    · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hx
      rw [height_tube, hp, norm_zero]
    · obtain ⟨e, b, z, ⟨x, y, h0, hy, hz⟩, rfl⟩ := mem_iUnion₂.1 hx
      rw [segment_eq_image] at hz
      obtain ⟨s, hs, hz⟩ := hz
      have hz : z.1 = s • y.1 := by simpa using hz.symm
      have hy1 := (tube_eq_ball hy).1
      rw [height_ball]
      rcases hs.1.eq_or_lt with rfl | hs
      · rw [hz, zero_smul, norm_zero, zero_mul]
      · have : toSphere z = y := Subtype.ext (by
          simp [toSphere, hz, norm_smul, hy1, abs_of_pos hs, smul_smul, inv_mul_cancel₀ hs.ne'])
        rw [this, ← hy, radius_tube, h0, norm_zero, mul_zero]

end Published2.Links.GraphThickening

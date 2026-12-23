/-
Balls with collars round the vertices of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.BallComplement
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollarUnion
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.HalfBalls

/-!
# Balls with collars

Disjoint open balls in a space are continued by collars.  Each ball with a closed part of its collar
is compact, and the complement of all these sets is connected.  This is used for the balls round the
vertices of a three-orbifold.

## Main definitions

* `FurtherProofs.Orbifold.AreCollared D w c`: the balls `D` with the collars `w`.
* `FurtherProofs.Orbifold.collarPart`: the collars round the vertices.

## Main results

* `FurtherProofs.Orbifold.AreCollared.isConnected_compl`: the complement is connected.
* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.areCollared`: the balls round the
  vertices.
* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.union_target_eq`: with their collars
  they are larger balls.
-/

open scoped Manifold ContDiff
open Set Function Metric

noncomputable section

namespace FurtherProofs.Orbifold

section Space

variable {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- The disjoint open sets `D k` are continued by the collars `w k`.  The part of the collar with
`0 < c k * t` lies in `D k`. -/
structure AreCollared (D : ι → Set X) (w : ι → OpenPartialHomeomorph (ℝ × Z) X) (c : ι → ℝ) :
    Prop where
  source_eq (k : ι) : (w k).source = univ
  isOpen (k : ι) : IsOpen (D k)
  mul_self (k : ι) : c k * c k = 1
  mem_iff (k : ι) (p : ℝ × Z) : w k p ∈ D k ↔ 0 < c k * p.1
  isCompact (k : ι) : IsCompact (D k ∪ w k '' {p | p.1 = 0})
  disjoint : Pairwise (Disjoint on fun k => D k ∪ (w k).target)

namespace AreCollared

variable {D : ι → Set X} {w : ι → OpenPartialHomeomorph (ℝ × Z) X} {c : ι → ℝ}
  (h : AreCollared D w c)
include h

theorem mem_source (k : ι) (p : ℝ × Z) : p ∈ (w k).source :=
  h.source_eq k ▸ mem_univ p

theorem image_subset_target (k : ι) (s : Set (ℝ × Z)) : w k '' s ⊆ (w k).target :=
  image_subset_iff.2 fun p _ => (w k).map_source (h.mem_source k p)

theorem isOpen_union (k : ι) {s : Set (ℝ × Z)} (hs : IsOpen s) : IsOpen (D k ∪ w k '' s) :=
  (h.isOpen k).union ((w k).isOpen_image_of_subset_source hs fun p _ => h.mem_source k p)

/-- The points of the collars in parts of the balls with collars. -/
theorem mem_iUnion_iff {a : ℝ} (ha : a ≤ 0) {k : ι} {p : ℝ × Z} :
    w k p ∈ ⋃ l, D l ∪ w l '' {p | a ≤ c l * p.1} ↔ a ≤ c k * p.1 := by
  refine ⟨fun h' => ?_, fun hp => mem_iUnion_of_mem k (.inr ⟨p, hp, rfl⟩)⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 h'
  obtain rfl : k = l := h.disjoint.eq (not_disjoint_iff.2 ⟨w k p,
    .inr ((w k).map_source (h.mem_source k p)),
    hl.imp_right fun h1 => h.image_subset_target l _ h1⟩)
  rcases hl with h1 | ⟨p', hp', h1⟩
  · exact ha.trans ((h.mem_iff k p).1 h1).le
  · rwa [(w k).injOn (h.mem_source k p') (h.mem_source k p) h1] at hp'

/-- The balls with closed parts of their collars. -/
theorem isCompact_union [CompactSpace Z] (k : ι) {a : ℝ} (ha : a ≤ 0) :
    IsCompact (D k ∪ w k '' {p | a ≤ c k * p.1}) := by
  have h1 (k) (t : ℝ) : c k * (c k * t) = t := by rw [← mul_assoc, h.mul_self, one_mul]
  have h2 : IsCompact (w k '' (((c k * ·) '' Icc a 0) ×ˢ univ)) :=
    ((isCompact_Icc.image (continuous_const_mul (c k))).prod isCompact_univ).image_of_continuousOn
      ((w k).continuousOn.mono fun p _ => h.mem_source k p)
  convert (h.isCompact k).union h2 using 1
  refine subset_antisymm (union_subset (subset_union_left.trans subset_union_left) ?_)
    (union_subset (union_subset_union_right _ (image_mono fun p hp => ?_)) ?_)
  · rintro _ ⟨p, hp, rfl⟩
    obtain hp' | hp' := lt_or_ge 0 (c k * p.1)
    · exact .inl (.inl ((h.mem_iff k p).2 hp'))
    · exact .inr ⟨p, ⟨⟨c k * p.1, ⟨hp, hp'⟩, h1 k p.1⟩, mem_univ _⟩, rfl⟩
  · exact ha.trans_eq (by rw [show p.1 = 0 from hp, mul_zero])
  · rintro _ ⟨p, ⟨⟨t, ht, hp⟩, -⟩, rfl⟩
    exact .inr ⟨p, ht.1.trans_eq (by rw [← hp]; exact (h1 k t).symm), rfl⟩

variable [T2Space X] [Finite ι] [CompactSpace Z] {a : ℝ}

theorem isClosed_iUnion (ha : a ≤ 0) : IsClosed (⋃ k, D k ∪ w k '' {p | a ≤ c k * p.1}) :=
  isClosed_iUnion_of_finite fun k => (h.isCompact_union k ha).isClosed

omit [T2Space X] [Finite ι] [CompactSpace Z] in
theorem closure_compl_subset : closure (⋃ k, D k ∪ w k '' {p | a ≤ c k * p.1})ᶜ ⊆
    (⋃ k, D k ∪ w k '' {p | a < c k * p.1})ᶜ := by
  refine closure_minimal (compl_subset_compl.2 (iUnion_mono fun k =>
    union_subset_union_right _ (image_mono fun p (hp : a < c k * p.1) => hp.le)))
      (isOpen_iUnion fun k => h.isOpen_union k ?_).isClosed_compl
  exact isOpen_lt continuous_const (continuous_const.mul continuous_fst)

/-- **The complement** of the balls and parts of their collars is connected. -/
theorem isConnected_compl [ConnectedSpace X] [ConnectedSpace Z] (ha : a ≤ 0) :
    IsConnected (⋃ k, D k ∪ w k '' {p | a ≤ c k * p.1})ᶜ := by
  refine isConnected_compl_iUnion (W := fun k => D k ∪ (w k).target) (h.isClosed_iUnion ha)
    (fun k => (h.isOpen k).union (w k).open_target)
    (fun k => union_subset_union_right _ (h.image_subset_target k _)) h.disjoint fun k => ?_
  have h0 : c k ≠ 0 := left_ne_zero_of_mul_eq_one (h.mul_self k)
  have h1 : IsConnected {t : ℝ | c k * t < a} :=
    ⟨⟨(a - 1) / c k, by simp [mul_div_cancel₀ _ h0]⟩,
      (convex_halfSpace_lt (IsLinearMap.isLinearMap_smul (c k)) a).isPreconnected⟩
  convert (h1.prod isConnected_univ).image _ ((w k).continuousOn.mono fun p _ =>
    h.mem_source k p) using 1
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hy | hy, hy'⟩
    · exact absurd (.inl hy) hy'
    · rw [← (w k).image_source_eq_target] at hy
      obtain ⟨p, -, rfl⟩ := hy
      have hp : c k * p.1 < a := not_le.1 fun hp => hy' (.inr ⟨p, hp, rfl⟩)
      exact ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp : c k * p.1 < a := hp.1
    refine ⟨.inr ((w k).map_source (h.mem_source k p)), ?_⟩
    rintro (h2 | ⟨q, hq, h2⟩)
    · exact ((h.mem_iff k p).1 h2).not_gt (hp.trans_le ha)
    · obtain rfl := (w k).injOn (h.mem_source k q) (h.mem_source k p) h2
      exact hp.not_ge hq

end AreCollared

end Space

variable {ι Z : Type*} [TopologicalSpace Z] [Nonempty Z]

/-- The part of the collar `u k.1` over the component `k.2`. -/
def collarPart {X : Type*} [TopologicalSpace X]
    (u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Z) X) (k : Bool × ι) :
    OpenPartialHomeomorph (ℝ × Z) X :=
  ((OpenPartialHomeomorph.refl ℝ).prod (summand (fun _ => Z) k.2)).trans (u k.1)

namespace QuaternionBundle.AreVertexCollars

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
    (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Z) X} {r : ℝ → ℝ}
  (h : F.AreVertexCollars φ R u r)
include h

/-- The smaller balls and the collars lie in the given balls. -/
theorem union_target_subset (k : Bool × ι) :
    (fun z => (proj (φ k z) : X)) '' ball 0 (R k / 2) ∪ (collarPart u k).target ⊆
      (fun z => (proj (φ k z) : X)) '' ball 0 (R k) := by
  have h1 := (h.isVertexChart k).pos
  refine union_subset (image_mono (ball_subset_ball (half_le_self h1.le))) ?_
  rw [← OpenPartialHomeomorph.image_source_eq_target]
  rintro _ ⟨p, -, rfl⟩
  obtain ⟨z, hz, hp⟩ := (h.range_eq k.1 k.2 p.1).subset ⟨p.2, rfl⟩
  exact ⟨z, mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz).trans_lt
    (mul_lt_of_lt_one_right h1 (h.mem_Ioo _).2)), hp⟩

/-- **The balls round the vertices** have collars. -/
theorem areCollared (hu : Join.IsPair u) :
    AreCollared (fun k => (fun z => (proj (φ k z) : X)) '' ball 0 (R k / 2)) (collarPart u)
      fun k => cond k.1 1 (-1) where
  source_eq k := by
    ext p
    simp [collarPart, hu.source_eq, summand]
  isOpen k := (h.isVertexChart k).isOpen_image isOpen_ball
    (ball_subset_ball (half_le_self (h.isVertexChart k).pos.le))
  mul_self k := by rcases k with ⟨_ | _, _⟩ <;> norm_num
  mem_iff k p := (h.mem_image_iff k.1 k.1 k.2 p.1 ⟨k.2, p.2⟩).trans (by
    rcases k with ⟨_ | _, _⟩ <;> simp)
  isCompact k := by
    have h1 := (h.isVertexChart k).pos
    have h2 := h.range_eq k.1 k.2 0
    rw [show r (cond k.1 (-0) 0) = 1 / 2 by cases k.1 <;> simp [h.apply_zero], mul_one_div] at h2
    convert (isCompact_closedBall _ _).image_of_continuousOn ((h.isVertexChart k).continuousOn.mono
      (closedBall_subset_ball (half_lt_self h1))) using 1
    rw [← ball_union_sphere, image_union, ← h2]
    refine congrArg _ (subset_antisymm ?_ ?_)
    · rintro _ ⟨⟨_, s⟩, rfl : _ = _, rfl⟩
      exact ⟨s, rfl⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨(0, s), rfl, rfl⟩
  disjoint := h.disjoint.mono fun k l hkl =>
    hkl.mono (h.union_target_subset k) (h.union_target_subset l)

omit [Nonempty Z] in
/-- The radii of the spheres have a supremum, which is not one of them. -/
theorem lt_iSup (t : ℝ) : r t < ⨆ t, r t :=
  (h.strictMono (lt_add_one t)).trans_le
    (le_ciSup ⟨1, forall_mem_range.2 fun t => (h.mem_Ioo t).2.le⟩ (t + 1))

/-- Points of a larger ball outside a sphere of a collar lie in the collar. -/
theorem exists_collarPart_eq (hr : Continuous r) (k : Bool × ι) {t₀ : ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hz : R k * r t₀ < ‖z‖) (hz' : ‖z‖ < R k * ⨆ t, r t) :
    ∃ p : ℝ × Z, cond k.1 1 (-1) * p.1 < -t₀ ∧ collarPart u k p = proj (φ k z) := by
  have hR := (h.isVertexChart k).pos
  rw [← lt_div_iff₀' hR] at hz
  rw [← div_lt_iff₀' hR] at hz'
  obtain ⟨t₁, ht₁⟩ := exists_lt_of_lt_ciSup hz'
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (h.strictMono.lt_iff_lt.1 (hz.trans ht₁)).le
    hr.continuousOn ⟨hz.le, ht₁.le⟩
  have ht₀ : t₀ < t := h.strictMono.lt_iff_lt.1 (ht ▸ hz)
  rw [eq_div_iff hR.ne', mul_comm] at ht
  obtain ⟨b, m⟩ := k
  obtain ⟨s, hs⟩ := (h.range_eq b m (cond b (-t) t)).superset ⟨z, mem_sphere_zero_iff_norm.2
    (by rw [← ht]; cases b <;> simp), rfl⟩
  exact ⟨(cond b (-t) t, s), by cases b <;> simpa, hs⟩

/-- **The collars** continue the smaller balls to larger ones. -/
theorem union_target_eq (hr : Continuous r) (hu : Join.IsPair u) (k : Bool × ι) :
    (fun z => (proj (φ k z) : X)) '' ball 0 (R k / 2) ∪ (collarPart u k).target =
      (fun z => (proj (φ k z) : X)) '' ball 0 (R k * ⨆ t, r t) := by
  have hR := (h.isVertexChart k).pos
  refine subset_antisymm (union_subset (image_mono (ball_subset_ball ?_)) ?_) ?_
  · rw [div_eq_mul_one_div, ← h.apply_zero]
    exact mul_le_mul_of_nonneg_left (h.lt_iSup 0).le hR.le
  · rw [← OpenPartialHomeomorph.image_source_eq_target]
    rintro _ ⟨p, -, rfl⟩
    obtain ⟨z, hz, hp⟩ := (h.range_eq k.1 k.2 p.1).subset ⟨p.2, rfl⟩
    exact ⟨z, mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz).trans_lt
      (mul_lt_mul_of_pos_left (h.lt_iSup _) hR)), hp⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases lt_or_ge ‖z‖ (R k / 2) with h1 | h1
    · exact .inl ⟨z, mem_ball_zero_iff.2 h1, rfl⟩
    · obtain ⟨p, -, hp⟩ := h.exists_collarPart_eq hr k (t₀ := -1) (lt_of_lt_of_le
        (by rw [div_eq_mul_one_div, ← h.apply_zero]
            exact mul_lt_mul_of_pos_left (h.strictMono (by norm_num)) hR) h1)
        (mem_ball_zero_iff.1 hz)
      refine .inr ?_
      beta_reduce
      rw [← hp]
      exact (collarPart u k).map_source ((h.areCollared hu).mem_source k p)

end QuaternionBundle.AreVertexCollars

end FurtherProofs.Orbifold

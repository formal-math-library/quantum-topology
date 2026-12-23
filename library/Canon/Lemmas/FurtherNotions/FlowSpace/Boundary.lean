/-
The boundary of a hyperbolic group in a compact metric space.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Compactification
import Canon.Lemmas.FurtherNotions.FlowSpace.Count
import Mathlib.Algebra.Group.Action.Sum

/-!
# Two copies of a hyperbolic group with a common boundary

A hyperbolic group has two equivariant maps to a compact metric space, such that the images of two
elements are close exactly if the Gromov product of the elements is large.  The two images have the
same limit points; they are the boundary.  With two copies no exception is needed for the product
of an element with itself.

## Main definitions

* `FurtherNotions.FlowSpace.IsHyperbolicMetric`: the properties of a word metric that are used.
* `FurtherNotions.FlowSpace.IsTwinCompactification`
* `FurtherNotions.FlowSpace.boundary`, `FurtherNotions.FlowSpace.lines`: the common limit points, and the
  pairs of different ones.

## Main results

* `FurtherNotions.FlowSpace.IsHyperbolicMetric.exists_twinCompactification`
* `FurtherNotions.FlowSpace.IsTwinCompactification.exists_cutoff`: weights that are continuous on the
  compactification.
-/

open Set Filter Topology
open Metric.FourPoint

universe u

namespace FurtherNotions.FlowSpace

/-- A left invariant metric on a group, with the four-point condition, finite balls and discrete
segments. -/
structure IsHyperbolicMetric (G : Type*) [Group G] [PseudoMetricSpace G] (δ : ℝ) : Prop where
  dist_mul (g x y : G) : dist (g * x) (g * y) = dist x y
  fourPoint (x y z w : G) :
    dist x z + dist y w ≤ max (dist x y + dist z w) (dist x w + dist y z) + δ
  finite (r : ℝ) : {g : G | dist 1 g ≤ r}.Finite
  exists_segment (g g' : G) : ∃ (n : ℕ) (c : ℕ → G), c 0 = g ∧ c n = g' ∧
    ∀ i ≤ n, ∀ j ≤ n, dist (c i) (c j) = |(i : ℝ) - j|

/-- Two equivariant maps to a compact metric space such that the images of two elements are close
exactly if the product of the elements is large. -/
structure IsTwinCompactification {G Z : Type*} [Group G] [PseudoMetricSpace G] [MetricSpace Z]
    [MulAction G Z] (ι κ : G → Z) : Prop where
  left_mul (g h : G) : ι (g * h) = g • ι h
  right_mul (g h : G) : κ (g * h) = g • κ h
  le_product (r : ℝ) : ∃ ε > 0, ∀ g h, dist (ι g) (κ h) < ε → r ≤ product 1 g h
  dist_lt (ε : ℝ) : 0 < ε → ∃ r, ∀ g h, r ≤ product 1 g h → dist (ι g) (κ h) < ε

/-- The common limit points of the two copies of the group. -/
def boundary {G Z : Type*} [TopologicalSpace Z] (ι κ : G → Z) : Set Z :=
  closure (range ι) ∩ closure (range κ)

/-- The pairs of different boundary points. -/
def lines {G Z : Type*} [TopologicalSpace Z] (ι κ : G → Z) : Set (Z × Z) :=
  {q | q.1 ∈ boundary ι κ ∧ q.2 ∈ boundary ι κ ∧ q.1 ≠ q.2}

variable {G : Type u} [Group G] [PseudoMetricSpace G] {δ : ℝ}

namespace IsHyperbolicMetric

theorem product_mul (hG : IsHyperbolicMetric G δ) (g p x y : G) :
    product (g * p) (g * x) (g * y) = product p x y := by
  simp only [product, hG.dist_mul]

theorem exists_twinCompactification (hG : IsHyperbolicMetric G δ) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : MulAction G Z)
      (_ : ContinuousConstSMul G Z) (ι κ : G → Z), IsTwinCompactification ι κ := by
  let f : G ⊕ G → G := Sum.elim id id
  have hf : ∀ (g : G) x, f (g • x) = g * f x := fun g x => by cases x <;> rfl
  have hfin : ∀ r : ℝ, ∃ F : Set (G ⊕ G), F.Finite ∧
      ∀ x, ∃ y ∈ F, x = y ∨ r ≤ product 1 (f x) (f y) := fun r => by
    have hF := hG.finite ⌈r⌉₊
    refine ⟨Sum.inl '' {g | dist 1 g ≤ ⌈r⌉₊} ∪ Sum.inr '' {g | dist 1 g ≤ ⌈r⌉₊},
      (hF.image _).union (hF.image _), fun x => ?_⟩
    obtain ⟨n, c, h0, hn, hc⟩ := hG.exists_segment 1 (f x)
    have h1n : dist 1 (f x) = n := by
      rw [← h0, ← hn, hc 0 (Nat.zero_le n) n le_rfl, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
    rcases le_or_gt n ⌈r⌉₊ with h | h
    · refine ⟨x, ?_, Or.inl rfl⟩
      have h : dist 1 (f x) ≤ ⌈r⌉₊ := h1n.trans_le (Nat.cast_le.2 h)
      rcases x with x | x
      exacts [Or.inl ⟨x, h, rfl⟩, Or.inr ⟨x, h, rfl⟩]
    · have h2 : dist 1 (c ⌈r⌉₊) = ⌈r⌉₊ := by
        rw [← h0, hc 0 (Nat.zero_le n) _ h.le, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
      refine ⟨Sum.inl (c ⌈r⌉₊), Or.inl ⟨_, h2.le, rfl⟩, Or.inr ((Nat.le_ceil r).trans ?_)⟩
      have h3 : dist (c ⌈r⌉₊) (f x) = n - ⌈r⌉₊ := by
        rw [← hn, hc _ h.le n le_rfl, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h.le))]
      change _ ≤ product 1 (f x) (c ⌈r⌉₊)
      rw [product, h1n, h2, dist_comm, h3]
      linarith
  have hact : ∀ g : G, ∃ C, ∀ x y : G ⊕ G,
      product 1 (f x) (f y) ≤ product 1 (f (g • x)) (f (g • y)) + C := fun g =>
    ⟨dist 1 g⁻¹, fun x y => by
      have := product_le_add_dist 1 g⁻¹ (f x) (f y)
      rwa [← hG.product_mul g g⁻¹, mul_inv_cancel, ← hf, ← hf] at this⟩
  obtain ⟨Z, m, hZ, a, ha, ι, h1, -, h2, h3⟩ := exists_compactification (G := G)
    (fun x y => product_comm 1 (f x) (f y))
    (fun x y z => min_product_le hG.fourPoint 1 (f x) (f y) (f z)) hfin hact
  refine ⟨Z, m, hZ, a, ha, ι ∘ Sum.inl, ι ∘ Sum.inr, fun g h => h1 g (Sum.inl h),
    fun g h => h1 g (Sum.inr h), fun r => ?_, fun ε hε => ?_⟩
  · obtain ⟨ε, hε, h⟩ := h2 r
    exact ⟨ε, hε, fun g g' hg => (h _ _ hg).resolve_left Sum.inl_ne_inr⟩
  · obtain ⟨r, h⟩ := h3 ε hε
    exact ⟨r, fun g g' hg => h _ _ hg⟩

end IsHyperbolicMetric

namespace IsTwinCompactification

variable {Z : Type*} [MetricSpace Z] [MulAction G Z] {ι κ : G → Z}

theorem exists_dist_inv_smul (hZ : IsTwinCompactification ι κ) (hG : IsHyperbolicMetric G δ)
    (r : ℝ) : ∃ ε > 0, ∀ h x y, dist (h⁻¹ • ι x) (h⁻¹ • κ y) < ε → r ≤ product h x y := by
  obtain ⟨ε, hε, h⟩ := hZ.le_product r
  refine ⟨ε, hε, fun g x y hg => ?_⟩
  rw [← hZ.left_mul, ← hZ.right_mul] at hg
  rw [← hG.product_mul g⁻¹, inv_mul_cancel]
  exact h _ _ hg

theorem exists_product (hZ : IsTwinCompactification ι κ) (hG : IsHyperbolicMetric G δ) {ε : ℝ}
    (hε : 0 < ε) : ∃ r, ∀ h x y, r ≤ product h x y → dist (h⁻¹ • ι x) (h⁻¹ • κ y) < ε := by
  obtain ⟨r, h⟩ := hZ.dist_lt ε hε
  refine ⟨r, fun g x y hg => ?_⟩
  rw [← hZ.left_mul, ← hZ.right_mul]
  rw [← hG.product_mul g⁻¹, inv_mul_cancel] at hg
  exact h _ _ hg

/-- There are weights for the Gromov products that are continuous functions on the
compactification. -/
theorem exists_cutoff (hZ : IsTwinCompactification ι κ) (hG : IsHyperbolicMetric G δ) (R : ℝ) :
    ∃ (R' : ℝ) (ψ : ℝ → ℝ), R < R' ∧ Continuous ψ ∧ (∀ t, ψ t ∈ Icc 0 1) ∧
      IsCutoff (fun h x y => ψ (dist (h⁻¹ • ι x) (h⁻¹ • κ y))) R R' := by
  obtain ⟨ε, hε, h1⟩ := hZ.exists_dist_inv_smul hG (R + 1)
  obtain ⟨r, h2⟩ := hZ.exists_product hG (half_pos hε)
  have hmem : ∀ t, max 0 (min 1 (2 * t / ε - 1)) ∈ Icc 0 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨max r (R + 1), fun t => max 0 (min 1 (2 * t / ε - 1)), lt_max_of_lt_right (by linarith),
    by fun_prop, hmem, fun h x y => hmem _, fun h x y hR => ?_, fun h x y hR => ?_⟩
  · have h3 : ε ≤ dist (h⁻¹ • ι x) (h⁻¹ • κ y) := by
      by_contra! h3
      linarith [h1 h x y h3]
    have h4 : 2 ≤ 2 * dist (h⁻¹ • ι x) (h⁻¹ • κ y) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    beta_reduce
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have h3 := h2 h x y ((le_max_left _ _).trans hR)
    have h4 : 2 * dist (h⁻¹ • ι x) (h⁻¹ • κ y) / ε ≤ 1 := by
      rw [div_le_one hε]
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Elements that tend to a boundary point are far from `1`. -/
theorem tendsto_dist_left (hZ : IsTwinCompactification ι κ) {a : Z} (ha : a ∈ closure (range κ)) :
    Tendsto (fun x : G => dist 1 x) (comap ι (𝓝 a)) atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨ε, hε, h⟩ := hZ.le_product r
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 ha (ε / 2) (half_pos hε)
  filter_upwards [preimage_mem_comap (Metric.ball_mem_nhds a (half_pos hε))] with x hx
  have := dist_triangle (ι x) a (κ y)
  exact (h x y (by linarith [Metric.mem_ball.1 hx])).trans (product_le_dist 1 x y)

theorem tendsto_dist_right (hZ : IsTwinCompactification ι κ) {b : Z} (hb : b ∈ closure (range ι)) :
    Tendsto (fun y : G => dist 1 y) (comap κ (𝓝 b)) atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨ε, hε, h⟩ := hZ.le_product r
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hb (ε / 2) (half_pos hε)
  filter_upwards [preimage_mem_comap (Metric.ball_mem_nhds b (half_pos hε))] with y hy
  have := dist_triangle (ι x) b (κ y)
  have h1 := h x y (by linarith [Metric.mem_ball'.1 hy, dist_comm (ι x) b])
  rw [product_comm] at h1
  exact h1.trans (product_le_dist 1 y x)

theorem smul_mem_boundary [ContinuousConstSMul G Z] (hZ : IsTwinCompactification ι κ) (g : G)
    {a : Z} (ha : a ∈ boundary ι κ) : g • a ∈ boundary ι κ := by
  have key : ∀ {f : G → Z}, (∀ g h, f (g * h) = g • f h) → a ∈ closure (range f) →
      g • a ∈ closure (range f) := fun {f} hf h => by
    refine map_mem_closure (continuous_const_smul g) h ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨g * h, hf g h⟩
  exact ⟨key hZ.left_mul ha.1, key hZ.right_mul ha.2⟩

theorem smul_mem_lines [ContinuousConstSMul G Z] (hZ : IsTwinCompactification ι κ) (g : G)
    {q : Z × Z} (hq : q ∈ lines ι κ) : g • q ∈ lines ι κ :=
  ⟨hZ.smul_mem_boundary g hq.1, hZ.smul_mem_boundary g hq.2.1,
    fun h => hq.2.2 (MulAction.injective g h)⟩

/-- One copy of a family of elements tends to a boundary point if the other does. -/
theorem tendsto_left_iff (hZ : IsTwinCompactification ι κ) {α : Type*} {l : Filter α} {f : α → G}
    {b : Z} (hb : b ∈ boundary ι κ) : Tendsto (ι ∘ f) l (𝓝 b) ↔ Tendsto (κ ∘ f) l (𝓝 b) := by
  have key : Tendsto (fun i => dist 1 (f i)) l atTop →
      Tendsto (fun i => dist (ι (f i)) (κ (f i))) l (𝓝 0) := fun h => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨r, hr⟩ := hZ.dist_lt ε hε
    filter_upwards [h.eventually_ge_atTop r] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
    exact hr _ _ (by simpa [product] using hi)
  refine ⟨fun h => h.congr_dist (key ?_), fun h => h.congr_dist ?_⟩
  · exact (hZ.tendsto_dist_left hb.2).comp (tendsto_comap_iff.2 h)
  · simp only [Function.comp_apply, dist_comm (κ _)]
    exact key ((hZ.tendsto_dist_right hb.1).comp (tendsto_comap_iff.2 h))

end IsTwinCompactification

end FurtherNotions.FlowSpace

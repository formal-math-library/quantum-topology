/-
Flat connections on open sets, given on segments.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Flat connections given on segments

A function `c` of two points with values in a group is flat on a set `U` when it is multiplicative
on every triangle whose convex hull lies in `U`.  Such functions stand for homomorphisms from the
fundamental groupoid of `U`, restricted to polygonal paths.  They are used for colourings of
polygonal links by a group.

## Main results

* `LinkHomotopy.IsFlatOn.of_local`: multiplicativity on small triangles and at midpoints of
  segments gives flatness.
-/

open Set Metric

namespace LinkHomotopy

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Type*} [Group G]

/-- The function `c` is multiplicative on each triangle whose convex hull lies in `U`. -/
def IsFlatOn (U : Set V) (c : V → V → G) : Prop :=
  ∀ x y z, convexHull ℝ ({x, y, z} : Set V) ⊆ U → c x y * c y z = c x z

namespace IsFlatOn

variable {U W : Set V} {c : V → V → G}

/-- Flatness passes to smaller sets. -/
theorem mono (h : IsFlatOn U c) (hWU : W ⊆ U) : IsFlatOn W c :=
  fun x y z hxyz => h x y z (hxyz.trans hWU)

/-- A flat connection is multiplicative on all triples of points of a convex part of its set. -/
theorem mul_eq (h : IsFlatOn U c) (hW : Convex ℝ W) (hWU : W ⊆ U) {x y z : V} (hx : x ∈ W)
    (hy : y ∈ W) (hz : z ∈ W) : c x y * c y z = c x z :=
  h x y z ((convexHull_min (insert_subset hx (pair_subset hy hz)) hW).trans hWU)

/-- A flat connection is trivial from a point to itself. -/
theorem apply_self (h : IsFlatOn U c) {x : V} (hx : x ∈ U) : c x x = 1 := by
  have := h.mul_eq (convex_singleton x) (singleton_subset_iff.2 hx)
    (mem_singleton x) (mem_singleton x) (mem_singleton x)
  exact mul_eq_left.1 this

/-- Turning a segment round inverts the value of a flat connection. -/
theorem apply_symm (h : IsFlatOn U c) {x y : V} (hxy : segment ℝ x y ⊆ U) :
    c y x = (c x y)⁻¹ := by
  have hx := left_mem_segment ℝ x y
  have := h.mul_eq (convex_segment x y) hxy hx (right_mem_segment ℝ x y) hx
  rw [h.apply_self (hxy hx)] at this
  exact eq_inv_of_mul_eq_one_right this

/-- A flat connection is additive along a segment. -/
theorem mul_eq_of_mem_segment (h : IsFlatOn U c) {x y z : V} (hxz : segment ℝ x z ⊆ U)
    (hy : y ∈ segment ℝ x z) : c x y * c y z = c x z :=
  h.mul_eq (convex_segment x z) hxz (left_mem_segment ℝ x z) hy (right_mem_segment ℝ x z)

/-- Composing a flat connection with a homomorphism gives a flat connection. -/
theorem map {H : Type*} [Group H] (h : IsFlatOn U c) (f : G →* H) :
    IsFlatOn U fun x y => f (c x y) :=
  fun x y z hxyz => by rw [← map_mul, h x y z hxyz]

/-- Changing a flat connection by a gauge transformation keeps it flat. -/
theorem gauge (h : IsFlatOn U c) (g : V → G) :
    IsFlatOn U fun x y => g x * c x y * (g y)⁻¹ :=
  fun x y z hxyz => by
    dsimp only
    rw [← h x y z hxyz]
    group

end IsFlatOn

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {c : E → E → G}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The algebra of cutting a triangle into four. -/
theorem mul_eq_of_subdivision {x a y b m z : E} (ha : c x a * c a y = c x y)
    (hb : c y b * c b z = c y z) (hm : c x m * c m z = c x z)
    (h₁ : c a y * c y b = c a b) (h₂ : c a m * c m b = c a b)
    (h₃ : c x a * c a m = c x m) (h₄ : c m b * c b z = c m z) :
    c x y * c y z = c x z := by
  calc c x y * c y z = c x a * (c a y * c y b) * c b z := by rw [← ha, ← hb]; group
    _ = c x a * c a m * (c m b * c b z) := by rw [h₁, ← h₂]; group
    _ = c x z := by rw [h₃, h₄, hm]

/-- A function that is multiplicative at the midpoints of segments in `U` and on small triangles
near each point of `U` is flat on `U`. -/
theorem IsFlatOn.of_local
    (hmid : ∀ x y, segment ℝ x y ⊆ U → c x (midpoint ℝ x y) * c (midpoint ℝ x y) y = c x y)
    (hloc : ∀ p ∈ U, ∃ δ > 0, IsFlatOn (ball p δ ∩ U) c) : IsFlatOn U c := by
  intro x₀ y₀ z₀ hU₀
  set K := convexHull ℝ ({x₀, y₀, z₀} : Set E)
  choose δ hδ hflat using fun p : K => hloc p.1 (hU₀ p.2)
  have hKc : IsCompact K := (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨η, hη, hball⟩ := lebesgue_number_lemma_of_metric hKc
    (c := fun p : K => ball (p : E) (δ p)) (fun _ => isOpen_ball)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hδ _)⟩)
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have key : ∀ (n : ℕ) {x y z : E}, x ∈ K → y ∈ K → z ∈ K → dist x y < η * 2 ^ n →
      dist y z < η * 2 ^ n → dist x z < η * 2 ^ n → c x y * c y z = c x z := by
    intro n
    induction n with
    | zero =>
      intro x y z hx hy hz hxy _ hxz
      rw [pow_zero, mul_one] at hxy hxz
      obtain ⟨p, hp⟩ := hball x hx
      refine hflat p x y z (subset_inter ?_ ?_)
      · refine ((convex_ball x η).convexHull_subset_iff.2 ?_).trans hp
        refine insert_subset (mem_ball_self hη) (pair_subset ?_ ?_) <;> rw [mem_ball, dist_comm]
        exacts [hxy, hxz]
      · exact ((convexHull_min (insert_subset hx (pair_subset hy hz)) hKconv)).trans hU₀
    | succ n ih =>
      intro x y z hx hy hz hxy hyz hxz
      rw [pow_succ, ← mul_assoc] at hxy hyz hxz
      have hseg {u v : E} (hu : u ∈ K) (hv : v ∈ K) :
          c u (midpoint ℝ u v) * c (midpoint ℝ u v) v = c u v :=
        hmid u v ((hKconv.segment_subset hu hv).trans hU₀)
      have hmem {u v : E} (hu : u ∈ K) (hv : v ∈ K) : midpoint ℝ u v ∈ K :=
        hKconv.segment_subset hu hv (midpoint_mem_segment u v)
      have d₁ (u v : E) : dist u (midpoint ℝ u v) = dist u v / 2 := by
        rw [dist_left_midpoint]; norm_num; ring
      have d₂ (u v : E) : dist (midpoint ℝ u v) v = dist u v / 2 := by
        rw [dist_midpoint_right]; norm_num; ring
      have dmid (u v w : E) : dist (midpoint ℝ u v) (midpoint ℝ u w) = dist v w / 2 := by
        rw [midpoint_eq_smul_add, midpoint_eq_smul_add, dist_smul₀, dist_add_left]
        norm_num; ring
      have h2 : ∀ {r : ℝ}, r < η * 2 ^ n * 2 → r / 2 < η * 2 ^ n := fun h => by linarith
      have e₁ : dist (midpoint ℝ x y) (midpoint ℝ y z) = dist x z / 2 := by
        rw [midpoint_comm x y, dmid]
      have e₂ : dist (midpoint ℝ x y) (midpoint ℝ x z) = dist y z / 2 := dmid x y z
      have e₃ : dist (midpoint ℝ x z) (midpoint ℝ y z) = dist x y / 2 := by
        rw [midpoint_comm x z, midpoint_comm y z, dmid]
      refine mul_eq_of_subdivision (hseg hx hy) (hseg hy hz) (hseg hx hz)
        (ih (hmem hx hy) hy (hmem hy hz) ?_ ?_ ?_)
        (ih (hmem hx hy) (hmem hx hz) (hmem hy hz) ?_ ?_ ?_)
        (ih hx (hmem hx hy) (hmem hx hz) ?_ ?_ ?_)
        (ih (hmem hx hz) (hmem hy hz) hz ?_ ?_ ?_)
      all_goals simp only [e₁, e₂, e₃, d₁, d₂]
      all_goals first | exact h2 hxy | exact h2 hyz | exact h2 hxz
  have hx₀ : x₀ ∈ K := subset_convexHull ℝ _ (mem_insert _ _)
  have hy₀ : y₀ ∈ K := subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))
  have hz₀ : z₀ ∈ K := subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((dist x₀ y₀ + dist y₀ z₀ + dist x₀ z₀) / η) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hη] at hn
  have : ∀ r, r ≤ dist x₀ y₀ + dist y₀ z₀ + dist x₀ z₀ → r < η * 2 ^ n := fun r hr => by
    linarith [mul_comm η ((2 : ℝ) ^ n)]
  exact key n hx₀ hy₀ hz₀
    (this _ (by linarith [dist_nonneg (x := y₀) (y := z₀), dist_nonneg (x := x₀) (y := z₀)]))
    (this _ (by linarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := z₀)]))
    (this _ (by linarith [dist_nonneg (x := y₀) (y := z₀), dist_nonneg (x := x₀) (y := y₀)]))

end Normed

end LinkHomotopy

/-
The cones of a triangulated polyhedron in space at its points.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Cones of triangulations in space

A point of a triangulated polyhedron that is no vertex lies inside one triangle, whose plane is
then its cone, or inside one edge, and then its cone consists of the half-planes of the triangles
along that edge.  The cone depends on the set of points alone.

## Main definitions

* `FloerLinks.Trace.IsSpatial`: triangles in space that meet in common faces.
* `FloerLinks.Trace.coneAt`: the cone of the polyhedron at a point.

## Main results

* `FloerLinks.Trace.coneAt_eq`: the cone is the union of those of the triangles at the point.
* `FloerLinks.Trace.IsSpatial.exists_weights_or_side`: the two kinds of points.
* `FloerLinks.Trace.IsSpatial.coneAt_side`: the half-planes along an edge.
-/

open GlFoam GlFoam.Triangulation Set Filter Topology

namespace FloerLinks.Trace

/-- Space. -/
abbrev Space : Type := (ℝ × ℝ) × ℝ

variable {T : ℕ}

/-- The triangles are non-degenerate, have different vertex sets, and two of them meet only in
what their common vertices span. -/
structure IsSpatial (V : Fin T → Fin 3 → Space) : Prop where
  /-- Triangles with the same vertices are equal. -/
  injective : Function.Injective fun t => Finset.univ.image (V t)
  /-- The vertices of a triangle are affinely independent. -/
  indep : ∀ t, AffineIndependent ℝ (V t)
  /-- Two triangles meet in their common face. -/
  inter : ∀ t t', convexHull ℝ (range (V t)) ∩ convexHull ℝ (range (V t')) ⊆
    convexHull ℝ (range (V t) ∩ range (V t'))

/-- A foam in space is spatial. -/
theorem IsSpatial.of_isEmbedded {F : Foam Space} (h : F.IsEmbedded id) : IsSpatial F.vertex where
  injective := F.triangle_injective
  indep t := h.2.1 t
  inter t t' := by simpa using h.2.2.1 t t'

variable (V : Fin T → Fin 3 → Space)

/-- The point of a triangle with the given weights. -/
def comb (t : Fin T) (w : Fin 3 → ℝ) : Space :=
  ∑ k, w k • V t k

/-- The points of the triangles. -/
def polyhedron : Set Space :=
  ⋃ t, convexHull ℝ (range (V t))

/-- The directions in which a point goes into a set. -/
def coneInto (S : Set Space) (x : Space) : Set Space :=
  {v | ∃ s : ℝ, 0 < s ∧ x + s • v ∈ S}

/-- The directions in which the polyhedron goes on from a point. -/
def coneAt (x : Space) : Set Space :=
  {v | ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ polyhedron V}

/-- The third vertex of the triangle of a side, seen from a point. -/
def apexFrom (x : Space) (s : Fin T × Fin 3) : Space :=
  V s.1 (s.2 + 2) - x

variable {V}

theorem mem_hull_iff (t : Fin T) (x : Space) :
    x ∈ convexHull ℝ (range (V t)) ↔
      ∃ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ comb V t w = x := by
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      comb V t w = x}) ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      exact ⟨Pi.single k 1, fun j => by by_cases h : j = k <;> simp [h], by simp,
        by simp [comb, Pi.single_apply]⟩
    · rintro a ⟨u, hu0, hu1, rfl⟩ b ⟨v, hv0, hv1, rfl⟩ p q hp hq hpq
      refine ⟨p • u + q • v, fun k => ?_, ?_, ?_⟩
      · have := hu0 k
        have := hv0 k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        positivity
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, hv1, hpq]
      · simp [comb, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) hw1
      fun k _ => subset_convexHull ℝ _ (mem_range_self k)

theorem isClosed_hull (t : Fin T) : IsClosed (convexHull ℝ (range (V t))) :=
  ((finite_range (V t)).isCompact_convexHull ℝ).isClosed

/-- Near a point only triangles through it are met. -/
theorem eventually_mem_hull (x : Space) :
    ∀ᶠ y in 𝓝 x, ∀ t, y ∈ convexHull ℝ (range (V t)) → x ∈ convexHull ℝ (range (V t)) := by
  refine eventually_all.2 fun t => ?_
  by_cases hx : x ∈ convexHull ℝ (range (V t))
  · exact Eventually.of_forall fun _ _ => hx
  · exact ((isClosed_hull t).isOpen_compl.eventually_mem hx).mono fun y hy h => absurd h hy

theorem tendsto_ray (x v : Space) :
    Tendsto (fun s : ℝ => x + s • v) (𝓝[>] 0) (𝓝 x) := by
  have h : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 (x + (0 : ℝ) • v)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  rw [zero_smul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A convex set at a point contains the small steps in its directions. -/
theorem eventually_mem_of_mem_coneInto {S : Set Space} (hS : Convex ℝ S) {x v : Space}
    (hx : x ∈ S) (hv : v ∈ coneInto S x) : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ S := by
  obtain ⟨s₀, hs₀, hmem⟩ := hv
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  have := hS.add_smul_mem hx hmem (t := s / s₀) ⟨by positivity [hs.1], by
    rw [div_le_one hs₀]; exact hs.2.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ hs₀.ne'] at this

/-- **The cone of the polyhedron** is the union of those of the triangles at the point. -/
theorem coneAt_eq (x : Space) :
    coneAt V x = ⋃ t ∈ {t | x ∈ convexHull ℝ (range (V t))},
      coneInto (convexHull ℝ (range (V t))) x := by
  ext v
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hv
    have near := (tendsto_ray x v).eventually (eventually_mem_hull (V := V) x)
    have hv' : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ polyhedron V := hv
    obtain ⟨s, ⟨hs, hn⟩, hpos⟩ := ((hv'.and near).and self_mem_nhdsWithin).exists
    obtain ⟨t, ht⟩ := mem_iUnion.1 hs
    exact ⟨t, hn t ht, s, hpos, ht⟩
  · rintro ⟨t, hx, hv⟩
    exact (eventually_mem_of_mem_coneInto (convex_convexHull ℝ _) hx hv).mono fun s hs =>
      mem_iUnion.2 ⟨t, hs⟩

theorem comb_eq_add (t : Fin T) (k : Fin 3) {w : Fin 3 → ℝ} (hw : ∑ j, w j = 1) :
    comb V t w = V t k + w (k + 1) • (V t (k + 1) - V t k) + w (k + 2) • (V t (k + 2) - V t k) := by
  have h1 : w k + w (k + 1) + w (k + 2) = 1 := by
    rw [← hw, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  have h2 : comb V t w = w k • V t k + w (k + 1) • V t (k + 1) + w (k + 2) • V t (k + 2) := by
    rw [comb, Fin.sum_univ_three]
    fin_cases k <;> simp <;> abel
  rw [h2, show w k = 1 - w (k + 1) - w (k + 2) by linarith]
  module

namespace IsSpatial

variable (h : IsSpatial V)
include h

theorem weights_unique (t : Fin T) {w w' : Fin 3 → ℝ} (hw : ∑ k, w k = 1) (hw' : ∑ k, w' k = 1)
    (he : comb V t w = comb V t w') : w = w' := by
  funext k
  have hlin := affineIndependent_iff.1 (h.indep t) Finset.univ (w - w')
    (by simp [hw, hw']) (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
                            exact sub_eq_zero.2 he) k (Finset.mem_univ _)
  exact sub_eq_zero.1 hlin

theorem vertex_injective (t : Fin T) : Function.Injective (V t) :=
  (h.indep t).injective

/-- The vertices that carry weight at a common point are common vertices. -/
theorem mem_range_of_weight {t t' : Fin T} {w : Fin 3 → ℝ} (hw₀ : ∀ k, 0 ≤ w k)
    (hw : ∑ k, w k = 1) (hx : comb V t w ∈ convexHull ℝ (range (V t'))) {k : Fin 3}
    (hk : 0 < w k) : V t k ∈ range (V t') := by
  by_contra hne
  have hmem := h.inter t t' ⟨(mem_hull_iff t _).2 ⟨w, hw₀, hw, rfl⟩, hx⟩
  have hsub : range (V t) ∩ range (V t') ⊆
      {y | ∃ u : Fin 3 → ℝ, u k = 0 ∧ ∑ j, u j = 1 ∧ comb V t u = y} := by
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    refine ⟨Pi.single j 1, ?_, by simp, by simp [comb, Pi.single_apply]⟩
    exact Pi.single_eq_of_ne (fun e : k = j => hne (e ▸ hj)) 1
  have hconv : Convex ℝ {y | ∃ u : Fin 3 → ℝ, u k = 0 ∧ ∑ j, u j = 1 ∧ comb V t u = y} := by
    rintro _ ⟨u, hu, hu1, rfl⟩ _ ⟨v, hv, hv1, rfl⟩ p q - - hpq
    exact ⟨p • u + q • v, by simp [hu, hv],
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, hv1, hpq],
      by simp [comb, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]⟩
  obtain ⟨u, hu, hu1, he⟩ := convexHull_min hsub hconv hmem
  rw [h.weights_unique t hu1 hw he] at hu
  exact hk.ne' hu

/-- A point inside a triangle is in no other one. -/
theorem eq_of_mem {t t' : Fin T} {w : Fin 3 → ℝ} (hw₀ : ∀ k, 0 < w k) (hw : ∑ k, w k = 1)
    (hx : comb V t w ∈ convexHull ℝ (range (V t'))) : t' = t := by
  refine h.injective (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := h.mem_range_of_weight (fun k => (hw₀ k).le) hw hx (hw₀ k)
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  · rw [Finset.card_image_of_injective _ (h.vertex_injective t),
      Finset.card_image_of_injective _ (h.vertex_injective t')]

/-- Inside a triangle the cone is its plane. -/
theorem coneAt_interior (t : Fin T) {w : Fin 3 → ℝ} (hw₀ : ∀ k, 0 < w k) (hw : ∑ k, w k = 1) :
    coneAt V (comb V t w) = {v | ∃ a b : ℝ, v = a • (V t 1 - V t 0) + b • (V t 2 - V t 0)} := by
  have hset : {t' | comb V t w ∈ convexHull ℝ (range (V t'))} = {t} := by
    ext t'
    exact ⟨fun hx => h.eq_of_mem hw₀ hw hx, fun e => by
      rw [mem_singleton_iff.1 e]
      exact (mem_hull_iff t _).2 ⟨w, fun k => (hw₀ k).le, hw, rfl⟩⟩
  rw [coneAt_eq, hset, biUnion_singleton]
  ext v
  constructor
  · rintro ⟨s, hs, hmem⟩
    obtain ⟨u, -, hu1, hu⟩ := (mem_hull_iff t _).1 hmem
    rw [comb_eq_add t 0 hw, comb_eq_add t 0 hu1] at hu
    refine ⟨(u 1 - w 1) / s, (u 2 - w 2) / s, smul_right_injective Space hs.ne' ?_⟩
    simp only [zero_add] at hu
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs.ne']
    linear_combination (norm := module) -hu
  · rintro ⟨a, b, rfl⟩
    obtain ⟨s, hs, hle⟩ : ∃ s : ℝ, 0 < s ∧ ∀ k, s * (|a| + |b|) ≤ w k := by
      obtain ⟨k₀, hk₀⟩ := Finite.exists_min w
      exact ⟨w k₀ / (|a| + |b| + 1), by positivity [hw₀ k₀], fun k => le_trans (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hw₀ k₀, abs_nonneg a, abs_nonneg b]) (hk₀ k)⟩
    refine ⟨s, hs, (mem_hull_iff t _).2 ⟨![w 0 - s * (a + b), w 1 + s * a, w 2 + s * b],
      fun k => ?_, ?_, ?_⟩⟩
    · have h0 := hle 0
      have h1 := hle 1
      have h2 := hle 2
      fin_cases k <;>
        simp <;> nlinarith [mul_nonneg hs.le (abs_nonneg a), mul_nonneg hs.le (abs_nonneg b),
          mul_le_mul_of_nonneg_left (le_abs_self a) hs.le,
          mul_le_mul_of_nonneg_left (le_abs_self b) hs.le,
          mul_le_mul_of_nonneg_left (neg_abs_le a) hs.le,
          mul_le_mul_of_nonneg_left (neg_abs_le b) hs.le]
    · rw [Fin.sum_univ_three] at hw
      simp [Fin.sum_univ_three]
      linarith
    · rw [comb_eq_add t 0 (by rw [Fin.sum_univ_three] at hw; simp [Fin.sum_univ_three]; linarith),
        comb_eq_add t 0 hw]
      simp
      module

/-- A point inside the edge of a side is in just the triangles along that edge. -/
theorem exists_side_of_mem {s : Fin T × Fin 3} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {t : Fin T}
    (hx : tail V s + θ • (head V s - tail V s) ∈ convexHull ℝ (range (V t))) :
    ∃ s' ∈ sidesAlong V s, s'.1 = t := by
  obtain ⟨t₀, k⟩ := s
  let w : Fin 3 → ℝ := Pi.single k (1 - θ) + Pi.single (k + 1) θ
  have hk : k ≠ k + 1 := by fin_cases k <;> decide
  have hk2 : k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by fin_cases k <;> decide
  have hw : ∑ j, w j = 1 := by simp [w, Finset.sum_add_distrib]
  have hw₀ : ∀ j, 0 ≤ w j := fun j => by
    have := hθ.1
    have := hθ.2
    simp only [w, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  have he : comb V t₀ w = tail V (t₀, k) + θ • (head V (t₀, k) - tail V (t₀, k)) := by
    rw [comb_eq_add t₀ k hw]
    simp [w, Triangulation.tail, Triangulation.head, hk.symm, hk2.1, hk2.2]
  rw [← he] at hx
  obtain ⟨i, hi⟩ := h.mem_range_of_weight hw₀ hw hx (k := k)
    (by simp [w, hk]; linarith [hθ.2])
  obtain ⟨j, hj⟩ := h.mem_range_of_weight hw₀ hw hx (k := k + 1) (by simp [w, hk.symm, hθ.1])
  have hij : i ≠ j := fun e => hk (h.vertex_injective t₀ (by rw [← hi, ← hj, e]))
  rcases (show j = i + 1 ∨ i = j + 1 by revert hij; fin_cases i <;> fin_cases j <;> decide) with
    rfl | rfl
  · exact ⟨(t, i), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      congrArg₂ (fun a b => s(a, b)) hi hj⟩, rfl⟩
  · exact ⟨(t, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [edge, Triangulation.tail, Triangulation.head, hi, hj, Sym2.eq_swap]⟩, rfl⟩

theorem side_ext {s s' : Fin T × Fin 3} (he : edge V s' = edge V s) (h₁ : s'.1 = s.1) :
    s' = s := by
  obtain ⟨t, j⟩ := s'
  obtain ⟨t₀, k⟩ := s
  obtain rfl : t = t₀ := h₁
  have hinj := h.vertex_injective t
  simp only [edge, Triangulation.tail, Triangulation.head, Sym2.eq_iff, hinj.eq_iff] at he
  rcases he with ⟨rfl, -⟩ | ⟨h1, h2⟩
  · rfl
  · exfalso
    subst h1
    revert h2
    fin_cases k <;> decide

omit h in
/-- A point of the polyhedron that is no vertex lies inside a triangle or inside an edge. -/
theorem exists_weights_or_side {x : Space} (hx : x ∈ polyhedron V) (hv : x ∉ points V) :
    (∃ t, ∃ w : Fin 3 → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ comb V t w = x) ∨
      ∃ s, ∃ θ ∈ Ioo (0 : ℝ) 1, tail V s + θ • (head V s - tail V s) = x := by
  obtain ⟨t, ht⟩ := mem_iUnion.1 hx
  obtain ⟨w, hw₀, hw, rfl⟩ := (mem_hull_iff t _).1 ht
  by_cases hall : ∀ k, 0 < w k
  · exact Or.inl ⟨t, w, hall, hw, rfl⟩
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  have hk0 : w k = 0 := le_antisymm hk (hw₀ k)
  have e : comb V t w = V t (k + 1) + w (k + 2) • (V t (k + 2) - V t (k + 1)) := by
    rw [comb_eq_add t (k + 1) hw]
    fin_cases k <;> simp_all
  have hsum : w (k + 1) + w (k + 2) = 1 := by
    rw [← hw, Fin.sum_univ_three]
    fin_cases k <;> simp_all <;> linarith
  refine Or.inr ⟨(t, k + 1), w (k + 2), ⟨?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (hw₀ _) fun h0 => hv ?_
    rw [e, ← h0, zero_smul, add_zero]
    exact Finset.mem_image.2 ⟨(t, k + 1), Finset.mem_univ _, rfl⟩
  · refine lt_of_le_of_ne (by linarith [hw₀ (k + 1)]) fun h1 => hv ?_
    rw [e, h1, one_smul, add_sub_cancel]
    exact Finset.mem_image.2 ⟨(t, k + 2), Finset.mem_univ _, rfl⟩
  · rw [e]
    have : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
    simp [Triangulation.tail, Triangulation.head, this]

omit h in
/-- The points of an edge are in the triangles along it. -/
theorem mem_hull_of_mem_sidesAlong {s s' : Fin T × Fin 3} (hs' : s' ∈ sidesAlong V s) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    tail V s + θ • (head V s - tail V s) ∈ convexHull ℝ (range (V s'.1)) := by
  have hm : ∀ y, y ∈ edge V s → y ∈ convexHull ℝ (range (V s'.1)) := fun y hy => by
    rw [← (Finset.mem_filter.1 hs').2] at hy
    rcases Sym2.mem_iff.1 hy with rfl | rfl <;> exact subset_convexHull ℝ _ (mem_range_self _)
  exact (convex_convexHull ℝ _).add_smul_sub_mem (hm _ (Sym2.mem_mk_left _ _))
    (hm _ (Sym2.mem_mk_right _ _)) hθ

omit h in
/-- Small steps from inside an edge into one of its triangles get inside that triangle. -/
theorem eventually_step_eq {s s' : Fin T × Fin 3} (hs' : s' ∈ sidesAlong V s) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (a : ℝ) {b : ℝ} :
    ∃ ω : ℝ → Fin 3 → ℝ, (∀ r, ∑ j, ω r j = 1) ∧ (∀ r, ω r (s'.2 + 2) = r * b) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ω r s'.2 ∧ 0 < ω r (s'.2 + 1)) ∧
      ∀ r, comb V s'.1 (ω r) = tail V s + θ • (head V s - tail V s) +
        r • (a • (head V s - tail V s) +
          b • apexFrom V (tail V s + θ • (head V s - tail V s)) s') := by
  -- the side seen from its own tail
  obtain ⟨η, hη, c, hc, hd⟩ : ∃ η ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ,
      tail V s + θ • (head V s - tail V s) = tail V s' + η • (head V s' - tail V s') ∧
      head V s - tail V s = c • (head V s' - tail V s') := by
    rcases Sym2.eq_iff.1 (Finset.mem_filter.1 hs').2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨θ, hθ, 1, by rw [h1, h2], by rw [h1, h2, one_smul]⟩
    · exact ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, -1, by rw [h1, h2]; module,
        by rw [h1, h2]; module⟩
  obtain ⟨t, k⟩ := s'
  let ω : ℝ → Fin 3 → ℝ := fun r => Pi.single k (1 - η - r * (a * c) - r * b * (1 - η)) +
    Pi.single (k + 1) (η + r * (a * c) - r * b * η) + Pi.single (k + 2) (r * b)
  have hk : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by fin_cases k <;> decide
  have hsum : ∀ r, ∑ j, ω r j = 1 := fun r => by
    simp [ω, Finset.sum_add_distrib]
    ring
  refine ⟨ω, hsum, fun r => by simp [ω, hk.2.1, hk.2.2], ?_, fun r => ?_⟩
  · have h1 : Tendsto (fun r : ℝ => ω r k) (𝓝 0) (𝓝 (1 - η)) := by
      have : Continuous (fun r : ℝ => 1 - η - r * (a * c) - r * b * (1 - η)) := by fun_prop
      simpa [ω, hk.1.symm, hk.2.1.symm] using this.tendsto 0
    have h2 : Tendsto (fun r : ℝ => ω r (k + 1)) (𝓝 0) (𝓝 η) := by
      have : Continuous (fun r : ℝ => η + r * (a * c) - r * b * η) := by fun_prop
      simpa [ω, hk.1, hk.2.2.symm] using this.tendsto 0
    exact nhdsWithin_le_nhds ((h1.eventually (eventually_gt_nhds (by linarith [hη.2]))).and
      (h2.eventually (eventually_gt_nhds hη.1)))
  · rw [comb_eq_add t k (hsum r), hc]
    simp only [ω, Pi.add_apply, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2.1,
      Pi.single_eq_of_ne hk.2.2, Pi.single_eq_same, Pi.single_eq_of_ne hk.2.2.symm, apexFrom,
      hd]
    simp only [Triangulation.tail, Triangulation.head]
    module

/-- The cone of the polyhedron inside an edge: the half-planes of the triangles along it. -/
theorem coneAt_side {s : Fin T × Fin 3} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    coneAt V (tail V s + θ • (head V s - tail V s)) =
      {v | ∃ s' ∈ sidesAlong V s, ∃ a b : ℝ, 0 ≤ b ∧ v = a • (head V s - tail V s) +
        b • apexFrom V (tail V s + θ • (head V s - tail V s)) s'} := by
  rw [coneAt_eq]
  ext v
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, r, hr, hmem⟩
    obtain ⟨s', hs', rfl⟩ := h.exists_side_of_mem hθ ht
    obtain ⟨u, hu₀, hu1, hu⟩ := (mem_hull_iff _ _).1 hmem
    obtain ⟨ω₀, hω₀1, hω₀, -, hω₀e⟩ := eventually_step_eq hs' hθ 0 (b := 0)
    obtain ⟨ω₁, hω₁1, hω₁, -, hω₁e⟩ := eventually_step_eq hs' hθ 1 (b := 0)
    have e0 : comb V s'.1 (ω₀ 0) = tail V s + θ • (head V s - tail V s) := by simp [hω₀e]
    have e1 := hω₁e 1
    simp only [one_smul, zero_smul, add_zero] at e1
    have k1 : s'.2 + 1 + 1 = s'.2 + 2 := by
      have : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
      exact this _
    rw [comb_eq_add _ s'.2 (hω₁1 1), hω₁ 1, mul_zero, zero_smul, add_zero] at e1
    rw [comb_eq_add _ s'.2 (hω₀1 0), hω₀ 0, mul_zero, zero_smul, add_zero] at e0
    rw [comb_eq_add _ s'.2 hu1] at hu
    -- the direction of the edge is a multiple of that of the side
    have hd : head V s - tail V s =
        (ω₁ 1 (s'.2 + 1) - ω₀ 0 (s'.2 + 1)) • (V s'.1 (s'.2 + 1) - V s'.1 s'.2) := by
      linear_combination (norm := module) -e1 + e0
    set c := ω₁ 1 (s'.2 + 1) - ω₀ 0 (s'.2 + 1) with hc
    have hc0 : c ≠ 0 := fun e => by
      rw [e, zero_smul, sub_eq_zero] at hd
      exact (h.vertex_injective s.1).ne (show s.2 + 1 ≠ s.2 by
        have : ∀ k : Fin 3, k + 1 ≠ k := by decide
        exact this _) hd
    set η := ω₀ 0 (s'.2 + 1)
    refine ⟨s', hs', (u (s'.2 + 1) - η + u (s'.2 + 2) * η) / (r * c), u (s'.2 + 2) / r,
      div_nonneg (hu₀ _) hr.le, smul_right_injective Space hr.ne' ?_⟩
    have hgoal : r • v = (u (s'.2 + 1) - η + u (s'.2 + 2) * η) •
          (V s'.1 (s'.2 + 1) - V s'.1 s'.2) +
        u (s'.2 + 2) • apexFrom V (tail V s + θ • (head V s - tail V s)) s' := by
      simp only [apexFrom]
      linear_combination (norm := module) -hu + (1 - u (s'.2 + 2)) • e0
    simp only [smul_add, smul_smul, hd] at hgoal ⊢
    rw [hgoal]
    match_scalars <;> field_simp
  · rintro ⟨s', hs', a, b, hb, rfl⟩
    obtain ⟨ω, hω1, hω, hpos, hωe⟩ := eventually_step_eq hs' hθ a (b := b)
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := (hpos.and self_mem_nhdsWithin).exists
    refine ⟨s'.1, mem_hull_of_mem_sidesAlong hs' ⟨hθ.1.le, hθ.2.le⟩, r, hr,
      (mem_hull_iff _ _).2 ⟨ω r, fun j => ?_, hω1 r, hωe r⟩⟩
    have : j = s'.2 ∨ j = s'.2 + 1 ∨ j = s'.2 + 2 := by
      have : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
      exact this _ _
    rcases this with rfl | rfl | rfl
    · exact h1.le
    · exact h2.le
    · rw [hω r]; exact mul_nonneg (le_of_lt hr) hb

/-- Two half-planes along an edge meet in its line only. -/
theorem halfPlanes_meet {s s₁ s₂ : Fin T × Fin 3} (h₁ : s₁ ∈ sidesAlong V s)
    (h₂ : s₂ ∈ sidesAlong V s) (hne : s₁ ≠ s₂) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (he : a₁ • (head V s - tail V s) + b₁ • apexFrom V (tail V s + θ • (head V s - tail V s)) s₁ =
      a₂ • (head V s - tail V s) + b₂ • apexFrom V (tail V s + θ • (head V s - tail V s)) s₂) :
    b₁ = 0 := by
  by_contra hb
  obtain ⟨ω₁, hω₁1, hω₁, hp₁, hω₁e⟩ := eventually_step_eq h₁ hθ a₁ (b := b₁)
  obtain ⟨ω₂, hω₂1, hω₂, hp₂, hω₂e⟩ := eventually_step_eq h₂ hθ a₂ (b := b₂)
  obtain ⟨r, ⟨⟨p1, p2⟩, q1, q2⟩, hr⟩ := ((hp₁.and hp₂).and self_mem_nhdsWithin).exists
  have hall : ∀ j, 0 < ω₁ r j := fun j => by
    have : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
    rcases this j s₁.2 with rfl | rfl | rfl
    · exact p1
    · exact p2
    · rw [hω₁ r]; exact mul_pos hr (lt_of_le_of_ne hb₁ (Ne.symm hb))
  have hmem : comb V s₁.1 (ω₁ r) ∈ convexHull ℝ (range (V s₂.1)) := by
    refine (mem_hull_iff _ _).2 ⟨ω₂ r, fun j => ?_, hω₂1 r, by rw [hω₁e, hω₂e, he]⟩
    have : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
    rcases this j s₂.2 with rfl | rfl | rfl
    · exact q1.le
    · exact q2.le
    · rw [hω₂ r]; exact mul_nonneg (le_of_lt hr) hb₂
  exact hne (h.side_ext (((Finset.mem_filter.1 h₁).2).trans (Finset.mem_filter.1 h₂).2.symm)
    (h.eq_of_mem hall (hω₁1 r) hmem).symm)

end IsSpatial

end FloerLinks.Trace

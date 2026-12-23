/-
Closed polygonal paths in a real vector space: their points, triangles, and the circle that
parametrizes a path without self-intersection.
-/
import Canon.Lemmas.Knot.CyclicArcs
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Algebra.Affine

/-!
# Closed polygonal paths

A closed polygonal path through points `v 0, …, v n` of a real vector space is the map
`P (i, s) = (1 - s) • v i + s • v (i + 1)`, the index `i + 1` being taken modulo `n + 1`.  The
lemmas of this file are stated for any map `P` given by this formula, so that they apply to a
definition of the path made elsewhere.

* `Knot.closedPolygon_image`: the points of the path with `0 ≤ s < 1` form the union of the edges.
* `Knot.closedPolygon_triangle_image`, `Knot.closedPolygon_triangle_injOn`: the path through three
  affinely independent points runs once through the union of the three sides.
* `Knot.closedPolygon_exists_circle_embedding`: a path without self-intersection is the image of
  an embedding of the circle.
* `Knot.closedPolygon_vertex_ne`, `Knot.closedPolygon_two_le`: such a path has at least three
  vertices, and consecutive ones are distinct.
* `Knot.closedPolygon_injOn_of_forall_ne`: a path with nondegenerate, pairwise disjoint half-open
  edges has no self-intersection.
* `Knot.closedPolygon_image_ne_segment`, `Knot.closedPolygon_not_subset_sphere`: the points of a
  path without self-intersection do not form a segment and do not lie on a round sphere.
* `Knot.closedPolygon_inter_sphere_finite`: a closed polygonal path meets a round sphere in
  finitely many points.
* `Knot.closedPolygon_of_piecewise_affine`, `Knot.exists_piecewise_affine_of_closedPolygon`: the
  closed polygonal paths without self-intersection are the closed curves that are affine on each
  piece of a finite subdivision and injective but for their end points.
* `Knot.injOn_sigma_prod_iff`, `Knot.image_sigma_prod`: several closed paths taken together.
* `Knot.stickTrefoil`, `Knot.closedPolygon_stickTrefoil_injOn`: a simple closed hexagon in
  Euclidean `3`-space.
-/

open Set

namespace Knot

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The points of a closed polygonal path through `v 0, …, v n`, each edge being run through with
its parameter in `[0, 1)`, form the union of the closed edges `[v i, v (i + 1)]`. -/
theorem closedPolygon_image (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s) :
    P '' (univ ×ˢ Ico (0 : ℝ) 1) = ⋃ i, segment ℝ (v i) (v (i + 1)) := by
  ext x
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_iUnion, Prod.exists,
    segment_eq_image_lineMap]
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨i, s, ⟨hs.1, hs.2.le⟩, (hP i s).symm⟩
  · rintro ⟨i, s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.2 with h | h
    · refine ⟨i + 1, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [hP, h, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    · exact ⟨i, s, ⟨hs.1, h⟩, hP i s⟩

/-- The closed polygonal path through three points `a`, `b`, `c` runs through the union of the
three sides of the triangle. -/
theorem closedPolygon_triangle_image (a b c : E) (P : Fin 3 × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (![a, b, c] i) (![a, b, c] (i + 1)) s) :
    P '' (univ ×ˢ Ico (0 : ℝ) 1) = segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  rw [closedPolygon_image ![a, b, c] P hP]
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Three points `a`, `b`, `c` of a real vector space are affinely independent exactly when the
vectors `b - a` and `c - a` are linearly independent. -/
theorem affineIndependent_triangle_iff (a b c : E) :
    AffineIndependent ℝ ![a, b, c] ↔
      ∀ x y : ℝ, x • (b - a) + y • (c - a) = 0 → x = 0 ∧ y = 0 := by
  constructor
  · intro h x y hxy
    have hsum : ∑ i : Fin 3, ![-(x + y), x, y] i = 0 := by
      simp [Fin.sum_univ_three]
    have hw : (Finset.univ : Finset (Fin 3)).weightedVSub ![a, b, c] ![-(x + y), x, y] = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum a,
        Finset.weightedVSubOfPoint_apply]
      simpa [Fin.sum_univ_three] using hxy
    have h0 := h Finset.univ ![-(x + y), x, y] hsum hw
    exact ⟨by simpa using h0 1 (Finset.mem_univ _), by simpa using h0 2 (Finset.mem_univ _)⟩
  · intro key
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw a,
      Finset.weightedVSubOfPoint_apply] at hsum
    have h12 : w 1 • (b - a) + w 2 • (c - a) = 0 := by
      simpa [Fin.sum_univ_three] using hsum
    obtain ⟨h1, h2⟩ := key _ _ h12
    have h0 : w 0 = 0 := by
      rw [Fin.sum_univ_three] at hw
      linarith
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The closed polygonal path through three points `a`, `b`, `c` such that `b - a` and `c - a`
are linearly independent passes through no point twice. -/
theorem closedPolygon_triangle_injOn_of_forall (a b c : E)
    (key : ∀ x y : ℝ, x • (b - a) + y • (c - a) = 0 → x = 0 ∧ y = 0) (P : Fin 3 × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (![a, b, c] i) (![a, b, c] (i + 1)) s) :
    InjOn P (univ ×ˢ Ico (0 : ℝ) 1) := by
  have aux : ∀ (i j : Fin 3) (s t : ℝ), s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
      (1 - s) • ![a, b, c] i + s • ![a, b, c] (i + 1) =
        (1 - t) • ![a, b, c] j + t • ![a, b, c] (j + 1) → i = j ∧ s = t := by
    intro i j s t hs ht hst
    fin_cases i <;> fin_cases j
    · have h1 : (1 - s) • a + s • b = (1 - t) • a + t • b := by simpa using hst
      have h0 : (s - t) • (b - a) + (0 : ℝ) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      exact ⟨rfl, by linarith [(key _ _ h0).1]⟩
    · exfalso
      have h1 : (1 - s) • a + s • b = (1 - t) • b + t • c := by simpa using hst
      have h0 : (s + t - 1) • (b - a) + (-t) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      have := key _ _ h0
      linarith [hs.2, this.1, this.2]
    · exfalso
      have h1 : (1 - s) • a + s • b = (1 - t) • c + t • a := by simpa using hst
      have h0 : s • (b - a) + (t - 1) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      have := key _ _ h0
      linarith [ht.2, this.1, this.2]
    · exfalso
      have h1 : (1 - s) • b + s • c = (1 - t) • a + t • b := by simpa using hst
      have h0 : (1 - s - t) • (b - a) + s • (c - a) = 0 := by
        linear_combination (norm := module) h1
      have := key _ _ h0
      linarith [ht.2, this.1, this.2]
    · have h1 : (1 - s) • b + s • c = (1 - t) • b + t • c := by simpa using hst
      have h0 : (t - s) • (b - a) + (s - t) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      exact ⟨rfl, by linarith [(key _ _ h0).2]⟩
    · exfalso
      have h1 : (1 - s) • b + s • c = (1 - t) • c + t • a := by simpa using hst
      have h0 : (1 - s) • (b - a) + (s + t - 1) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      have := key _ _ h0
      linarith [hs.2, this.1, this.2]
    · exfalso
      have h1 : (1 - s) • c + s • a = (1 - t) • a + t • b := by simpa using hst
      have h0 : (-t) • (b - a) + (1 - s) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      have := key _ _ h0
      linarith [hs.2, this.1, this.2]
    · exfalso
      have h1 : (1 - s) • c + s • a = (1 - t) • b + t • c := by simpa using hst
      have h0 : (t - 1) • (b - a) + (1 - s - t) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      have := key _ _ h0
      linarith [ht.2, this.1, this.2]
    · have h1 : (1 - s) • c + s • a = (1 - t) • c + t • a := by simpa using hst
      have h0 : (0 : ℝ) • (b - a) + (t - s) • (c - a) = 0 := by
        linear_combination (norm := module) h1
      exact ⟨rfl, by linarith [(key _ _ h0).2]⟩
  rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ ⟨-, ht⟩ hst
  rw [hP, hP, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hst
  obtain ⟨rfl, rfl⟩ := aux i j s t hs ht hst
  rfl

/-- The closed polygonal path through three affinely independent points passes through no point
twice. -/
theorem closedPolygon_triangle_injOn (a b c : E) (h : AffineIndependent ℝ ![a, b, c])
    (P : Fin 3 × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (![a, b, c] i) (![a, b, c] (i + 1)) s) :
    InjOn P (univ ×ˢ Ico (0 : ℝ) 1) :=
  closedPolygon_triangle_injOn_of_forall a b c ((affineIndependent_triangle_iff a b c).1 h) P hP

/-- A closed polygonal path without self-intersection in a Hausdorff topological vector space is
a simple closed curve: the set of its points is the image of a topological embedding of the
circle. -/
theorem closedPolygon_exists_circle_embedding [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [T2Space E] (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ γ : Circle → E, Topology.IsEmbedding γ ∧ range γ = P '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  refine exists_circle_embedding_of_chain P (fun i => ?_) (fun i => ?_) hinj
  · have : (fun s : ℝ => P (i, s)) = fun s : ℝ => (1 - s) • v i + s • v (i + 1) := by
      funext s
      rw [hP, AffineMap.lineMap_apply_module]
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  · rw [hP, hP, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]

/-- Consecutive vertices of a closed polygonal path without self-intersection are distinct. -/
theorem closedPolygon_vertex_ne (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) (i : Fin (n + 1)) : v i ≠ v (i + 1) := by
  intro hv
  have h1 : P (i, 0) = P (i, 1 / 2) := by
    rw [hP, hP, ← hv, AffineMap.lineMap_same, AffineMap.const_apply, AffineMap.const_apply]
  have h2 := hinj (mk_mem_prod (mem_univ _) (by norm_num)) (mk_mem_prod (mem_univ _) (by norm_num)) h1
  have h3 : (0 : ℝ) = 1 / 2 := congrArg Prod.snd h2
  norm_num at h3

/-- A closed polygonal path without self-intersection has at least three vertices. -/
theorem closedPolygon_two_le (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) : 2 ≤ n := by
  by_contra hn
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · exact closedPolygon_vertex_ne v P hP hinj 0 (by simp)
  · have h1 : P (0, 1 / 2) = P (1, 1 / 2) := by
      have h10 : (1 : Fin 2) + 1 = 0 := by decide
      rw [hP, hP]
      simp only [zero_add, h10, AffineMap.lineMap_apply_module]
      module
    have h2 := hinj (mk_mem_prod (mem_univ _) (by norm_num)) (mk_mem_prod (mem_univ _) (by norm_num)) h1
    have h3 : (0 : Fin 2) = 1 := congrArg Prod.fst h2
    exact absurd h3 (by decide)

/-- A closed polygonal path passes through no point twice as soon as no edge is reduced to a
point and any two distinct edges, each taken without its end point, are disjoint. -/
theorem closedPolygon_injOn_of_forall_ne (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hne : ∀ i, v i ≠ v (i + 1))
    (hdisj : ∀ i j, i < j → ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      AffineMap.lineMap (v i) (v (i + 1)) s ≠ AffineMap.lineMap (v j) (v (j + 1)) t) :
    InjOn P (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ ⟨-, ht⟩ hst
  rw [hP, hP] at hst
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd hst (hdisj i j hij s hs t ht)
  · rcases AffineMap.lineMap_eq_lineMap_iff.1 hst with h | h
    · exact absurd h (hne i)
    · rw [h]
  · exact absurd hst.symm (hdisj j i hij t ht s hs)

/-- An affine map carries the closed polygonal path through `v 0, …, v n` to the closed polygonal
path through the images of these points. -/
theorem closedPolygon_affineMap_apply {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F)
    (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s) (Q : Fin (n + 1) × ℝ → F)
    (hQ : ∀ i s, Q (i, s) = AffineMap.lineMap (f (v i)) (f (v (i + 1))) s)
    (p : Fin (n + 1) × ℝ) : Q p = f (P p) := by
  obtain ⟨i, s⟩ := p
  rw [hP, hQ, AffineMap.apply_lineMap]

/-- No closed polygonal path without self-intersection lies on a round sphere of a strictly
convex normed space: the midpoint of an edge is strictly inside the sphere. -/
theorem closedPolygon_not_subset_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] (v : Fin (n + 1) → V) (P : Fin (n + 1) × ℝ → V)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) (c : V) (r : ℝ) :
    ¬ P '' (univ ×ˢ Ico (0 : ℝ) 1) ⊆ Metric.sphere c r := by
  intro hK
  have hne : v 0 ≠ v (0 + 1) := closedPolygon_vertex_ne v P hP hinj 0
  have hmem : ∀ (i : Fin (n + 1)), ∀ s ∈ Ico (0 : ℝ) 1, P (i, s) ∈ Metric.sphere c r :=
    fun i s hs => hK ⟨(i, s), mk_mem_prod (mem_univ _) hs, rfl⟩
  have h0 : v 0 ∈ Metric.sphere c r := by
    have := hmem 0 0 (by norm_num)
    rwa [hP, AffineMap.lineMap_apply_zero] at this
  have h1 : v (0 + 1) ∈ Metric.sphere c r := by
    have := hmem (0 + 1) 0 (by norm_num)
    rwa [hP, AffineMap.lineMap_apply_zero] at this
  have hmid : P (0, 1 / 2) ∈ Metric.sphere c r := hmem 0 (1 / 2) (by norm_num)
  have hopen : P (0, 1 / 2) ∈ openSegment ℝ (v 0) (v (0 + 1)) := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨1 / 2, by norm_num, (hP 0 (1 / 2)).symm⟩
  have hint := (strictConvex_closedBall ℝ c r).openSegment_subset
    (Metric.sphere_subset_closedBall h0) (Metric.sphere_subset_closedBall h1) hne hopen
  have hr : r ≠ 0 := by
    rintro rfl
    rw [Metric.sphere_zero] at h0 h1
    exact hne (h0.trans h1.symm)
  rw [interior_closedBall c hr] at hint
  rw [Metric.mem_sphere] at hmid
  rw [Metric.mem_ball] at hint
  exact absurd hmid hint.ne

section Topology

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- No topological embedding of the circle into a Hausdorff topological vector space has a
straight segment as its image. -/
theorem range_circle_embedding_ne_segment {γ : Circle → E} (hγ : Topology.IsEmbedding γ)
    (a b : E) : range γ ≠ segment ℝ a b := by
  intro hrange
  by_cases hab : a = b
  · subst hab
    rw [segment_same] at hrange
    have h1 : γ 1 = γ (-1) := by
      have h2 : γ 1 ∈ ({a} : Set E) := hrange ▸ mem_range_self _
      have h3 : γ (-1) ∈ ({a} : Set E) := hrange ▸ mem_range_self _
      rw [mem_singleton_iff.1 h2, mem_singleton_iff.1 h3]
    exact Circle.neg_ne_self 1 (hγ.injective h1).symm
  · let ℓ : Icc (0 : ℝ) 1 → E := fun s => AffineMap.lineMap a b (s : ℝ)
    have hℓ_cont : Continuous ℓ := by
      have : ℓ = fun s : Icc (0 : ℝ) 1 => (1 - (s : ℝ)) • a + (s : ℝ) • b := by
        funext s
        simp [ℓ, AffineMap.lineMap_apply_module]
      rw [this]
      fun_prop
    have hℓ_inj : Function.Injective ℓ := by
      intro s t hst
      rcases AffineMap.lineMap_eq_lineMap_iff.1 hst with h | h
      · exact absurd h hab
      · exact Subtype.ext h
    have hℓ_emb : Topology.IsEmbedding ℓ := (hℓ_cont.isClosedEmbedding hℓ_inj).isEmbedding
    have hℓ_range : range ℓ = segment ℝ a b := by
      rw [segment_eq_image_lineMap]
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s, s.2, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨s, hs⟩, rfl⟩
    have hmem : ∀ z, γ z ∈ range ℓ := fun z => hℓ_range ▸ hrange ▸ mem_range_self z
    choose g hg using hmem
    have hg_cont : Continuous g := by
      rw [hℓ_emb.continuous_iff]
      have : ℓ ∘ g = γ := funext hg
      rw [this]
      exact hγ.continuous
    have hg_inj : Function.Injective g := by
      intro z w hzw
      apply hγ.injective
      rw [← hg z, ← hg w, hzw]
    exact Circle.not_injective_of_continuous_real
      (f := fun z => ((g z : Icc (0 : ℝ) 1) : ℝ)) (continuous_subtype_val.comp hg_cont)
      (Subtype.val_injective.comp hg_inj)

/-- The points of a closed polygonal path without self-intersection never form a straight
segment. -/
theorem closedPolygon_image_ne_segment (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) (a b : E) :
    P '' (univ ×ˢ Ico (0 : ℝ) 1) ≠ segment ℝ a b := by
  obtain ⟨γ, hγ, hrange⟩ := closedPolygon_exists_circle_embedding v P hP hinj
  rw [← hrange]
  exact range_circle_embedding_ne_segment hγ a b

end Topology

/-! ### Round spheres -/

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

/-- On a line, the point of a parameter lying strictly between two others lies strictly between
the two corresponding points. -/
theorem lineMap_mem_openSegment {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E)
    {s₁ s₂ s₃ : ℝ} (h₁₂ : s₁ < s₂) (h₂₃ : s₂ < s₃) :
    AffineMap.lineMap a b s₂ ∈
      openSegment ℝ (AffineMap.lineMap a b s₁ : E) (AffineMap.lineMap a b s₃) := by
  have h13 : 0 < s₃ - s₁ := by linarith
  refine ⟨(s₃ - s₂) / (s₃ - s₁), (s₂ - s₁) / (s₃ - s₁), div_pos (by linarith) h13,
    div_pos (by linarith) h13, ?_, ?_⟩
  · field_simp
    ring
  · simp only [AffineMap.lineMap_apply_module]
    match_scalars <;> field_simp <;> ring

/-- Three distinct points of a line do not all lie on one round sphere of a strictly convex
normed space: the middle one is strictly inside. -/
theorem lineMap_not_mem_sphere (a b c : V) (r : ℝ) {s₁ s₂ s₃ : ℝ} (h₁₂ : s₁ < s₂) (h₂₃ : s₂ < s₃)
    (hab : a ≠ b) (h1 : AffineMap.lineMap a b s₁ ∈ Metric.sphere c r)
    (h3 : AffineMap.lineMap a b s₃ ∈ Metric.sphere c r) :
    AffineMap.lineMap a b s₂ ∉ Metric.sphere c r := by
  intro h2
  have hne : (AffineMap.lineMap a b s₁ : V) ≠ AffineMap.lineMap a b s₃ := by
    intro h
    rcases AffineMap.lineMap_eq_lineMap_iff.1 h with h | h
    · exact hab h
    · linarith
  have hint := (strictConvex_closedBall ℝ c r).openSegment_subset
    (Metric.sphere_subset_closedBall h1) (Metric.sphere_subset_closedBall h3) hne
    (lineMap_mem_openSegment a b h₁₂ h₂₃)
  have hr : r ≠ 0 := by
    rintro rfl
    rw [Metric.sphere_zero] at h1 h3
    exact hne (h1.trans h3.symm)
  rw [interior_closedBall c hr, Metric.mem_ball] at hint
  rw [Metric.mem_sphere] at h2
  exact absurd h2 hint.ne

/-- A straight segment meets a round sphere of a strictly convex normed space in finitely many
points (at most two). -/
theorem finite_segment_inter_sphere (a b c : V) (r : ℝ) :
    (segment ℝ a b ∩ Metric.sphere c r).Finite := by
  by_cases hab : a = b
  · subst hab
    rw [segment_same]
    exact (finite_singleton a).subset inter_subset_left
  by_cases h : ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ AffineMap.lineMap a b s₁ ∈ Metric.sphere c r ∧
      AffineMap.lineMap a b s₂ ∈ Metric.sphere c r
  · obtain ⟨s₁, s₂, h12, h1, h2⟩ := h
    refine ((finite_singleton (AffineMap.lineMap a b s₁ : V)).insert
      (AffineMap.lineMap a b s₂)).subset ?_
    rintro x ⟨hx, hxs⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, -, rfl⟩ := hx
    rcases lt_trichotomy s s₁ with hs | hs | hs
    · exact absurd h1 (lineMap_not_mem_sphere a b c r hs h12 hab hxs h2)
    · rw [hs]
      exact Or.inr rfl
    · rcases lt_trichotomy s s₂ with hs' | hs' | hs'
      · exact absurd hxs (lineMap_not_mem_sphere a b c r hs hs' hab h1 h2)
      · rw [hs']
        exact Or.inl rfl
      · exact absurd h2 (lineMap_not_mem_sphere a b c r h12 hs' hab h1 hxs)
  · refine Set.Subsingleton.finite ?_
    rintro x ⟨hx, hxs⟩ y ⟨hy, hys⟩
    rw [segment_eq_image_lineMap] at hx hy
    obtain ⟨s, -, rfl⟩ := hx
    obtain ⟨t, -, rfl⟩ := hy
    rcases lt_trichotomy s t with hst | hst | hst
    · exact absurd ⟨s, t, hst, hxs, hys⟩ h
    · rw [hst]
    · exact absurd ⟨t, s, hst, hys, hxs⟩ h

/-- A closed polygonal path meets a round sphere of a strictly convex normed space in finitely
many points. -/
theorem closedPolygon_inter_sphere_finite {n : ℕ} (v : Fin (n + 1) → V)
    (P : Fin (n + 1) × ℝ → V)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s) (c : V) (r : ℝ) :
    (P '' (univ ×ˢ Ico (0 : ℝ) 1) ∩ Metric.sphere c r).Finite := by
  rw [closedPolygon_image v P hP, iUnion_inter]
  exact finite_iUnion fun i => finite_segment_inter_sphere _ _ c r

end Sphere

/-! ### Piecewise affine closed curves -/

/-- Every point of `[t 0, t (n + 1))` lies in exactly one piece `[t i, t (i + 1))` of a
subdivision `t 0 < t 1 < … < t (n + 1)`. -/
theorem exists_mem_Ico_of_strictMono (t : Fin (n + 2) → ℝ) {x : ℝ}
    (hx : x ∈ Ico (t 0) (t (Fin.last (n + 1)))) :
    ∃ i : Fin (n + 1), x ∈ Ico (t i.castSucc) (t i.succ) := by
  classical
  have hS : (Finset.univ.filter fun k : Fin (n + 2) => t k ≤ x).Nonempty :=
    ⟨0, by simp [hx.1]⟩
  obtain ⟨hk1, hk2⟩ : t ((Finset.univ.filter fun k : Fin (n + 2) => t k ≤ x).max' hS) ≤ x ∧
      ∀ j : Fin (n + 2), t j ≤ x → j ≤ (Finset.univ.filter fun k : Fin (n + 2) => t k ≤ x).max' hS :=
    ⟨by simpa using Finset.max'_mem _ hS, fun j hj => Finset.le_max' _ j (by simp [hj])⟩
  set k := (Finset.univ.filter fun k : Fin (n + 2) => t k ≤ x).max' hS
  have hlast : k ≠ Fin.last (n + 1) := by
    intro h
    rw [h] at hk1
    exact absurd hx.2 (not_lt.2 hk1)
  have hlt : (k : ℕ) < n + 1 := Fin.val_lt_last hlast
  refine ⟨⟨k, hlt⟩, ?_, ?_⟩
  · have : (⟨k, hlt⟩ : Fin (n + 1)).castSucc = k := Fin.ext rfl
    rw [this]
    exact hk1
  · by_contra hcon
    have h1 := hk2 _ (not_lt.1 hcon)
    have h2 : ((⟨k, hlt⟩ : Fin (n + 1)).succ : ℕ) ≤ (k : ℕ) := h1
    simp at h2

/-- A closed curve `γ` that is affine on each piece of a subdivision `t 0 < t 1 < … < t (n + 1)`,
injective on `[t 0, t (n + 1))` and takes the same value at both ends runs through the closed
polygonal path with the vertices `γ (t 0), …, γ (t n)`: this path has no self-intersection, and
its points are those of the curve. -/
theorem closedPolygon_of_piecewise_affine (t : Fin (n + 2) → ℝ) (ht : StrictMono t) (γ : ℝ → E)
    (hclosed : γ (t 0) = γ (t (Fin.last (n + 1))))
    (hinj : InjOn γ (Ico (t 0) (t (Fin.last (n + 1)))))
    (haff : ∀ i : Fin (n + 1), ∀ s ∈ Icc (0 : ℝ) 1,
      γ (AffineMap.lineMap (t i.castSucc) (t i.succ) s) =
        AffineMap.lineMap (γ (t i.castSucc)) (γ (t i.succ)) s)
    (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) =
      AffineMap.lineMap (γ (t i.castSucc)) (γ (t (i + 1).castSucc)) s) :
    InjOn P (univ ×ˢ Ico (0 : ℝ) 1) ∧
      P '' (univ ×ˢ Ico (0 : ℝ) 1) = γ '' Icc (t 0) (t (Fin.last (n + 1))) := by
  -- the end of each piece is the start of the next one, cyclically
  have hnext : ∀ i : Fin (n + 1), γ (t (i + 1).castSucc) = γ (t i.succ) := by
    intro i
    by_cases hi : i = Fin.last n
    · subst hi
      have h1 : (Fin.last n + 1 : Fin (n + 1)) = 0 := by simp
      rw [h1]
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := by simp
      rw [h2]
      simpa using hclosed
    · have hlt : (i : ℕ) < n := Fin.val_lt_last hi
      have h1 : (i + 1).castSucc = i.succ := by
        apply Fin.ext
        simp [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)]
      rw [h1]
  have hlen : ∀ i : Fin (n + 1), t i.castSucc < t i.succ := fun i =>
    ht Fin.castSucc_lt_succ
  have hmem : ∀ (i : Fin (n + 1)) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
      AffineMap.lineMap (t i.castSucc) (t i.succ) s ∈ Ico (t i.castSucc) (t i.succ) := by
    intro i s hs
    rw [AffineMap.lineMap_apply_ring']
    constructor
    · nlinarith [hs.1, hlen i]
    · nlinarith [hs.2, hlen i]
  have hsub : ∀ i : Fin (n + 1),
      Ico (t i.castSucc) (t i.succ) ⊆ Ico (t 0) (t (Fin.last (n + 1))) := by
    intro i x hx
    exact ⟨(ht.monotone (Fin.zero_le _)).trans hx.1, hx.2.trans_le (ht.monotone (Fin.le_last _))⟩
  have hPγ : ∀ (i : Fin (n + 1)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      P (i, s) = γ (AffineMap.lineMap (t i.castSucc) (t i.succ) s) := by
    intro i s hs
    rw [hP, hnext, haff i s hs]
  constructor
  · rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, s'⟩ ⟨-, hs'⟩ h
    have hs1 : s ∈ Ico (0 : ℝ) 1 := hs
    have hs1' : s' ∈ Ico (0 : ℝ) 1 := hs'
    rw [hPγ i s ⟨hs1.1, hs1.2.le⟩, hPγ j s' ⟨hs1'.1, hs1'.2.le⟩] at h
    have h1 := hmem i s hs1
    have h2 := hmem j s' hs1'
    have h3 := hinj (hsub i h1) (hsub j h2) h
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heq | hlt
      · exfalso
        have : t i.succ ≤ t j.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hlt)
        linarith [h1.2, h2.1]
      · exact heq
      · exfalso
        have : t j.succ ≤ t i.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hlt)
        linarith [h1.1, h2.2]
    subst hij
    rcases AffineMap.lineMap_eq_lineMap_iff.1 h3 with h4 | h4
    · exact absurd h4 (hlen i).ne
    · rw [h4]
  · ext x
    constructor
    · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      have hs1 : s ∈ Ico (0 : ℝ) 1 := hs
      rw [hPγ i s ⟨hs1.1, hs1.2.le⟩]
      have h1 := hsub i (hmem i s hs1)
      exact ⟨_, ⟨h1.1, h1.2.le⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases eq_or_lt_of_le hy.2 with h | h
      · refine ⟨(0, 0), mk_mem_prod (mem_univ _) (by norm_num), ?_⟩
        rw [hP, AffineMap.lineMap_apply_zero, h]
        simpa using hclosed
      · obtain ⟨i, hi⟩ := exists_mem_Ico_of_strictMono t (x := y) ⟨hy.1, h⟩
        have hpos : 0 < t i.succ - t i.castSucc := sub_pos.2 (hlen i)
        refine ⟨(i, (y - t i.castSucc) / (t i.succ - t i.castSucc)),
          mk_mem_prod (mem_univ _) ⟨div_nonneg (sub_nonneg.2 hi.1) hpos.le, ?_⟩, ?_⟩
        · rw [div_lt_one hpos]
          linarith [hi.2]
        · rw [hPγ i _ ⟨div_nonneg (sub_nonneg.2 hi.1) hpos.le, ?_⟩]
          · congr 1
            rw [AffineMap.lineMap_apply_ring']
            field_simp
            ring
          · rw [div_le_one hpos]
            linarith [hi.2]

/-- A closed polygonal path without self-intersection is run through by a closed curve that is
affine on each of the intervals `[0, 1], [1, 2], …, [n, n + 1]`, injective on `[0, n + 1)`, and
takes the same value at `0` and at `n + 1`. -/
theorem exists_piecewise_affine_of_closedPolygon (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ (t : Fin (n + 2) → ℝ) (γ : ℝ → E), StrictMono t ∧
      γ (t 0) = γ (t (Fin.last (n + 1))) ∧ InjOn γ (Ico (t 0) (t (Fin.last (n + 1)))) ∧
      (∀ i : Fin (n + 1), ∀ s ∈ Icc (0 : ℝ) 1,
        γ (AffineMap.lineMap (t i.castSucc) (t i.succ) s) =
          AffineMap.lineMap (γ (t i.castSucc)) (γ (t i.succ)) s) ∧
      γ '' Icc (t 0) (t (Fin.last (n + 1))) = P '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  have hglue : ∀ i, P (i, 1) = P (i + 1, 0) := by
    intro i
    rw [hP, hP, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  have h0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
  have hlast : ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = n + 1 := rfl
  refine ⟨fun k => ((k : ℕ) : ℝ), chainCurve P, fun a b h => Nat.cast_lt.2 h, ?_, ?_, ?_, ?_⟩
  · simp only [h0, hlast, Nat.cast_zero]
    exact chainCurve_zero_eq P
  · simp only [h0, hlast, Nat.cast_zero]
    exact injOn_chainCurve P hinj
  · intro i s hs
    have hcs : ((i.castSucc : Fin (n + 2)) : ℕ) = i := rfl
    have hsucc : (((i.succ : Fin (n + 2)) : ℕ) : ℝ) = (i : ℕ) + 1 := by simp
    simp only [hcs, hsucc]
    have e1 : chainCurve P (AffineMap.lineMap ((i : ℕ) : ℝ) ((i : ℕ) + 1) s) = P (i, s) := by
      rw [chainCurve_eq_on_Icc P hglue i]
      · congr 2
        rw [AffineMap.lineMap_apply_ring']
        ring
      · rw [AffineMap.lineMap_apply_ring']
        constructor
        · nlinarith [hs.1]
        · nlinarith [hs.2]
    have e2 : chainCurve P ((i : ℕ) : ℝ) = v i := by
      rw [chainCurve_eq_on_Icc P hglue i ⟨le_rfl, by linarith⟩, sub_self, hP,
        AffineMap.lineMap_apply_zero]
    have e3 : chainCurve P (((i : ℕ) : ℝ) + 1) = v (i + 1) := by
      rw [chainCurve_eq_on_Icc P hglue i ⟨by linarith, le_rfl⟩, add_sub_cancel_left, hP,
        AffineMap.lineMap_apply_one]
    rw [e1, e2, e3, hP]
  · simp only [h0, hlast, Nat.cast_zero]
    rw [← image_chainCurve P]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases eq_or_lt_of_le hy.2 with h | h
      · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
        rw [h]
        exact chainCurve_zero_eq P
      · exact ⟨y, ⟨hy.1, h⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩

/-! ### Several closed paths -/

/-- A family of maps `P j`, each defined on pairs of an index and a real parameter, taken
together as one map: it is injective on the pairs with parameter in `S` exactly when each `P j`
is, and the images of the `P j` are pairwise disjoint. -/
theorem injOn_sigma_prod_iff {X : Type*} {k : ℕ} {m : Fin k → ℕ}
    (P : (j : Fin k) → Fin (m j + 1) × ℝ → X) (S : Set ℝ) :
    InjOn (fun p : (Σ j : Fin k, Fin (m j + 1)) × ℝ => P p.1.1 (p.1.2, p.2)) (univ ×ˢ S) ↔
      (∀ j, InjOn (P j) (univ ×ˢ S)) ∧
        Pairwise (Function.onFun Disjoint fun j => P j '' (univ ×ˢ S)) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j j' hjj' => ?_⟩
    · rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨i', s'⟩ ⟨-, hs'⟩ hp
      have h1 := h (x₁ := (⟨j, i⟩, s)) (mk_mem_prod (mem_univ _) hs) (x₂ := (⟨j, i'⟩, s'))
        (mk_mem_prod (mem_univ _) hs') hp
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      rw [eq_of_heq (Sigma.mk.inj h2).2, h3]
    · rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩ ⟨⟨i', s'⟩, ⟨-, hs'⟩, hp⟩
      have h1 := h (x₁ := (⟨j', i'⟩, s')) (mk_mem_prod (mem_univ _) hs') (x₂ := (⟨j, i⟩, s))
        (mk_mem_prod (mem_univ _) hs) hp
      exact hjj' (Sigma.mk.inj (Prod.mk.inj h1).1).1.symm
  · rintro ⟨hinj, hd⟩ ⟨⟨j, i⟩, s⟩ ⟨-, hs⟩ ⟨⟨j', i'⟩, s'⟩ ⟨-, hs'⟩ hp
    have hs1 : s ∈ S := hs
    have hs1' : s' ∈ S := hs'
    have hp' : P j (i, s) = P j' (i', s') := hp
    have hjj' : j = j' := by
      by_contra hne
      exact (hd hne).le_bot ⟨⟨(i, s), mk_mem_prod (mem_univ _) hs1, rfl⟩,
        ⟨(i', s'), mk_mem_prod (mem_univ _) hs1', hp'.symm⟩⟩
    subst hjj'
    have h1 := hinj j (mk_mem_prod (mem_univ _) hs1) (mk_mem_prod (mem_univ _) hs1') hp'
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    rw [h2, h3]

/-- The image of a family of maps `P j`, taken together as one map, is the union of the images
of the `P j`. -/
theorem image_sigma_prod {X : Type*} {k : ℕ} {m : Fin k → ℕ}
    (P : (j : Fin k) → Fin (m j + 1) × ℝ → X) (S : Set ℝ) :
    (fun p : (Σ j : Fin k, Fin (m j + 1)) × ℝ => P p.1.1 (p.1.2, p.2)) '' (univ ×ˢ S) =
      ⋃ j, P j '' (univ ×ˢ S) := by
  ext x
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_iUnion, Prod.exists, Sigma.exists]

/-! ### A hexagon in space

The trefoil knot can be drawn with six straight edges.  Here are six such vertices with integer
coordinates; the closed polygonal path through them passes through no point twice.  That the
hexagon is knotted is not proved here; the name only records how the points were chosen. -/

/-- The six vertices of a closed hexagon in Euclidean `3`-space: the points `(-1, 1, 0)`,
`(0, 0, 1)`, `(1, 0, -1)`, `(0, 1, 0)`, `(0, -1, 1)`, `(1, 0, 0)`, in this order.  The cyclic
permutation of the coordinates moves each vertex two places on. -/
def stickTrefoil : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[-1, 1, 0], !₂[0, 0, 1], !₂[1, 0, -1], !₂[0, 1, 0], !₂[0, -1, 1], !₂[1, 0, 0]]

/-- The closed polygonal path through the six points `Knot.stickTrefoil` passes through no point
twice. -/
theorem closedPolygon_stickTrefoil_injOn (P : Fin 6 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (stickTrefoil i) (stickTrefoil (i + 1)) s) :
    InjOn P (univ ×ˢ Ico (0 : ℝ) 1) := by
  refine closedPolygon_injOn_of_forall_ne stickTrefoil P hP ?_ ?_
  · intro i h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    fin_cases i <;> simp [stickTrefoil] at h0 h1 h2
  · intro i j hij s hs t ht h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (simp [stickTrefoil, AffineMap.lineMap_apply] at h0 h1 h2; linarith)

end Knot

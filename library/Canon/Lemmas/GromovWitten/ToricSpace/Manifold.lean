/-
The toric threefold of a triangulation as a complex manifold.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The toric threefold of a triangulation as a complex manifold

The coordinates of the chart of a triangle are monomials in those of another one. So the charts make
the toric threefold a complex manifold. It is Hausdorff, as there is a strictly convex height
function.

## Main definitions

* `GromovWitten.ToricTriangulation.chart`: the chart of a triangle.

## Main results

* the instances `ChartedSpace (Fin 3 → ℂ) X.ComplexPoints`, `IsManifold` and `T2Space`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- A monomial in the homogeneous coordinates of a point of the chart of a triangle. -/
theorem prod_chartPoint_zpow (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) (m : ℤ × ℤ → ℤ) :
    ∏ p, (X.chartPoint σ u).1 p ^ m p.1 = ∏ j, u j ^ m (X.vertex σ j) := by
  refine (prod_triangle σ (fun p => Function.extend (X.vertex σ) u 1 p ^ m p) fun p hp => ?_).trans
    (by simp only [(X.vertex_injective σ).extend_apply])
  rw [Function.extend_apply' _ _ _ hp, Pi.one_apply, one_zpow]

/-- The chart of a triangle: the coordinates at its vertices. -/
def chart (σ : Fin X.numTriangles) : OpenPartialHomeomorph X.ComplexPoints (Fin 3 → ℂ) :=
  ((isOpenEmbedding_chartMap σ).toOpenPartialHomeomorph _).symm

@[simp]
theorem chart_source (σ : Fin X.numTriangles) : (chart σ).source = X.piece (range (X.vertex σ)) :=
  ((isOpenEmbedding_chartMap σ).toOpenPartialHomeomorph_target _).trans (range_chartMap σ)

@[simp]
theorem chart_symm_apply (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) :
    (chart σ).symm u = X.chartMap σ u :=
  rfl

@[simp]
theorem chart_chartMap (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) : chart σ (X.chartMap σ u) = u :=
  (isOpenEmbedding_chartMap σ).toOpenPartialHomeomorph_left_inv _

theorem chartMap_chart {σ : Fin X.numTriangles} {x : X.ComplexPoints}
    (h : x ∈ X.piece (range (X.vertex σ))) : X.chartMap σ (chart σ x) = x :=
  (isOpenEmbedding_chartMap σ).toOpenPartialHomeomorph_right_inv _ (range_chartMap σ ▸ h)

theorem chart_point {σ : Fin X.numTriangles} {z : X.coxSet}
    (h : ∀ p : X.Vertex, p.1 ∉ range (X.vertex σ) → z.1 p ≠ 0) :
    chart σ (point z) = X.coordinate σ z.1 := by
  rw [← chartMap_coordinate σ z h, chart_chartMap]

theorem exists_mem_piece (x : X.ComplexPoints) : ∃ σ, x ∈ X.piece (range (X.vertex σ)) :=
  mem_iUnion.1 (iUnion_piece.symm ▸ mem_univ x)

instance : ChartedSpace (Fin 3 → ℂ) X.ComplexPoints where
  atlas := range chart
  chartAt x := chart (exists_mem_piece x).choose
  mem_chart_source x := chart_source (X := X) _ ▸ (exists_mem_piece x).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The transition maps are monomials. -/
theorem chart_chartMap_apply {σ τ : Fin X.numTriangles} {u : Fin 3 → ℂ}
    (h : ∀ j, X.vertex σ j ∉ range (X.vertex τ) → u j ≠ 0) (i : Fin 3) :
    chart τ (X.chartMap σ u) i = ∏ j, u j ^ X.bary τ i (X.vertex σ j) := by
  rw [chartMap, chart_point (point_mem_piece.1 (chartMap_mem_piece.2 h))]
  exact prod_chartPoint_zpow σ u _

theorem contDiffOn_chart_chartMap (σ τ : Fin X.numTriangles) :
    ContDiffOn ℂ ω (chart τ ∘ X.chartMap σ)
      {u | ∀ j, X.vertex σ j ∉ range (X.vertex τ) → u j ≠ 0} := by
  refine (contDiffOn_pi.2 fun i => contDiffOn_prod (t := Finset.univ)
    (f := fun j (u : Fin 3 → ℂ) => u j ^ X.bary τ i (X.vertex σ j)) fun j _ => ?_).congr fun u hu =>
      funext (chart_chartMap_apply hu)
  intro u hu
  have h1 : ContDiffAt ℂ ω (fun u : Fin 3 → ℂ => u j) u := contDiffAt_apply _ _ _ _
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hj : X.vertex σ j ∈ range (X.vertex τ)
  · obtain ⟨k, hk⟩ := hj
    rw [← hk, bary_vertex]
    split_ifs
    · simpa using h1
    · simpa using contDiffAt_const
  · exact (h1.analyticAt.zpow (hu j hj)).contDiffAt

instance : IsManifold 𝓘(ℂ, Fin 3 → ℂ) ω X.ComplexPoints := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  refine (contDiffOn_chart_chartMap σ τ).mono fun u hu => chartMap_mem_piece.1 ?_
  have h : X.chartMap σ u ∈ (chart τ).source := hu.1.2
  rwa [chart_source] at h

/-- The inverse of the chart of a triangle is holomorphic. -/
theorem mdifferentiable_chartMap (σ : Fin X.numTriangles) :
    MDifferentiable 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) (X.chartMap σ) :=
  fun _ => mdifferentiableAt_atlas_symm (e := chart σ) (mem_range_self σ) (mem_univ _)

/-- The chart of a triangle is holomorphic. -/
theorem mdifferentiableAt_chart {σ : Fin X.numTriangles} {x : X.ComplexPoints}
    (h : x ∈ X.piece (range (X.vertex σ))) :
    MDifferentiableAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) (chart σ) x :=
  mdifferentiableAt_atlas (mem_range_self σ) (chart_source (X := X) σ ▸ h)

/-- A rational function on the toric threefold: a monomial of degree zero in the homogeneous
coordinates. -/
def character (a b c : ℤ) : X.ComplexPoints → ℂ :=
  Quotient.lift (fun z : X.coxSet => ∏ p, z.1 p ^ (a * p.1.1 + b * p.1.2 + c)) <| by
    rintro z w ⟨t, ht, h⟩
    simp only [h, mul_zpow, Finset.prod_mul_distrib]
    have h1 := congrArg Units.val (prod_zpow_of_mem ht a b c)
    rw [Units.coe_prod, Units.val_one] at h1
    simp only [Units.val_zpow_eq_zpow_val] at h1
    rw [h1, one_mul]

theorem character_chartMap (a b c : ℤ) (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) :
    character a b c (X.chartMap σ u) =
      ∏ j, u j ^ (a * (X.vertex σ j).1 + b * (X.vertex σ j).2 + c) :=
  prod_chartPoint_zpow σ u fun q => a * q.1 + b * q.2 + c

/-- A monomial is continuous on the chart of a triangle at whose vertices its exponents are not
negative. -/
theorem continuousOn_character {a b c : ℤ} {σ : Fin X.numTriangles}
    (h : ∀ j, 0 ≤ a * (X.vertex σ j).1 + b * (X.vertex σ j).2 + c) :
    ContinuousOn (character a b c) (X.piece (range (X.vertex σ))) := by
  rw [← range_chartMap, ← image_univ,
    (isOpenEmbedding_chartMap σ).isInducing.continuousOn_image_iff, continuousOn_univ]
  refine (continuous_finsetProd (f := fun j (u : Fin 3 → ℂ) => u j ^
    (a * (X.vertex σ j).1 + b * (X.vertex σ j).2 + c)) Finset.univ fun j _ => ?_).congr fun u =>
      (character_chartMap a b c σ u).symm
  exact (continuous_apply j).zpow₀ _ fun _ => .inr (h j)

/-- The toric threefold is Hausdorff: the monomial of the difference of the affine functions of two
triangles separates the points of their charts. -/
instance : T2Space X.ComplexPoints := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨σ, hx⟩ := exists_mem_piece x
  obtain ⟨τ, hy⟩ := exists_mem_piece y
  by_cases hyσ : y ∈ X.piece (range (X.vertex σ))
  · have h := (chart σ).injOn.ne (by rwa [chart_source]) (by rwa [chart_source]) hxy
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation h
    refine ⟨_, _, (chart σ).isOpen_inter_preimage hU, (chart σ).isOpen_inter_preimage hV,
      ⟨by rwa [chart_source], hxU⟩, ⟨by rwa [chart_source], hyV⟩, ?_⟩
    exact (hUV.preimage _).mono inter_subset_right inter_subset_right
  obtain ⟨h, hh⟩ := X.exists_height
  obtain ⟨a, b, c, hσ, hσ'⟩ := hh σ
  obtain ⟨a', b', c', hτ, hτ'⟩ := hh τ
  -- the monomial has positive exponents at the vertices of the first triangle off the second one
  have key {σ τ : Fin X.numTriangles} {a b c a' b' c' : ℤ}
      (hσ : ∀ i, a * (X.vertex σ i).1 + b * (X.vertex σ i).2 + c = h (X.vertex σ i))
      (hτ : ∀ i, a' * (X.vertex τ i).1 + b' * (X.vertex τ i).2 + c' = h (X.vertex τ i))
      (hτ' : ∀ σ j, X.vertex σ j ∉ range (X.vertex τ) →
        a' * (X.vertex σ j).1 + b' * (X.vertex σ j).2 + c' < h (X.vertex σ j)) (j : Fin 3) :
      0 ≤ (a - a') * (X.vertex σ j).1 + (b - b') * (X.vertex σ j).2 + (c - c') ∧
        (X.vertex σ j ∉ range (X.vertex τ) →
          0 < (a - a') * (X.vertex σ j).1 + (b - b') * (X.vertex σ j).2 + (c - c')) := by
    have h1 := hσ j
    have h2 (hj : X.vertex σ j ∉ range (X.vertex τ)) := hτ' σ j hj
    refine ⟨?_, fun hj => by linarith [h2 hj]⟩
    by_cases hj : X.vertex σ j ∈ range (X.vertex τ)
    · obtain ⟨k, hk⟩ := hj
      have h3 := hτ k
      rw [hk] at h3
      linarith
    · linarith [h2 hj]
  have hf := continuousOn_character fun j => (key hσ hτ hτ' j).1
  have hg := continuousOn_character fun j => (key hτ hσ hσ' j).1
  set f : X.ComplexPoints → ℂ := character (a - a') (b - b') (c - c')
  set g : X.ComplexPoints → ℂ := character (a' - a) (b' - b) (c' - c)
  have hgy : g y = 0 := by
    rw [← range_chartMap] at hy
    obtain ⟨u, rfl⟩ := hy
    rw [chartMap_mem_piece] at hyσ
    push Not at hyσ
    obtain ⟨j, hj, hu⟩ := hyσ
    refine (character_chartMap _ _ _ τ u).trans (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [hu, zero_zpow _ ((key hτ hσ hσ' j).2 hj).ne']
  have hfg (z) (h1 : z ∈ X.piece (range (X.vertex σ))) (h2 : z ∈ X.piece (range (X.vertex τ))) :
      f z * g z = 1 := by
    rw [← range_chartMap] at h1
    obtain ⟨u, rfl⟩ := h1
    rw [chartMap_mem_piece] at h2
    refine (congrArg₂ _ (character_chartMap _ _ _ σ u) (character_chartMap _ _ _ σ u)).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : X.vertex σ j ∈ range (X.vertex τ)
    · obtain ⟨k, hk⟩ := hj
      have h3 := hσ j
      have h4 := hτ k
      rw [hk] at h4
      rw [show (a - a') * (X.vertex σ j).1 + (b - b') * (X.vertex σ j).2 + (c - c') = 0 by linarith,
        show (a' - a) * (X.vertex σ j).1 + (b' - b) * (X.vertex σ j).2 + (c' - c) = 0 by linarith]
      simp
    · rw [← zpow_add₀ (h2 j hj)]
      exact (congrArg (u j ^ ·) (by ring)).trans (zpow_zero _)
  have hR : 0 < ‖f x‖ + 1 := by positivity
  refine ⟨_, _, hf.isOpen_inter_preimage (isOpen_piece _) (t := Metric.ball 0 (‖f x‖ + 1))
      Metric.isOpen_ball, hg.isOpen_inter_preimage (isOpen_piece _)
        (t := Metric.ball 0 (‖f x‖ + 1)⁻¹) Metric.isOpen_ball,
    ⟨hx, by simp⟩, ⟨hy, by simpa [hgy] using hR⟩, disjoint_left.2 ?_⟩
  rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
  have h5 := congrArg norm (hfg z h1 h3)
  rw [mem_preimage, mem_ball_zero_iff] at h2 h4
  rw [norm_mul, norm_one] at h5
  have h6 := mul_lt_mul'' h2 h4 (norm_nonneg _) (norm_nonneg _)
  rw [h5, mul_inv_cancel₀ hR.ne'] at h6
  exact h6.false

end GromovWitten.ToricTriangulation

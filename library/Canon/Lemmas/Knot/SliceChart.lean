/-
Charts of `ℝ⁴` adapted to the closed unit ball and to a surface: what such charts cannot do.
-/
import Canon.Lemmas.Knot.BallChart
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.FlatDisc
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Obstructions to charts adapted to the ball and to a surface

A surface properly embedded in the closed unit ball of `ℝ⁴` is described by charts of `ℝ⁴` that
carry the ball to a half-space `y₀ ≥ 0` and the surface to a half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0`.
The lemmas of this file say what follows from the existence of such a chart, and show that charts
of a slightly different shape, or charts at a point where the surface is tangent to the unit
sphere, do not exist.

## Main statements

* `HasDerivAt.nonneg_of_eventually_le_nhdsGT`, `HasDerivAt.eq_zero_of_eventually_eq_nhdsGT`: the
  derivative at a point of a real function with a sign condition just to the right of the point.
* `Knot.false_of_chart_opposite_sides`: the ball and a subset of it cannot go to opposite sides of
  the hyperplane `y₀ = 0`.
* `Knot.false_of_chart_plane_to_hyperplane`: a subset of a plane cannot be flattened onto a piece
  of a half-hyperplane, by comparing the derivative of the inverse chart with the dimensions.
* `Knot.false_of_chart_plane_at_sphere`: at a point of the unit sphere the surface cannot go onto
  a piece of a whole plane.
* `Knot.fderiv_chart_apply_zero_eq_zero_of_inner_eq_zero`: the derivative of the chart at a point
  of the unit sphere sends the tangent space of the sphere to the hyperplane `y₀ = 0`.
* `Knot.false_of_chart_tangent`: there is no chart at a point where the surface is tangent to the
  unit sphere.

## The tangent disc

The half `x₂ ≥ 0` of the ellipsoid `x₀² + x₁² + 2 x₂² = 1` of the hyperplane `x₃ = 0` of `ℝ⁴` is
a smooth disc in the closed unit ball.  It meets the unit sphere exactly in the great circle
`unknot.toSphere`, as the flat disc does, but it touches the sphere along this circle instead of
crossing it, so it is not properly embedded in the ball in the sense of charts adapted to the ball.

* `Knot.tangentDisc`: the disc;
* `Knot.tangentDisc_inter_sphere`: it meets the sphere in the great circle;
* `Knot.isOfType_tangentDisc`: it is a surface of genus zero with one boundary circle;
* `Knot.not_exists_chart_tangentDisc`: it has no chart adapted to the ball at `(1, 0, 0, 0)`.

## The cone on a knot

The cone on a knot of the three-sphere, the union of the segments from the origin to the points of
the knot, is a disc in the closed unit ball that meets the unit sphere exactly in the knot.  It is
not smooth at the origin unless the knot lies in a plane through the origin.

* `Knot.false_of_chart_three_segments`: no chart at the origin flattens a set that contains the
  segments from the origin to three linearly independent points;
* `Knot.cone`, `Knot.cone_inter_sphere`: the cone, and its points on the sphere;
* `Knot.coneHomeomorph`, `Knot.isOfType_cone`: the cone is a disc.
-/

open scoped Manifold ContDiff Topology

/-! ### One-sided conditions and the derivative -/

/-- A real function that is differentiable at `x` and takes values at least `k x` just to the
right of `x` has a non-negative derivative at `x`. -/
theorem HasDerivAt.nonneg_of_eventually_le_nhdsGT {k : ℝ → ℝ} {k' x : ℝ} (hk : HasDerivAt k k' x)
    (hev : ∀ᶠ t : ℝ in 𝓝[>] x, k x ≤ k t) : 0 ≤ k' := by
  have hmap : Filter.Tendsto (fun t : ℝ => x + t) (𝓝[>] 0) (𝓝[>] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Filter.Tendsto (fun t : ℝ => x + t) (𝓝 0) (𝓝 (x + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      show x < x + t
      linarith
  refine ge_of_tendsto hk.tendsto_slope_zero_right ?_
  filter_upwards [hmap.eventually hev, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht0'.le) (sub_nonneg.2 ht)

/-- A real function that is differentiable at `x` and constant just to the right of `x` has
derivative zero at `x`. -/
theorem HasDerivAt.eq_zero_of_eventually_eq_nhdsGT {k : ℝ → ℝ} {k' x : ℝ} (hk : HasDerivAt k k' x)
    (hev : ∀ᶠ t : ℝ in 𝓝[>] x, k t = k x) : k' = 0 := by
  refine le_antisymm ?_ (hk.nonneg_of_eventually_le_nhdsGT (hev.mono fun t ht => ht.ge))
  have h := hk.neg.nonneg_of_eventually_le_nhdsGT (hev.mono fun t ht => by simp [ht])
  linarith

/-- A real number that is at least every positive multiple of a fixed number is non-negative. -/
theorem Real.nonneg_of_forall_pos_mul_le {a c : ℝ} (h : ∀ s : ℝ, 0 < s → s * c ≤ a) : 0 ≤ a := by
  by_contra hneg
  rw [not_le] at hneg
  rcases le_or_gt 0 c with hc | hc
  · have := h 1 one_pos
    linarith
  · have hs : 0 < a / (2 * c) := div_pos_of_neg_of_neg hneg (by linarith)
    have hc' : c ≠ 0 := hc.ne
    have h3 : a / (2 * c) * c = a / 2 := by
      field_simp
    have := h _ hs
    rw [h3] at this
    linarith

namespace Knot

/-! ### Moving a point along the first coordinate axis -/

/-- The point `q + δ e₀` of `ℝ⁴`: the point `q` moved by `δ` along the first coordinate axis. -/
def shiftE0 (q : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q 0 + δ, q 1, q 2, q 3]

@[simp] theorem shiftE0_zero (q : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) :
    shiftE0 q δ 0 = q 0 + δ := rfl

@[simp] theorem shiftE0_one (q : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : shiftE0 q δ 1 = q 1 := rfl

@[simp] theorem shiftE0_two (q : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : shiftE0 q δ 2 = q 2 := rfl

@[simp] theorem shiftE0_three (q : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : shiftE0 q δ 3 = q 3 := rfl

/-- The shifted point is at distance `|δ|` from the original one. -/
theorem dist_shiftE0 (q : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : dist (shiftE0 q δ) q = |δ| := by
  rw [dist_eq_norm]
  have h : ‖shiftE0 q δ - q‖ ^ 2 = δ ^ 2 := by
    rw [norm_sq_eq_sum_four]
    simp
  have h0 : (0 : ℝ) ≤ ‖shiftE0 q δ - q‖ := norm_nonneg _
  rw [← sq_abs δ] at h
  exact (sq_eq_sq₀ h0 (abs_nonneg δ)).1 h

/-- A point of an open subset of `ℝ⁴` can be moved a little along the first coordinate axis, to
either side, without leaving the set. -/
theorem exists_shiftE0_mem {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → shiftE0 q t ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU q hq
  refine ⟨ε / 2, by positivity, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, dist_shiftE0]
  linarith

/-! ### Two points of the flat disc -/

/-- The origin lies in the flat disc. -/
theorem zero_mem_flatDisc : (0 : EuclideanSpace ℝ (Fin 4)) ∈ flatDisc := by
  refine ⟨rfl, rfl, ?_⟩
  simp

/-- The point `(1, 0, 0, 0)` lies in the flat disc. -/
theorem e0_mem_flatDisc : (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ flatDisc := by
  refine ⟨rfl, rfl, ?_⟩
  simp

/-- The point `(1, 0, 0, 0)` lies on the unit sphere. -/
theorem e0_mem_sphere :
    (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := norm_sq_eq_sum_four (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))
  have h0 : (0 : ℝ) ≤ ‖(!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ := norm_nonneg _
  simp at h
  rcases h with h | h
  · exact h
  · linarith

/-! ### The two sides of the hyperplane -/

/-- No chart of `ℝ⁴` sends the closed unit ball and a subset `S` of it to opposite sides of the
hyperplane `y₀ = 0`: if the ball goes into the half-space `σ y₀ ≥ 0` and `S` goes onto the part of
the half-plane `σ y₀ ≤ 0`, `y₂ = y₃ = 0` in the target, then no point of `S` lies in the source.
Here `σ` is `1` or `-1`. -/
theorem false_of_chart_opposite_sides
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {p : EuclideanSpace ℝ (Fin 4)} (hpS : p ∈ S)
    (hp : p ∈ φ.source) (hS : S ⊆ Metric.closedBall 0 1) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hB : φ '' (φ.source ∩ Metric.closedBall 0 1) ⊆ {y | 0 ≤ σ * y 0})
    (hS₁ : φ '' (φ.source ∩ S) = φ.target ∩ {y | σ * y 0 ≤ 0 ∧ y 2 = 0 ∧ y 3 = 0}) : False := by
  have hq : φ p ∈ φ.target ∩ {y | σ * y 0 ≤ 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
    rw [← hS₁]
    exact ⟨p, ⟨hp, hpS⟩, rfl⟩
  obtain ⟨hqt, hq0, hq2, hq3⟩ := hq
  have hq0' : 0 ≤ σ * φ p 0 := hB ⟨p, ⟨hp, hS hpS⟩, rfl⟩
  obtain ⟨δ, hδ, hmem⟩ := exists_shiftE0_mem φ.open_target hqt
  have habs : |-σ * δ| ≤ δ := by
    have h1 : |σ| = 1 := by
      have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
      have h0 : 0 ≤ |σ| := abs_nonneg σ
      nlinarith
    rw [abs_mul, abs_neg, h1, one_mul, abs_of_pos hδ]
  have hyS : shiftE0 (φ p) (-σ * δ) ∈ φ.target ∩ {y | σ * y 0 ≤ 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
    refine ⟨hmem _ habs, ?_, hq2, hq3⟩
    rw [shiftE0_zero]
    nlinarith
  rw [← hS₁] at hyS
  obtain ⟨x, ⟨hxs, hxS⟩, hx⟩ := hyS
  have h0 : 0 ≤ σ * shiftE0 (φ p) (-σ * δ) 0 := by
    rw [← hx]
    exact hB ⟨x, ⟨hxs, hS hxS⟩, rfl⟩
  rw [shiftE0_zero] at h0
  nlinarith

/-! ### The dimension of the surface -/

/-- The inclusion of `ℝ³` into `ℝ⁴` as the hyperplane `y₃ = 0`. -/
noncomputable def hyperplaneIncl : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun c := !₂[c 0, c 1, c 2, 0]
  map_add' c d := by
    ext i
    fin_cases i <;> simp
  map_smul' r c := by
    ext i
    fin_cases i <;> simp

/-- The last coordinate of a point of the hyperplane `y₃ = 0` is zero. -/
theorem hyperplaneIncl_three (c : Fin 3 → ℝ) : hyperplaneIncl c 3 = 0 := rfl

/-- The inclusion of `ℝ³` into `ℝ⁴` is injective. -/
theorem hyperplaneIncl_injective : Function.Injective hyperplaneIncl := by
  intro c d h
  have h0 : hyperplaneIncl c 0 = hyperplaneIncl d 0 := by rw [h]
  have h1 : hyperplaneIncl c 1 = hyperplaneIncl d 1 := by rw [h]
  have h2 : hyperplaneIncl c 2 = hyperplaneIncl d 2 := by rw [h]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The projection of `ℝ⁴` onto its first two coordinates. -/
noncomputable def firstTwo : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0, x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    ext i
    fin_cases i <;> simp

/-- No chart of `ℝ⁴` flattens a subset `S` of the plane `x₂ = x₃ = 0` onto a piece of the
half-hyperplane `y₀ ≥ 0`, `y₃ = 0`: a surface is not three-dimensional. -/
theorem false_of_chart_plane_to_hyperplane
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {p : EuclideanSpace ℝ (Fin 4)} (hpS : p ∈ S)
    (hp : p ∈ φ.source) (hS : S ⊆ {x | x 2 = 0 ∧ x 3 = 0})
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hS₁ : φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 3 = 0}) : False := by
  have hq : φ p ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 3 = 0} := by
    rw [← hS₁]
    exact ⟨p, ⟨hp, hpS⟩, rfl⟩
  obtain ⟨hqt, hq0, hq3⟩ := hq
  obtain ⟨δ, hδ, hmem⟩ := exists_shiftE0_mem φ.open_target hqt
  -- a point `y` of the target with `y₀ > 0` and `y₃ = 0`
  set y : EuclideanSpace ℝ (Fin 4) := shiftE0 (φ p) δ with hy
  have hyt : y ∈ φ.target := hmem δ (by rw [abs_of_pos hδ])
  have hy0 : 0 < y 0 := by
    rw [hy, shiftE0_zero]
    linarith
  have hy3 : y 3 = 0 := by rw [hy, shiftE0_three, hq3]
  -- the derivatives of the chart and of its inverse
  have hd' : DifferentiableAt ℝ φ.symm y :=
    ((hφ' y hyt).contDiffAt (φ.open_target.mem_nhds hyt)).differentiableAt (by simp)
  have hxs : φ.symm y ∈ φ.source := φ.map_target hyt
  have hd : DifferentiableAt ℝ φ (φ.symm y) :=
    ((hφ _ hxs).contDiffAt (φ.open_source.mem_nhds hxs)).differentiableAt (by simp)
  set L := fderiv ℝ φ.symm y with hL
  set A := fderiv ℝ φ (φ.symm y) with hA
  have hAL : ∀ w, A (L w) = w := by
    intro w
    have h1 : HasFDerivAt (φ ∘ φ.symm) (A.comp L) y :=
      hd.hasFDerivAt.comp y hd'.hasFDerivAt
    have h2 : HasFDerivAt (φ ∘ φ.symm) (ContinuousLinearMap.id ℝ _) y := by
      refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hyt] with z hz
      simp [φ.right_inv hz]
    have h3 := h1.unique h2
    have h4 : (A.comp L) w = w := by rw [h3]; rfl
    exact h4
  -- directions in the hyperplane `y₃ = 0` are sent into the plane `x₂ = x₃ = 0`
  have hLw : ∀ w : EuclideanSpace ℝ (Fin 4), w 3 = 0 → L w 2 = 0 ∧ L w 3 = 0 := by
    intro w hw
    have hcurve : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have hd0 : HasFDerivAt φ.symm L (y + (0 : ℝ) • w) := by
      simpa using hd'.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => φ.symm (y + t • w)) (L w) 0 :=
      hd0.comp_hasDerivAt (0 : ℝ) hcurve
    have hev : ∀ᶠ t : ℝ in 𝓝 0, φ.symm (y + t • w) ∈ S := by
      have hcont : ContinuousAt (fun t : ℝ => y + t • w) 0 := hcurve.continuousAt
      have hopen : IsOpen (φ.target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z 0}) :=
        φ.open_target.inter (isOpen_lt continuous_const (contDiff_coord_four 0).continuous)
      have hmem0 : (fun t : ℝ => y + t • w) 0 ∈
          φ.target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z 0} := by
        simpa using And.intro hyt hy0
      filter_upwards [hcont.eventually (hopen.mem_nhds hmem0)] with t ht
      have hz : y + t • w ∈ φ.target ∩ {z | 0 ≤ z 0 ∧ z 3 = 0} := by
        refine ⟨ht.1, le_of_lt ht.2, ?_⟩
        simp [hy3, hw]
      rw [← hS₁] at hz
      obtain ⟨x, ⟨hx, hxS⟩, hxz⟩ := hz
      rw [← hxz, φ.left_inv hx]
      exact hxS
    have hzero : ∀ i : Fin 4, (∀ x ∈ S, x i = 0) → L w i = 0 := by
      intro i hi
      have h1 : HasDerivAt (fun t : ℝ => φ.symm (y + t • w) i) (L w i) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
      have h2 : HasDerivAt (fun t : ℝ => φ.symm (y + t • w) i) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hev] with t ht
        exact hi _ ht
      exact h1.unique h2
    exact ⟨hzero 2 fun x hx => (hS hx).1, hzero 3 fun x hx => (hS hx).2⟩
  -- an injective linear map from `ℝ³` to `ℝ²`
  have hinj : Function.Injective (firstTwo ∘ₗ (L : _ →ₗ[ℝ] _) ∘ₗ hyperplaneIncl) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h23 := hLw (hyperplaneIncl c) (hyperplaneIncl_three c)
    have h0 : L (hyperplaneIncl c) 0 = 0 := by
      have := congrFun hc 0
      simpa [firstTwo] using this
    have h1 : L (hyperplaneIncl c) 1 = 0 := by
      have := congrFun hc 1
      simpa [firstTwo] using this
    have hL0 : L (hyperplaneIncl c) = 0 := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h23.1
      · exact h23.2
    have : hyperplaneIncl c = 0 := by
      have := hAL (hyperplaneIncl c)
      rw [hL0, map_zero] at this
      exact this.symm
    exact hyperplaneIncl_injective (by rw [this, map_zero])
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp at this

/-! ### The unit sphere goes to the boundary hyperplane -/

/-- No chart of `ℝ⁴` that carries the closed unit ball onto a half-space carries a subset `S` of
the ball onto a piece of a whole plane near a point of `S` on the unit sphere: there the surface
must end. -/
theorem false_of_chart_plane_at_sphere
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {p : EuclideanSpace ℝ (Fin 4)} (hpS : p ∈ S)
    (hp : p ∈ φ.source) (hp1 : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hS : S ⊆ Metric.closedBall 0 1)
    (hB : φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0})
    (hS₁ : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 2 = 0 ∧ y 3 = 0}) : False := by
  have h0 := chart_apply_zero_eq_zero_of_mem_sphere hp hp1 hB
  have hq : φ p ∈ φ.target ∩ {y | y 2 = 0 ∧ y 3 = 0} := by
    rw [← hS₁]
    exact ⟨p, ⟨hp, hpS⟩, rfl⟩
  obtain ⟨hqt, hq2, hq3⟩ := hq
  obtain ⟨δ, hδ, hmem⟩ := exists_shiftE0_mem φ.open_target hqt
  have hy : shiftE0 (φ p) (-δ) ∈ φ.target ∩ {y | y 2 = 0 ∧ y 3 = 0} :=
    ⟨hmem _ (by rw [abs_neg, abs_of_pos hδ]), hq2, hq3⟩
  rw [← hS₁] at hy
  obtain ⟨x, ⟨hxs, hxS⟩, hx⟩ := hy
  have hx0 : φ x ∈ φ.target ∩ {y | 0 ≤ y 0} := by
    rw [← hB]
    exact ⟨x, ⟨hxs, hS hxS⟩, rfl⟩
  have : 0 ≤ shiftE0 (φ p) (-δ) 0 := hx ▸ hx0.2
  rw [shiftE0_zero, h0] at this
  linarith

/-! ### Transversality to the unit sphere -/

/-- The derivative at a point `p` of the unit sphere of a chart of `ℝ⁴` that carries the closed
unit ball onto a half-space `y₀ ≥ 0` sends the directions tangent to the sphere into the
hyperplane `y₀ = 0`. -/
theorem fderiv_chart_apply_zero_eq_zero_of_inner_eq_zero
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ φ.source)
    (hp1 : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hφ : DifferentiableAt ℝ φ p)
    (hB : φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0})
    {u : EuclideanSpace ℝ (Fin 4)} (hu : inner ℝ p u = 0) : fderiv ℝ φ p u 0 = 0 := by
  have hnorm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp1
  have h0 := chart_apply_zero_eq_zero_of_mem_sphere hp hp1 hB
  -- directions pointing into the ball have non-negative derivative
  have hin : ∀ w : EuclideanSpace ℝ (Fin 4), inner ℝ p w < 0 → 0 ≤ fderiv ℝ φ p w 0 := by
    intro w hw
    have hcurve : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hd0 : HasFDerivAt φ (fderiv ℝ φ p) (p + (0 : ℝ) • w) := by
      simpa using hφ.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => φ (p + t • w)) (fderiv ℝ φ p w) 0 :=
      hd0.comp_hasDerivAt (0 : ℝ) hcurve
    have hk : HasDerivAt (fun t : ℝ => φ (p + t • w) 0) (fderiv ℝ φ p w 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hk0 : φ (p + (0 : ℝ) • w) 0 = 0 := by simpa using h0
    refine hk.nonneg_of_eventually_le_nhdsGT ?_
    have hsrc : ∀ᶠ t : ℝ in 𝓝 0, p + t • w ∈ φ.source :=
      hcurve.continuousAt.eventually (φ.open_source.mem_nhds (by simpa using hp))
    set N : ℝ := ‖w‖ ^ 2 with hN
    have hN0 : 0 ≤ N := sq_nonneg _
    have ht₀ : 0 < -2 * inner ℝ p w / (N + 1) := by
      apply div_pos <;> linarith
    filter_upwards [nhdsWithin_le_nhds hsrc, Ioo_mem_nhdsGT ht₀] with t ht ht1
    have hball : p + t • w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖p + t • w‖ ^ 2 = 1 + 2 * (t * inner ℝ p w) + t ^ 2 * N := by
        rw [norm_add_sq_real, hnorm, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs]
        ring
      have h1 : t * (N + 1) < -2 * inner ℝ p w := (lt_div_iff₀ (by linarith)).1 ht1.2
      have h2 : ‖p + t • w‖ ^ 2 ≤ 1 := by
        rw [hsq]
        nlinarith [ht1.1, mul_pos ht1.1 ht1.1]
      have h3 : (0 : ℝ) ≤ ‖p + t • w‖ := norm_nonneg _
      nlinarith
    have hmem : φ (p + t • w) ∈ φ.target ∩ {y | 0 ≤ y 0} := by
      rw [← hB]
      exact ⟨_, ⟨ht, hball⟩, rfl⟩
    rw [hk0]
    exact hmem.2
  -- tangent directions are limits of directions pointing into the ball
  have hhalf : ∀ u : EuclideanSpace ℝ (Fin 4), inner ℝ p u = 0 → 0 ≤ fderiv ℝ φ p u 0 := by
    intro u hu
    refine Real.nonneg_of_forall_pos_mul_le (c := fderiv ℝ φ p p 0) fun s hs => ?_
    have h1 : inner ℝ p (u - s • p) < 0 := by
      rw [inner_sub_right, hu, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
      linarith
    have h2 := hin _ h1
    rw [map_sub, map_smul] at h2
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h2
    linarith
  have h1 := hhalf u hu
  have h2 := hhalf (-u) (by rw [inner_neg_right, hu, neg_zero])
  rw [map_neg] at h2
  simp only [PiLp.neg_apply] at h2
  linarith

/-- No chart adapted to the closed unit ball and to a surface `S` exists at a point `p` of the
unit sphere where `S` is tangent to the sphere.  Tangency is expressed by a function `f` that is
constant on `S` and whose derivative at `p` vanishes only on directions tangent to the sphere: then
`S` lies in a level set of `f` that touches the sphere at `p`. -/
theorem false_of_chart_tangent
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {p : EuclideanSpace ℝ (Fin 4)} (hpS : p ∈ S)
    (hp : p ∈ φ.source) (hp1 : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hB : φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0})
    (hS₁ : φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0})
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} {f' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' p) (hfS : ∀ x ∈ S, f x = f p)
    (hf' : ∀ w, f' w = 0 → inner ℝ p w = 0) : False := by
  have hq : φ p ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
    rw [← hS₁]
    exact ⟨p, ⟨hp, hpS⟩, rfl⟩
  obtain ⟨hqt, hq0, hq2, hq3⟩ := hq
  have hsymm : φ.symm (φ p) = p := φ.left_inv hp
  -- the derivatives of the chart and of its inverse
  have hd' : DifferentiableAt ℝ φ.symm (φ p) :=
    ((hφ' _ hqt).contDiffAt (φ.open_target.mem_nhds hqt)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ φ p :=
    ((hφ _ hp).contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  set L := fderiv ℝ φ.symm (φ p) with hL
  set A := fderiv ℝ φ p with hA
  have hAL : ∀ w, A (L w) = w := by
    intro w
    have hd₁ : HasFDerivAt φ A (φ.symm (φ p)) := by
      rw [hsymm]
      exact hd.hasFDerivAt
    have h1 : HasFDerivAt (φ ∘ φ.symm) (A.comp L) (φ p) := hd₁.comp (φ p) hd'.hasFDerivAt
    have h2 : HasFDerivAt (φ ∘ φ.symm) (ContinuousLinearMap.id ℝ _) (φ p) := by
      refine (hasFDerivAt_id (φ p)).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hqt] with z hz
      simp [φ.right_inv hz]
    have h3 := h1.unique h2
    have h4 : (A.comp L) w = w := by rw [h3]; rfl
    exact h4
  -- the curve `t ↦ φ⁻¹ (φ p + t e₀)` runs in `S` for small `t ≥ 0`
  set e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with he₀
  have hcurve : HasDerivAt (fun t : ℝ => φ p + t • e₀) e₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add (φ p)
  have hd0 : HasFDerivAt φ.symm L (φ p + (0 : ℝ) • e₀) := by
    simpa using hd'.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => φ.symm (φ p + t • e₀)) (L e₀) 0 :=
    hd0.comp_hasDerivAt (0 : ℝ) hcurve
  have hγ0 : φ.symm (φ p + (0 : ℝ) • e₀) = p := by simpa using hsymm
  have hf0 : HasFDerivAt f f' (φ.symm (φ p + (0 : ℝ) • e₀)) := by
    rw [hγ0]
    exact hf
  have hk : HasDerivAt (fun t : ℝ => f (φ.symm (φ p + t • e₀))) (f' (L e₀)) 0 :=
    hf0.comp_hasDerivAt (0 : ℝ) hcomp
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (φ.symm (φ p + t • e₀)) = f (φ.symm (φ p + (0 : ℝ) • e₀)) := by
    have htgt : ∀ᶠ t : ℝ in 𝓝 0, φ p + t • e₀ ∈ φ.target :=
      hcurve.continuousAt.eventually (φ.open_target.mem_nhds (by simpa using hqt))
    filter_upwards [nhdsWithin_le_nhds htgt, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have hz : φ p + t • e₀ ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
      refine ⟨ht, ?_, ?_, ?_⟩
      · simp [he₀]
        linarith
      · simp [he₀, hq2]
      · simp [he₀, hq3]
    rw [← hS₁] at hz
    obtain ⟨x, ⟨hx, hxS⟩, hxz⟩ := hz
    rw [hγ0, ← hxz, φ.left_inv hx, hfS x hxS]
  have hzero : f' (L e₀) = 0 := hk.eq_zero_of_eventually_eq_nhdsGT hev
  have hAv := fderiv_chart_apply_zero_eq_zero_of_inner_eq_zero hp hp1 hd hB (hf' _ hzero)
  rw [← hA, hAL] at hAv
  simp [he₀] at hAv

/-! ### The tangent disc -/

/-- The tangent disc: the half `x₂ ≥ 0` of the ellipsoid `x₀² + x₁² + 2 x₂² = 1` of the
hyperplane `x₃ = 0` of `ℝ⁴`.  It lies in the closed unit ball and touches the unit sphere along
the unit circle of the plane `x₂ = x₃ = 0`. -/
def tangentDisc : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x 3 = 0 ∧ 0 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 = 1}

/-- Membership in the tangent disc, in coordinates. -/
theorem mem_tangentDisc {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ tangentDisc ↔ x 3 = 0 ∧ 0 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 = 1 := Iff.rfl

/-- The point `(1, 0, 0, 0)` lies on the tangent disc. -/
theorem e0_mem_tangentDisc : (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ tangentDisc := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- The tangent disc lies in the closed unit ball. -/
theorem tangentDisc_subset_closedBall : tangentDisc ⊆ Metric.closedBall 0 1 := by
  rintro x ⟨h3, h2, h⟩
  rw [mem_closedBall_zero_iff]
  have hsq := norm_sq_eq_sum_four x
  rw [h3] at hsq
  have h0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (x 2)]

/-- The tangent disc meets the unit sphere in the great circle `unknot.toSphere`. -/
theorem tangentDisc_inter_sphere :
    tangentDisc ∩ Metric.sphere 0 1 = Subtype.val '' unknot.toSphere.carrier := by
  rw [coe_image_carrier_unknot_toSphere]
  ext x
  simp only [tangentDisc, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨h3, h2, h⟩, hn⟩
    have hsq := norm_sq_eq_sum_four x
    rw [hn, h3] at hsq
    have h22 : x 2 ^ 2 = 0 := by linarith
    have h20 : x 2 = 0 := by simpa using h22
    refine ⟨h20, h3, ?_⟩
    rw [h20] at h
    linarith
  · rintro ⟨h2, h3, h01⟩
    refine ⟨⟨h3, h2.ge, by rw [h2]; linarith⟩, ?_⟩
    have h := norm_sq_eq_sum_four x
    rw [h2, h3] at h
    have h4 : ‖x‖ ^ 2 = 1 := by linarith
    have h5 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg _
    nlinarith

/-- The closed unit disc of the Euclidean plane is homeomorphic to the tangent disc, by
`(x₀, x₁) ↦ (x₀, x₁, √((1 - x₀² - x₁²) / 2), 0)`. -/
noncomputable def tangentDiscHomeomorph :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ tangentDisc where
  toFun x := ⟨!₂[(x : EuclideanSpace ℝ (Fin 2)) 0, (x : EuclideanSpace ℝ (Fin 2)) 1,
      Real.sqrt ((1 - (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 -
        (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) / 2), 0], by
    have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have h2 : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : (0 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    have h3 : 0 ≤ (1 - (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 -
        (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) / 2 := by nlinarith
    refine ⟨rfl, Real.sqrt_nonneg _, ?_⟩
    show (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 +
      2 * Real.sqrt ((1 - (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 -
        (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) / 2) ^ 2 = 1
    rw [Real.sq_sqrt h3]
    ring⟩
  invFun p := ⟨!₂[(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1], by
    obtain ⟨-, -, h⟩ := p.2
    rw [mem_closedBall_zero_iff]
    have h2 : ‖(!₂[(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    have h0 : (0 : ℝ) ≤ ‖(!₂[(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1] :
        EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 4)) 2)]⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    obtain ⟨h3, h2, h⟩ := p.2
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · show Real.sqrt ((1 - (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 -
        (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) / 2) = (p : EuclideanSpace ℝ (Fin 4)) 2
      have : (1 - (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 -
          (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) / 2 = (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 := by
        linarith
      rw [this, Real.sqrt_sq h2]
    · exact h3.symm
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The tangent disc is a surface of genus zero with one boundary circle and no punctures. -/
theorem isOfType_tangentDisc : Surface.IsOfType ↥tangentDisc 0 1 0 :=
  Surface.isOfType_closedBall_euclidean.of_homeomorph tangentDiscHomeomorph

/-- The tangent disc has no chart adapted to the ball at its boundary point `(1, 0, 0, 0)`: no
diffeomorphism between open subsets of `ℝ⁴` carries the closed unit ball to a half-space
`y₀ ≥ 0` and the tangent disc to the half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` near this point, because
the disc is tangent to the unit sphere there. -/
theorem not_exists_chart_tangentDisc :
    ¬ ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ tangentDisc) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  rintro ⟨φ, hp, hφ, hφ', hB, hS⟩
  have hc : ∀ i : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hf := (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul 2)
  refine false_of_chart_tangent e0_mem_tangentDisc hp e0_mem_sphere hφ hφ' hB hS hf ?_ ?_
  · rintro x ⟨-, -, hx⟩
    simpa using hx
  · intro w hw
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four] at hw ⊢
    exact hw

/-! ### Cones are not smooth at their vertex -/

/-- The derivative at the origin of a chart of `ℝ⁴` that flattens a set `S` onto a piece of the
half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` sends every point `x` such that `S` contains the segment from
the origin to `x` into the plane `y₂ = y₃ = 0`. -/
theorem fderiv_chart_apply_eq_zero_of_segment
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {S : Set (EuclideanSpace ℝ (Fin 4))} (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hS₁ : φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0})
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ S) :
    fderiv ℝ φ 0 x 2 = 0 ∧ fderiv ℝ φ 0 x 3 = 0 := by
  have hd : DifferentiableAt ℝ φ 0 :=
    ((hφ _ h0).contDiffAt (φ.open_source.mem_nhds h0)).differentiableAt (by simp)
  have hcurve : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hd0 : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • x) := by
    simpa using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => φ (t • x)) (fderiv ℝ φ 0 x) 0 :=
    hd0.comp_hasDerivAt (0 : ℝ) hcurve
  have hsrc : ∀ᶠ t : ℝ in 𝓝 0, t • x ∈ φ.source :=
    hcurve.continuousAt.eventually (φ.open_source.mem_nhds (by simpa using h0))
  have hpt : ∀ t : ℝ, t • x ∈ φ.source → t ∈ Set.Icc (0 : ℝ) 1 →
      φ (t • x) 2 = 0 ∧ φ (t • x) 3 = 0 := by
    intro t ht ht1
    have hz : φ (t • x) ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
      rw [← hS₁]
      exact ⟨_, ⟨ht, hx t ht1⟩, rfl⟩
    exact hz.2.2
  have h00 := hpt 0 (by simpa using h0) ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, φ (t • x) 2 = 0 ∧ φ (t • x) 3 = 0 := by
    filter_upwards [nhdsWithin_le_nhds hsrc, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht ht1
    exact hpt t ht ⟨ht1.1.le, ht1.2⟩
  constructor
  · have hk : HasDerivAt (fun t : ℝ => φ (t • x) 2) (fderiv ℝ φ 0 x 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    exact hk.eq_zero_of_eventually_eq_nhdsGT (hev.mono fun t ht => by rw [ht.1, h00.1])
  · have hk : HasDerivAt (fun t : ℝ => φ (t • x) 3) (fderiv ℝ φ 0 x 3) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    exact hk.eq_zero_of_eventually_eq_nhdsGT (hev.mono fun t ht => by rw [ht.2, h00.2])

/-- No chart of `ℝ⁴` at the origin flattens a set that contains the segments from the origin to
three linearly independent points onto a piece of a half-plane: such a set is not a smooth surface
at the origin. -/
theorem false_of_chart_three_segments
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {S : Set (EuclideanSpace ℝ (Fin 4))} (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hS₁ : φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0})
    {a : Fin 3 → EuclideanSpace ℝ (Fin 4)} (ha : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • a i ∈ S)
    (hli : LinearIndependent ℝ a) : False := by
  have hqt : φ 0 ∈ φ.target := φ.map_source h0
  have hd : DifferentiableAt ℝ φ 0 :=
    ((hφ _ h0).contDiffAt (φ.open_source.mem_nhds h0)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ φ.symm (φ 0) :=
    ((hφ' _ hqt).contDiffAt (φ.open_target.mem_nhds hqt)).differentiableAt (by simp)
  set A := fderiv ℝ φ 0 with hA
  set L := fderiv ℝ φ.symm (φ 0) with hL
  -- the derivative of the chart at the origin is injective
  have hLA : ∀ w, L (A w) = w := by
    intro w
    have h1 : HasFDerivAt (φ.symm ∘ φ) (L.comp A) 0 := hd'.hasFDerivAt.comp 0 hd.hasFDerivAt
    have h2 : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ _) 0 := by
      refine (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 4))).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds h0] with z hz
      simp [φ.left_inv hz]
    have h3 := h1.unique h2
    have h4 : (L.comp A) w = w := by rw [h3]; rfl
    exact h4
  -- it sends the span of the three points into the plane `y₂ = y₃ = 0`
  have hspan : ∀ w ∈ Submodule.span ℝ (Set.range a), A w 2 = 0 ∧ A w 3 = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact fderiv_chart_apply_eq_zero_of_segment h0 hφ hS₁ (ha i)
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
    | smul c x _ hx => simp [hx.1, hx.2]
  have hdisj : Disjoint (Submodule.span ℝ (Set.range a))
      (LinearMap.ker (firstTwo ∘ₗ (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _))) := by
    rw [Submodule.disjoint_def]
    intro w hw hw'
    have h23 := hspan w hw
    have h01 : firstTwo (A w) = 0 := hw'
    have hAw : A w = 0 := by
      ext i
      fin_cases i
      · simpa [firstTwo] using congrFun h01 0
      · simpa [firstTwo] using congrFun h01 1
      · exact h23.1
      · exact h23.2
    rw [← hLA w, hAw, map_zero]
  have hcard := (hli.map hdisj).fintype_card_le_finrank
  simp at hcard

/-! ### The cone on a knot -/

variable (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- The cone on a knot of the three-sphere: the union of the segments from the origin of `ℝ⁴` to
the points of the knot. -/
def cone : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | ∃ x ∈ K.carrier, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = t • (x : EuclideanSpace ℝ (Fin 4))}

/-- The origin lies on the cone. -/
theorem zero_mem_cone : (0 : EuclideanSpace ℝ (Fin 4)) ∈ cone K :=
  ⟨K 0 0, Link.apply_mem_carrier K 0 0, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- The cone on a knot contains the segment from the origin to each point of the knot. -/
theorem smul_mem_cone {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ K.carrier)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • (x : EuclideanSpace ℝ (Fin 4)) ∈ cone K :=
  ⟨x, hx, t, ht, rfl⟩

/-- The points of the cone on a knot that lie on the unit sphere are the points of the knot. -/
theorem cone_inter_sphere : cone K ∩ Metric.sphere 0 1 = Subtype.val '' K.carrier := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, t, ht, rfl⟩, hy⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg ht.1] at hy
    rw [hy, one_smul]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, (one_smul _ _).symm⟩, x.2⟩

/-- The parametrization of the cone on a knot by the complex plane: the point `r e^{is}` goes to
the point at distance `r` from the origin on the segment to the point of parameter `s` of the
knot. -/
noncomputable def coneMap (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  ‖z‖ • (K 0 (Complex.arg z) : EuclideanSpace ℝ (Fin 4))

/-- The parametrization of the cone preserves the norm. -/
theorem norm_coneMap (z : ℂ) : ‖coneMap K z‖ = ‖z‖ := by
  rw [coneMap, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

/-- The point of the knot on the ray through `z`, in terms of the circle map of the knot. -/
theorem apply_arg_eq_toCircle (z : ℂ) :
    K 0 (Complex.arg z) = K.toCircle 0 (Circle.exp (Complex.arg z)) :=
  (K.toCircle_exp 0 _).symm

/-- The direction `z / |z|` of a nonzero complex number depends continuously on it. -/
theorem continuousAt_circle_exp_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ => Circle.exp (Complex.arg w)) z := by
  have hind : Topology.IsInducing (Subtype.val : Circle → ℂ) := Topology.IsInducing.subtypeVal
  refine hind.continuousAt_iff.2 ?_
  have h1 : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by simpa using hz)
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have hw' : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  show w / (‖w‖ : ℂ) = ((Circle.exp (Complex.arg w) : Circle) : ℂ)
  rw [Circle.coe_exp, div_eq_iff hw', mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

/-- The parametrization of the cone on a knot is continuous. -/
theorem continuous_coneMap : Continuous (coneMap K) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : coneMap K 0 = 0 := by simp [coneMap]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneMap]
    exact continuous_norm.tendsto' (0 : ℂ) 0 norm_zero
  · have h1 : ContinuousAt (fun w : ℂ => K.toCircle 0 (Circle.exp (Complex.arg w))) z :=
      ((K.contMDiff_toCircle 0).continuous.continuousAt).comp (continuousAt_circle_exp_arg hz)
    have h2 : ContinuousAt (fun w : ℂ => (K.toCircle 0 (Circle.exp (Complex.arg w)) :
        EuclideanSpace ℝ (Fin 4))) z := continuous_subtype_val.continuousAt.comp h1
    have h3 : ContinuousAt (fun w : ℂ => ‖w‖ • (K.toCircle 0 (Circle.exp (Complex.arg w)) :
        EuclideanSpace ℝ (Fin 4))) z := continuous_norm.continuousAt.smul h2
    refine h3.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [coneMap, apply_arg_eq_toCircle]

/-- The parametrization of the cone on a knot is injective. -/
theorem injective_coneMap : Function.Injective (coneMap K) := by
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by rw [← norm_coneMap K z, ← norm_coneMap K w, h]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero] at hn
    exact (norm_eq_zero.1 hn.symm).symm
  · have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    simp only [coneMap, ← hn] at h
    have h1 : K 0 (Complex.arg z) = K 0 (Complex.arg w) :=
      Subtype.ext (smul_right_injective _ hne h)
    rw [apply_arg_eq_toCircle, apply_arg_eq_toCircle] at h1
    have h2 := congrArg (Subtype.val : Circle → ℂ) (K.injective_toCircle 0 h1)
    rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w, hn]
    congr 1

/-- The parametrization of the cone on a knot carries the closed unit disc onto the cone. -/
theorem coneMap_image_closedBall : coneMap K '' Metric.closedBall 0 1 = cone K := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, Link.apply_mem_carrier K 0 _, ‖z‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hz⟩, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨(t : ℂ) * (Circle.exp s : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      exact ht.2
    · have hnorm : ‖(t : ℂ) * (Circle.exp s : ℂ)‖ = t := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
      rw [coneMap, hnorm]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp
      · rw [Complex.arg_real_mul _ ht0]
        congr 2
        exact K.toCircle_exp 0 s

/-- The closed unit disc of the complex plane is homeomorphic to the cone on a knot. -/
noncomputable def coneHomeomorph : Metric.closedBall (0 : ℂ) 1 ≃ₜ cone K :=
  (Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.Set.imageOfInjOn (coneMap K) (Metric.closedBall 0 1)
      (injective_coneMap K).injOn))
    (((continuous_coneMap K).comp continuous_subtype_val).subtype_mk _)).trans
    (Homeomorph.setCongr (coneMap_image_closedBall K))

/-- The cone on a knot is a disc: a surface of genus zero with one boundary circle and no
punctures. -/
theorem isOfType_cone : Surface.IsOfType ↥(cone K) 0 1 0 :=
  Surface.isOfType_closedBall_complex.of_homeomorph (coneHomeomorph K)

end Knot

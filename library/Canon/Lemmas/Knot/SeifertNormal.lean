/-
The positive unit normal of an oriented surface with boundary in Euclidean 3-space is unique.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Uniqueness of the positive normal of a surface with boundary

Let `F` be a connected smooth surface in `ℝ³` whose boundary is a link `L` with at least one
component.  A unit normal field on `F` is fixed up to sign by `F`, and the sign is fixed by the
rule that relates the normal to the direction of the boundary: for a vector `w` pointing from a
point of `L` into `F`, the frame `(w, ν, L')` is positive.  So the positive unit normal field of
an oriented surface with boundary is determined on the surface.

## Main results

* `Knot.exists_curve_of_chart`: curves in a surface with prescribed velocity, from a chart.
* `Knot.normal_eq_or_eq_neg`: at a point of a smooth surface, two unit vectors orthogonal to the
  velocities of the curves of the surface are equal or opposite.
* `Knot.normal_eq_of_edge`: at a point of the boundary, the determinant rule excludes the opposite
  vector.
* `Knot.normal_eq_of_orientedSurface`: two normal fields that satisfy the orthogonality and the
  determinant rule agree on the surface.

The hypotheses are those of `Knot.IsSeifertMatrix.IsOrientedSurface`, written out, so that the
file does not depend on the module of Seifert matrices.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- A chart of the smooth structure of `ℝ³` is differentiable at the points of its source. -/
theorem differentiableAt_chart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) : DifferentiableAt ℝ φ p := by
  have h := contMDiffOn_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h
  exact (h.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hp)

/-- The inverse of a chart of the smooth structure of `ℝ³` is differentiable at the points of its
target. -/
theorem differentiableAt_chart_symm
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ φ.target) : DifferentiableAt ℝ φ.symm y := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h
  exact (h.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds hy)

/-- The derivative of the inverse of a chart undoes the derivative of the chart. -/
theorem fderiv_chart_symm_comp
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ φ.symm (φ p) (fderiv ℝ φ p x) = x := by
  have h1 := (differentiableAt_chart hφ hp).hasFDerivAt
  have h2 := (differentiableAt_chart_symm hφ (φ.map_source hp)).hasFDerivAt
  have h3 : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm (φ p)).comp (fderiv ℝ φ p)) p :=
    h2.comp p h1
  have h4 : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq
      (Filter.mem_of_superset (φ.open_source.mem_nhds hp) fun q hq => φ.left_inv hq)
  have h5 := h3.unique h4
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T x) h5

/-- The derivative of a chart undoes the derivative of its inverse. -/
theorem fderiv_chart_comp_symm
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ φ p (fderiv ℝ φ.symm (φ p) x) = x := by
  have h1 := (differentiableAt_chart hφ hp).hasFDerivAt
  have h2 := (differentiableAt_chart_symm hφ (φ.map_source hp)).hasFDerivAt
  have h1' : HasFDerivAt φ (fderiv ℝ φ p) (φ.symm (φ p)) := by rwa [φ.left_inv hp]
  have h3 : HasFDerivAt (φ ∘ φ.symm) ((fderiv ℝ φ p).comp (fderiv ℝ φ.symm (φ p))) (φ p) :=
    h1'.comp (φ p) h2
  have h4 : HasFDerivAt (φ ∘ φ.symm) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (φ p) :=
    (hasFDerivAt_id (φ p)).congr_of_eventuallyEq
      (Filter.mem_of_superset (φ.open_target.mem_nhds (φ.map_source hp)) fun q hq =>
        φ.right_inv hq)
  have h5 := h3.unique h4
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T x) h5

/-- The reparametrization `s ↦ δ s / (1 + s²)` of the half-line: it stays in `[0, δ]` and has
derivative `δ` at `0`. -/
theorem hasDerivAt_slowParam (δ : ℝ) : HasDerivAt (fun s : ℝ => δ * (s / (1 + s ^ 2))) δ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * (0 : ℝ) ^ 1 * 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
  have h2 := ((hasDerivAt_id (0 : ℝ)).div h1 (by norm_num)).const_mul δ
  simpa using h2

/-- For `s ≥ 0` and `δ ≥ 0` the number `δ s / (1 + s²)` lies between `0` and `δ`. -/
theorem slowParam_mem {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    0 ≤ δ * (s / (1 + s ^ 2)) ∧ δ * (s / (1 + s ^ 2)) ≤ δ := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have h2 : s / (1 + s ^ 2) ≤ 1 := by
    rw [div_le_one h1]
    nlinarith [sq_nonneg (s - 1)]
  have h3 : 0 ≤ s / (1 + s ^ 2) := div_nonneg hs h1.le
  exact ⟨mul_nonneg hδ h3, by nlinarith⟩

/-- Curves in a surface, from a chart.  Let the chart `φ` carry the part of the set `F` in its
domain onto the part of a set `H` in its range, let `p` be a point of `F` in the domain and `v` a
vector such that the ray from `φ p` in the direction `v` stays in `H`.  Then a curve in `F` starts
at `p` with velocity a positive multiple of the image of `v` under the derivative of the inverse
chart. -/
theorem exists_curve_of_chart {F H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ φ.source) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ s : ℝ, 0 ≤ s → φ p + s • v ∈ H) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ ∧ (∀ s, 0 ≤ s → γ s ∈ F) ∧ γ 0 = p ∧
      HasDerivWithinAt γ (δ • fderiv ℝ φ.symm (φ p) v) (Set.Ici 0) 0 := by
  have hy : φ p ∈ φ.target := φ.map_source hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) hy
  set δ : ℝ := ρ / (‖v‖ + 1) with hδdef
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have hδ : 0 < δ := div_pos hρ hv1
  have hδv : δ * ‖v‖ < ρ := by
    rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ hv1]
    nlinarith [norm_nonneg v]
  refine ⟨fun s => φ.symm (φ p + (δ * (s / (1 + s ^ 2))) • v), δ, hδ, fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := slowParam_mem hδ.le hs
    have hmem : φ p + (δ * (s / (1 + s ^ 2))) • v ∈ φ.target ∩ H := by
      refine ⟨hball ?_, hv _ h0⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg h0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)) hδv
    rw [← hF] at hmem
    obtain ⟨x, ⟨hxs, hxF⟩, hx⟩ := hmem
    show φ.symm (φ p + (δ * (s / (1 + s ^ 2))) • v) ∈ F
    rw [← hx, φ.left_inv hxs]
    exact hxF
  · show φ.symm (φ p + (δ * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) • v) = p
    simp [φ.left_inv hp]
  · have hc : HasDerivAt (fun s : ℝ => φ p + (δ * (s / (1 + s ^ 2))) • v) (δ • v) 0 :=
      ((hasDerivAt_slowParam δ).smul_const v).const_add (φ p)
    have hD : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ p))
        (φ p + (δ * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) • v) := by
      have : φ p + (δ * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) • v = φ p := by simp
      rw [this]
      exact (differentiableAt_chart_symm hφ hy).hasFDerivAt
    have h := hD.comp_hasDerivAt (0 : ℝ) hc
    rw [map_smul] at h
    exact h.hasDerivWithinAt

/-- A vector of `ℝ³` is the combination of the three coordinate vectors with its coordinates as
coefficients. -/
theorem eq_sum_single_three (z : EuclideanSpace ℝ (Fin 3)) :
    z = z 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      z 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      z 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- A vector orthogonal to the images of the second and third coordinate vectors under the
derivative of the inverse of a chart pairs with every vector `x` as a fixed multiple of the first
coordinate of the image of `x` under the derivative of the chart. -/
theorem inner_eq_mul_of_chart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) {a : EuclideanSpace ℝ (Fin 3)}
    (h1 : inner ℝ a (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = 0)
    (h2 : inner ℝ a (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a x = fderiv ℝ φ p x 0 *
      inner ℝ a (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := by
  conv_lhs => rw [← fderiv_chart_symm_comp hφ hp x, eq_sum_single_three (fderiv ℝ φ p x)]
  simp only [map_add, map_smul, inner_add_right, inner_smul_right, h1, h2]
  ring

/-- Two unit vectors of `ℝ³` that pair with every vector as multiples of one and the same linear
function are equal or opposite. -/
theorem eq_or_eq_neg_of_inner_eq_mul {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) {f : EuclideanSpace ℝ (Fin 3) → ℝ} {c c' : ℝ}
    (hac : ∀ x, inner ℝ a x = f x * c) (hbc : ∀ x, inner ℝ b x = f x * c') :
    b = a ∨ b = -a := by
  have hc : c ≠ 0 := by
    rintro rfl
    have h := hac a
    rw [mul_zero, real_inner_self_eq_norm_sq, ha] at h
    norm_num at h
  have h : c • b = c' • a := by
    refine ext_inner_right ℝ fun x => ?_
    rw [inner_smul_left, inner_smul_left, hac, hbc]
    simp only [conj_trivial]
    ring
  have hb' : b = (c' / c) • a := by
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hk : |c' / c| = 1 := by
    have h3 := congrArg norm hb'
    rw [norm_smul, ha, hb, Real.norm_eq_abs, mul_one] at h3
    exact h3.symm
  rcases (abs_eq (zero_le_one' ℝ)).1 hk with h1 | h1
  · left
    rw [hb', h1, one_smul]
  · right
    rw [hb', h1, neg_one_smul]

/-- The functional of a normal vector, from a chart of a surface.  Let the chart `φ` carry the
part of `F` in its domain onto the part of a set `H` in its range, and let the rays from `φ p` in
the directions of the second and third coordinate vectors stay in `H`.  A vector `a` orthogonal
to the velocities of all curves of `F` that start at `p` pairs with every vector `x` as a fixed
multiple of the first coordinate of the image of `x` under the derivative of `φ` at `p`. -/
theorem inner_eq_mul_of_surface_chart {F H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ φ.source)
    (h1 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ H)
    (h2 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ H)
    {a : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = p → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ a w = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a x = fderiv ℝ φ p x 0 *
      inner ℝ a (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := by
  refine inner_eq_mul_of_chart hφ hp ?_ ?_ x
  · obtain ⟨γ, δ, hδ, hγF, hγ0, hγ⟩ := exists_curve_of_chart hφ hF hp h1
    have h := ha γ _ hγF hγ0 hγ
    rw [inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left hδ.ne'
  · obtain ⟨γ, δ, hδ, hγF, hγ0, hγ⟩ := exists_curve_of_chart hφ hF hp h2
    have h := ha γ _ hγF hγ0 hγ
    rw [inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left hδ.ne'

/-- The image under a chart of a point of the surface in its domain lies in the model set. -/
theorem chart_mem_of_mem {F H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ φ.source) (hpF : p ∈ F) : φ p ∈ H :=
  (hF ▸ Set.mem_image_of_mem φ ⟨hp, hpF⟩ : φ p ∈ φ.target ∩ H).2

/-- At a point of a smooth surface in `ℝ³`, with or without boundary, two unit vectors that are
orthogonal to the velocities of all curves of the surface starting at the point are equal or
opposite. -/
theorem normal_eq_or_eq_neg {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hpF : p ∈ F)
    (hchart : IsSurfaceAt F p ∨ IsSurfaceWithEdgeAt F C p) {a b : EuclideanSpace ℝ (Fin 3)}
    (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
    (ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = p → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ a w = 0)
    (hb : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = p → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ b w = 0) :
    b = a ∨ b = -a := by
  rcases hchart with ⟨φ, hφ, hp, hF⟩ | ⟨φ, hφ, hp, hF, -⟩
  · have hy : φ p 0 = 0 := chart_mem_of_mem hF hp hpF
    have h1 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := fun s _ => by simp [hy]
    have h2 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := fun s _ => by simp [hy]
    exact eq_or_eq_neg_of_inner_eq_mul ha1 hb1 (f := fun x => fderiv ℝ φ p x 0)
      (inner_eq_mul_of_surface_chart hφ hF hp h1 h2 ha)
      (inner_eq_mul_of_surface_chart hφ hF hp h1 h2 hb)
  · have hy : φ p 0 = 0 ∧ 0 ≤ φ p 1 := chart_mem_of_mem hF hp hpF
    have h1 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s hs => by
      have h3 : (φ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = φ p 1 + s := by simp
      exact ⟨by simp [hy.1], by rw [h3]; linarith [hy.2]⟩
    have h2 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s _ => by
      refine ⟨by simp [hy.1], ?_⟩
      simpa using hy.2
    exact eq_or_eq_neg_of_inner_eq_mul ha1 hb1 (f := fun x => fderiv ℝ φ p x 0)
      (inner_eq_mul_of_surface_chart hφ hF hp h1 h2 ha)
      (inner_eq_mul_of_surface_chart hφ hF hp h1 h2 hb)

/-- At a point of the boundary curve of a smooth surface in `ℝ³`, two unit normal vectors `a` and
`b` are equal as soon as, for every curve of the surface starting at the point with velocity `w`,
the determinants `det (w, a, ℓ)` and `det (w, b, ℓ)` are both nonnegative, where `ℓ ≠ 0` is the
velocity of a curve that runs in the boundary through the point. -/
theorem normal_eq_of_edge {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hcC : ∀ t, c t ∈ C) (hc : HasDerivAt c ℓ t₀) (hℓ : ℓ ≠ 0)
    (hchart : IsSurfaceWithEdgeAt F C (c t₀)) {a b : EuclideanSpace ℝ (Fin 3)}
    (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
    (ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = c t₀ → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ a w = 0 ∧ 0 ≤ (Matrix.of ![w.ofLp, a.ofLp, ℓ.ofLp]).det)
    (hb : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = c t₀ → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ b w = 0 ∧ 0 ≤ (Matrix.of ![w.ofLp, b.ofLp, ℓ.ofLp]).det) :
    b = a := by
  obtain ⟨φ, hφ, hp, hF, hC⟩ := hchart
  have hy : φ (c t₀) 0 = 0 ∧ φ (c t₀) 1 = 0 := chart_mem_of_mem hC hp (hcC t₀)
  have h1 : ∀ s : ℝ, 0 ≤ s → φ (c t₀) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s hs => by
    have h3 : (φ (c t₀) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = φ (c t₀) 1 + s := by
      simp
    exact ⟨by simp [hy.1], by rw [h3]; linarith [hy.2]⟩
  have h2 : ∀ s : ℝ, 0 ≤ s → φ (c t₀) + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s _ => by
    refine ⟨by simp [hy.1], ?_⟩
    simpa using hy.2.ge
  have hfa := inner_eq_mul_of_surface_chart hφ hF hp h1 h2
    (fun γ w h h0 hd => (ha γ w h h0 hd).1)
  have hfb := inner_eq_mul_of_surface_chart hφ hF hp h1 h2
    (fun γ w h h0 hd => (hb γ w h h0 hd).1)
  rcases eq_or_eq_neg_of_inner_eq_mul ha1 hb1 (f := fun x => fderiv ℝ φ (c t₀) x 0) hfa hfb
    with h | h
  · exact h
  exfalso
  -- the velocity of the boundary curve, read in the chart, points along the third axis
  have hev : ∀ᶠ t in 𝓝 t₀, c t ∈ φ.source :=
    hc.continuousAt.eventually (φ.open_source.mem_nhds hp)
  have hcomp : HasDerivAt (fun t => φ (c t)) (fderiv ℝ φ (c t₀) ℓ) t₀ :=
    (differentiableAt_chart hφ hp).hasFDerivAt.comp_hasDerivAt t₀ hc
  have hDℓ : ∀ k : Fin 3, k ≠ 2 → fderiv ℝ φ (c t₀) ℓ k = 0 := by
    intro k hk
    have hk' : HasDerivAt (fun t => φ (c t) k) (fderiv ℝ φ (c t₀) ℓ k) t₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t₀ hcomp
    have h0 : HasDerivAt (fun t => φ (c t) k) 0 t₀ := by
      refine (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun t ht => ?_)
      have hyt : φ (c t) 0 = 0 ∧ φ (c t) 1 = 0 := chart_mem_of_mem hC ht (hcC t)
      fin_cases k
      · exact hyt.1
      · exact hyt.2
      · exact absurd rfl hk
    exact hk'.unique h0
  -- a curve that enters the surface across the boundary
  obtain ⟨γ, δ, hδ, hγF, hγ0, hγ⟩ := exists_curve_of_chart hφ hF hp h1
  have hwa := ha γ _ hγF hγ0 hγ
  have hwb := hb γ _ hγF hγ0 hγ
  set w : EuclideanSpace ℝ (Fin 3) :=
    δ • fderiv ℝ φ.symm (φ (c t₀)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) with hw
  have hdet : (Matrix.of ![w.ofLp, a.ofLp, ℓ.ofLp]).det = 0 := by
    have hneg : (Matrix.of ![w.ofLp, b.ofLp, ℓ.ofLp]).det =
        -(Matrix.of ![w.ofLp, a.ofLp, ℓ.ofLp]).det := by
      rw [h]
      simp [Matrix.det_fin_three]
      ring
    linarith [hwa.2, hwb.2]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hcomb : v 0 • w + v 1 • a + v 2 • ℓ = 0 := by
    ext j
    have hj := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply] at hj
    simpa using hj
  have hv1 : v 1 = 0 := by
    have h3 := congrArg (fun z => inner ℝ a z) hcomb
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at h3
    rw [hwa.1, real_inner_self_eq_norm_sq, ha1, hfa ℓ, hDℓ 0 (by decide)] at h3
    simpa using h3
  have hDw : fderiv ℝ φ (c t₀) w = δ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    rw [hw, map_smul, fderiv_chart_comp_symm hφ hp]
  have hv0' : v 0 = 0 := by
    have h3 := congrArg (fun z => fderiv ℝ φ (c t₀) z 1) hcomb
    simp only [map_add, map_smul, hv1, zero_smul, add_zero, hDw, map_zero] at h3
    have h4 : v 0 * δ + v 2 * fderiv ℝ φ (c t₀) ℓ 1 = 0 := by simpa using h3
    rw [hDℓ 1 (by decide), mul_zero, add_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_right hδ.ne'
  have hv2 : v 2 = 0 := by
    rw [hv0', hv1, zero_smul, zero_smul, zero_add, zero_add] at hcomb
    exact (smul_eq_zero.1 hcomb).resolve_right hℓ
  refine hv0 ?_
  ext i
  fin_cases i
  · exact hv0'
  · exact hv1
  · exact hv2

/-- **The positive normal of an oriented surface with boundary is unique.**  Let `F` be a
connected set in `ℝ³` that is a smooth surface near its points off a link `L` with at least one
component, and a smooth surface with boundary curve `L` near the points of `L`.  Let `ν` and `ν'`
be vector fields, continuous on `F`, that have length one at the points of `F`, are orthogonal
there to the velocity `w` of every curve that starts at time `0` and stays in `F`, and satisfy
`det (w, ν, L_i'(t)) ≥ 0`, respectively `det (w, ν', L_i'(t)) ≥ 0`, whenever such a curve starts
at the point `L i t`.  Then `ν` and `ν'` agree on `F`. -/
theorem normal_eq_of_orientedSurface {n : ℕ} (hn : n ≠ 0)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hconn : IsPreconnected F) (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : ContinuousOn ν F) (hν' : ContinuousOn ν' F)
    (h1 : ∀ p ∈ F, ‖ν p‖ = 1) (h1' : ∀ p ∈ F, ‖ν' p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    (ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν' (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν' (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) : ν p = ν' p := by
  have hsub : ∀ q ∈ L.carrier, q ∈ F := fun q hq => mem_of_isSurfaceWithEdgeAt (hedge q hq) hq
  -- at every point of the surface the two normals are equal or opposite
  have hdich : ∀ q ∈ F, ν' q = ν q ∨ ν' q = -ν q := by
    intro q hq
    have hchart : IsSurfaceAt F q ∨ IsSurfaceWithEdgeAt F L.carrier q := by
      by_cases hqL : q ∈ L.carrier
      · exact Or.inr (hedge q hqL)
      · exact Or.inl (hint q ⟨hq, hqL⟩)
    refine normal_eq_or_eq_neg hq hchart (h1 q hq) (h1' q hq) (fun γ w hγ h0 hd => ?_)
      (fun γ w hγ h0 hd => ?_)
    · have h := (ho γ w hγ hd).1
      rwa [h0] at h
    · have h := (ho' γ w hγ hd).1
      rwa [h0] at h
  have hsign : ∀ q ∈ F, inner ℝ (ν q) (ν' q) = (1 : ℝ) ∨ inner ℝ (ν q) (ν' q) = (-1 : ℝ) := by
    intro q hq
    rcases hdich q hq with h | h
    · left
      rw [h, real_inner_self_eq_norm_sq, h1 q hq]
      norm_num
    · right
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq, h1 q hq]
      norm_num
  -- they are equal at a point of the link
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hp₀L : L i₀ 0 ∈ L.carrier := Set.mem_iUnion.2 ⟨i₀, 0, rfl⟩
  have hp₀ : L i₀ 0 ∈ F := hsub _ hp₀L
  have heq₀ : ν' (L i₀ 0) = ν (L i₀ 0) := by
    have hcC : ∀ t, L i₀ t ∈ L.carrier := fun t => Set.mem_iUnion.2 ⟨i₀, t, rfl⟩
    refine normal_eq_of_edge (F := F) (c := L i₀) (ℓ := deriv (L i₀) 0) (t₀ := 0) hcC
      (((L.contDiff i₀).differentiable (by simp)).differentiableAt.hasDerivAt)
      (L.deriv_ne_zero i₀ 0) (hedge _ hp₀L) (h1 _ hp₀) (h1' _ hp₀)
      (fun γ w hγ h0 hd => ?_) (fun γ w hγ h0 hd => ?_)
    · have h := ho γ w hγ hd
      have h2 := h.2 i₀ 0 h0
      rw [h0] at h h2
      exact ⟨h.1, h2⟩
    · have h := ho' γ w hγ hd
      have h2 := h.2 i₀ 0 h0
      rw [h0] at h h2
      exact ⟨h.1, h2⟩
  have hs₀ : inner ℝ (ν (L i₀ 0)) (ν' (L i₀ 0)) = (1 : ℝ) := by
    rw [heq₀, real_inner_self_eq_norm_sq, h1 _ hp₀]
    norm_num
  -- the sign is constant on the connected surface
  have hs : inner ℝ (ν p) (ν' p) = (1 : ℝ) := by
    rcases hsign p hp with h | h
    · exact h
    · exfalso
      have hcont : ContinuousOn (fun q => inner ℝ (ν q) (ν' q)) F := hν.inner hν'
      have hIcc := hconn.intermediate_value hp hp₀ hcont
      rw [h, hs₀] at hIcc
      obtain ⟨q, hq, hq0⟩ := hIcc (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from
        ⟨by norm_num, by norm_num⟩)
      have hq0' : inner ℝ (ν q) (ν' q) = (0 : ℝ) := hq0
      rcases hsign q hq with h' | h' <;> rw [h'] at hq0' <;> norm_num at hq0'
  rcases hdich p hp with h | h
  · exact h.symm
  · exfalso
    rw [h, inner_neg_right, real_inner_self_eq_norm_sq, h1 p hp] at hs
    norm_num at hs

end Knot

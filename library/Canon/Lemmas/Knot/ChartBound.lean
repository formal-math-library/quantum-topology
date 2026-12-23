/-
Two facts about a flattening chart of a surface in space: a Hadamard bound and tangency.
-/
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.SeifertNormal

/-!
# A Hadamard bound and tangency in a flattening chart

Let `φ` be a chart of the smooth structure of `ℝ³` that flattens a surface onto the coordinate
plane `y₀ = 0`, or onto the half-plane `y₀ = 0 ≤ y₁` of it.

* `Knot.exists_abs_le_mul_abs_chart_zero`: a smooth function on the domain of the chart that
  vanishes on the surface is bounded, near a point of the surface, by a multiple of the absolute
  value of the first chart coordinate (for a half-plane: at the points whose second chart
  coordinate is nonnegative).
* `Knot.fderiv_chart_apply_zero_of_inner_eq_zero`: a vector orthogonal to a unit normal of the
  surface is mapped by the derivative of the chart into the coordinate plane.

Together they say that a vector field tangent to the surface changes the first chart coordinate
at a rate bounded by that coordinate; by Grönwall's lemma its orbits through the surface stay in
the surface (`Knot.exists_orbit_box`).
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- **A Hadamard bound in a chart.**  Let `G` be a smooth function on the domain of a chart `φ`
of `ℝ³` that vanishes at the points where the first chart coordinate is `0` and the second chart
coordinate satisfies `P`.  Then near a point `p` with first chart coordinate `0`, at the points
whose second chart coordinate satisfies `P`, the function `G` is bounded by a multiple of the
absolute value of the first chart coordinate. -/
theorem exists_abs_le_mul_abs_chart_zero
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiffOn ℝ ∞ G φ.source) {P : ℝ → Prop}
    (hG0 : ∀ q ∈ φ.source, φ q 0 = 0 → P (φ q 1) → G q = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hp0 : φ p 0 = 0) :
    ∃ (M : ℝ) (W : Set (EuclideanSpace ℝ (Fin 3))), IsOpen W ∧ p ∈ W ∧ W ⊆ φ.source ∧
      ∀ q ∈ W, P (φ q 1) → |G q| ≤ M * |φ q 0| := by
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  have hgs : ContDiffOn ℝ ∞ (G ∘ φ.symm) φ.target := hG.comp hsymm φ.mapsTo_symm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hp)
  have hcb : Metric.closedBall (φ p) (r / 2) ⊆ φ.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hfc : ContinuousOn (fderiv ℝ (G ∘ φ.symm)) (Metric.closedBall (φ p) (r / 2)) :=
    (hgs.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).mono hcb
  obtain ⟨M, hM⟩ := (isCompact_closedBall (φ p) (r / 2)).exists_bound_of_continuousOn hfc
  have hr2 : 0 < r / 2 := by linarith
  refine ⟨M, φ.source ∩ φ ⁻¹' Metric.ball (φ p) (r / 2), ?_, ?_, ?_, ?_⟩
  · exact φ.isOpen_inter_preimage Metric.isOpen_ball
  · exact ⟨hp, show φ p ∈ Metric.ball (φ p) (r / 2) from Metric.mem_ball_self hr2⟩
  · exact inter_subset_left
  intro q hqW hP
  have hq : q ∈ φ.source := hqW.1
  have hqb' : φ q ∈ Metric.ball (φ p) (r / 2) := hqW.2
  set y' : EuclideanSpace ℝ (Fin 3) :=
    φ q - φ q 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hy'
  have hy'0 : y' 0 = 0 := by simp [hy']
  have hy'1 : y' 1 = φ q 1 := by simp [hy']
  have hy'2 : y' 2 = φ q 2 := by simp [hy']
  have hy'b : y' ∈ Metric.ball (φ p) (r / 2) := by
    rw [Metric.mem_ball] at hqb' ⊢
    refine lt_of_le_of_lt ?_ hqb'
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    simp only [Fin.sum_univ_three, hy'0, hy'1, hy'2, hp0]
    have h1 : 0 ≤ dist (φ q 0) 0 ^ 2 := by positivity
    have h2 : dist (0 : ℝ) 0 ^ 2 = 0 := by simp
    linarith
  have hy't : y' ∈ φ.target := hcb (Metric.ball_subset_closedBall hy'b)
  have hgy' : (G ∘ φ.symm) y' = 0 := by
    apply hG0 (φ.symm y') (φ.map_target hy't)
    · rw [φ.right_inv hy't]
      exact hy'0
    · rw [φ.right_inv hy't, hy'1]
      exact hP
  have hgy : (G ∘ φ.symm) (φ q) = G q := by simp [φ.left_inv hq]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G ∘ φ.symm)
    (s := Metric.ball (φ p) (r / 2)) (C := M)
    (fun x hx => (hgs.differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds (hcb (Metric.ball_subset_closedBall hx))))
    (fun x hx => hM x (Metric.ball_subset_closedBall hx)) (convex_ball _ _) hy'b hqb'
  rw [hgy', sub_zero, hgy, Real.norm_eq_abs] at hmv
  have hnorm : ‖φ q - y'‖ = |φ q 0| := by
    rw [hy', sub_sub_cancel, norm_smul]
    simp
  rw [hnorm] at hmv
  exact hmv

/-- **Tangency in a chart.**  Let the chart `φ` carry the part of `F` in its domain onto the part
of a model set `H` in its range, where `H` contains with each of its points the rays from that
point in the directions of the second and third coordinate vectors (the plane `y₀ = 0`, or the
half-plane `y₀ = 0 ≤ y₁`).  Then the derivative of the chart maps a vector orthogonal to a unit
normal of `F` at a point of `F` to a vector with vanishing first coordinate. -/
theorem fderiv_chart_apply_zero_of_inner_eq_zero
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {F H : Set (EuclideanSpace ℝ (Fin 3))} (hF : φ '' (φ.source ∩ F) = φ.target ∩ H)
    (hH : ∀ y ∈ H, (∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ H) ∧
      ∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ H)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal F ν)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ φ.source) (hqF : q ∈ F)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : inner ℝ (ν q) v = 0) : fderiv ℝ φ q v 0 = 0 := by
  obtain ⟨h1, h2⟩ := hH (φ q) (chart_mem_of_mem hF hq hqF)
  have key := inner_eq_mul_of_surface_chart hφ hF hq h1 h2 (a := ν q) (fun γ w hγ h0 hd => by
    have := hν.inner_eq_zero γ w hγ hd
    rwa [h0] at this)
  have hc : inner ℝ (ν q)
      (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) ≠ 0 := by
    intro hc0
    have h3 := key (ν q)
    rw [hc0, mul_zero, real_inner_self_eq_norm_sq, hν.norm_eq_one q hqF] at h3
    norm_num at h3
  have h4 := key v
  rw [hv] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_right hc

end Knot

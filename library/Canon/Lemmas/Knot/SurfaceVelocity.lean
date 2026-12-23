/-
Velocities of curves in a smooth surface with edge, read in a flattening chart.
-/
import Canon.Lemmas.Knot.SeifertNormal

/-!
# Velocities of curves in a surface

For a subset `S` of `ℝ³`, a vector `w` is a *velocity of `S` at `q`* (`Knot.IsVelocityIn S q w`)
if some curve starts at `q`, stays in `S` and has velocity `w` at its start.  In a chart that
carries `S` onto a model set contained in coordinate planes, the velocities of `S` are read off
the chart: the derivative of the chart kills the corresponding coordinates, and the image under
the derivative of the inverse chart of a direction in which the model set contains rays is a
velocity.  So the velocities of a smooth surface at a point off its edge form a plane, and the
velocities of the edge curve at a point form a line.

## Main definitions and statements

* `Knot.IsVelocityIn`: velocities of curves in a set.
* `Knot.isVelocityIn_of_chart`, `Knot.IsVelocityIn.fderiv_chart_apply_eq_zero`: the two
  directions of the dictionary.
* `Knot.isVelocityIn_iff_of_isSurfaceChart`, `Knot.isVelocityIn_iff_of_isEdgeChart`: the plane of
  velocities of a surface and the line of velocities of its edge.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- The vector `w` is the velocity at `q` of a curve that starts at `q` and stays in the
set `S`. -/
def IsVelocityIn (S : Set (EuclideanSpace ℝ (Fin 3))) (q w : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = q ∧ (∀ s, 0 ≤ s → γ s ∈ S) ∧
    HasDerivWithinAt γ w (Ici 0) 0

/-- A velocity of a set is a velocity of every larger set. -/
theorem IsVelocityIn.mono {S T : Set (EuclideanSpace ℝ (Fin 3))} {q w : EuclideanSpace ℝ (Fin 3)}
    (h : IsVelocityIn S q w) (hST : S ⊆ T) :
    IsVelocityIn T q w := by
  obtain ⟨γ, h0, hγ, hd⟩ := h
  exact ⟨γ, h0, fun s hs => hST (hγ s hs), hd⟩

/-- **Velocities from a chart.**  Let the chart `φ` carry the part of `S` in its domain onto the
part of a model set `H` in its range.  If the ray from `φ p` in the direction `v` stays in `H`,
the image of `v` under the derivative of the inverse chart is a velocity of `S` at `p`. -/
theorem isVelocityIn_of_chart {S H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ H) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ s : ℝ, 0 ≤ s → φ p + s • v ∈ H) :
    IsVelocityIn S p (fderiv ℝ φ.symm (φ p) v) := by
  obtain ⟨γ, δ, hδ, hγS, hγ0, hγ⟩ := exists_curve_of_chart hφ hS hp hv
  refine ⟨fun s => γ (δ⁻¹ * s), by simp [hγ0], fun s hs => hγS _ (by positivity), ?_⟩
  have h1 : HasDerivWithinAt (fun s : ℝ => δ⁻¹ * s) δ⁻¹ (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul δ⁻¹).hasDerivWithinAt
  have h2 : HasDerivWithinAt γ (δ • fderiv ℝ φ.symm (φ p) v) (Ici 0) (δ⁻¹ * 0) := by
    rw [mul_zero]
    exact hγ
  have h3 := h2.scomp (0 : ℝ) h1 fun s hs => by
    show (0 : ℝ) ≤ δ⁻¹ * s
    have : 0 ≤ s := hs
    positivity
  rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at h3
  exact h3

/-- **The derivative of a chart on velocities.**  Let the chart `φ` carry the part of `S` in its
domain onto the part of a model set `H` in its range, and let the coordinate `i` vanish on `H`.
Then the derivative of `φ` at a point `p` of its domain sends every velocity of `S` at `p` to a
vector whose coordinate `i` vanishes. -/
theorem IsVelocityIn.fderiv_chart_apply_eq_zero {S H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ H) {i : Fin 3} (hH : ∀ y ∈ H, y i = 0)
    {p w : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ φ.source) (h : IsVelocityIn S p w) : fderiv ℝ φ p w i = 0 := by
  obtain ⟨γ, hγ0, hγS, hγ⟩ := h
  have hφd : HasFDerivAt φ (fderiv ℝ φ p) (γ 0) := by
    rw [hγ0]
    exact (differentiableAt_chart hφ hp).hasFDerivAt
  have h1 : HasDerivWithinAt (fun s => φ (γ s)) (fderiv ℝ φ p w) (Ici 0) 0 :=
    hφd.comp_hasDerivWithinAt (0 : ℝ) hγ
  have h2 : HasDerivWithinAt (fun s => φ (γ s) i) (fderiv ℝ φ p w i) (Ici 0) 0 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      (0 : ℝ) h1
  -- near `0` the curve stays in the domain of the chart, where the coordinate vanishes
  have hcont : ContinuousWithinAt γ (Ici 0) 0 := hγ.continuousWithinAt
  have hsrc : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), γ s ∈ φ.source :=
    hcont.eventually (by rw [hγ0]; exact φ.open_source.mem_nhds hp)
  have hzero : (fun s => φ (γ s) i) =ᶠ[𝓝[Ici 0] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hsrc, self_mem_nhdsWithin] with s hs hs0
    have h3 : φ (γ s) ∈ φ '' (φ.source ∩ S) := mem_image_of_mem _ ⟨hs, hγS s hs0⟩
    rw [hS] at h3
    exact hH _ h3.2
  have h0 : φ (γ 0) i = 0 := by
    have h3 : φ (γ 0) ∈ φ '' (φ.source ∩ S) :=
      mem_image_of_mem _ ⟨by rw [hγ0]; exact hp, hγS 0 le_rfl⟩
    rw [hS] at h3
    exact hH _ h3.2
  have h4 : HasDerivWithinAt (fun s => φ (γ s) i) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq hzero h0
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h2 h4

/-- A vector is the image under the derivative of the inverse chart of its image under the
derivative of the chart, written with coordinates. -/
theorem eq_fderiv_symm_sum
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (w : EuclideanSpace ℝ (Fin 3)) :
    w = fderiv ℝ φ p w 0 • fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      fderiv ℝ φ p w 1 • fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      fderiv ℝ φ p w 2 • fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  conv_lhs => rw [← fderiv_chart_symm_comp hφ hp w, eq_sum_single_three (fderiv ℝ φ p w)]
  simp only [map_add, map_smul]

/-- **The plane of velocities of a surface.**  In a chart that flattens the set `F` to the plane
`y₀ = 0`, the velocities of `F` at a point `p` of `F` in the domain are the vectors that the
derivative of the chart sends into that plane. -/
theorem isVelocityIn_iff_of_isSurfaceChart {F : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source)
    (hpF : p ∈ F) {w : EuclideanSpace ℝ (Fin 3)} : IsVelocityIn F p w ↔ fderiv ℝ φ p w 0 = 0 := by
  refine ⟨fun h => h.fderiv_chart_apply_eq_zero hφ hF (fun y hy => hy) hp, fun h => ?_⟩
  have hy : φ p 0 = 0 := chart_mem_of_mem hF hp hpF
  have h1 := isVelocityIn_of_chart hφ hF hp (v := fderiv ℝ φ p w) fun s _ => by
    show (φ p + s • fderiv ℝ φ p w) 0 = 0
    simp [hy, h]
  rwa [fderiv_chart_symm_comp hφ hp] at h1

/-- **The line of velocities of an edge.**  In a chart that carries the set `C` to the axis
`y₀ = y₁ = 0`, the velocities of `C` at a point `p` of `C` in the domain are the vectors that the
derivative of the chart sends into that axis. -/
theorem isVelocityIn_iff_of_isEdgeChart {C : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hC : φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0})
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ φ.source) (hpC : p ∈ C) {w : EuclideanSpace ℝ (Fin 3)} :
    IsVelocityIn C p w ↔ fderiv ℝ φ p w 0 = 0 ∧ fderiv ℝ φ p w 1 = 0 := by
  refine ⟨fun h => ⟨h.fderiv_chart_apply_eq_zero hφ hC (fun y hy => hy.1) hp,
    h.fderiv_chart_apply_eq_zero hφ hC (fun y hy => hy.2) hp⟩, fun h => ?_⟩
  have hy : φ p 0 = 0 ∧ φ p 1 = 0 := chart_mem_of_mem hC hp hpC
  have h1 := isVelocityIn_of_chart hφ hC hp (v := fderiv ℝ φ p w) fun s _ => by
    show (φ p + s • fderiv ℝ φ p w) 0 = 0 ∧ (φ p + s • fderiv ℝ φ p w) 1 = 0
    simp [hy.1, hy.2, h.1, h.2]
  rwa [fderiv_chart_symm_comp hφ hp] at h1

end Knot

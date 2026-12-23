/-
Tangent cones of surfaces in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertNormal
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Tangent cones of surfaces in `ℝ³`

The tangent vectors of a subset of a normed space can be taken as the velocities of its curves or
as the members of Mathlib's tangent cones.  This file compares the two for surfaces in `ℝ³`.

* `Knot.mem_posTangentConeAt_of_hasDerivWithinAt`: the initial velocity of a curve of a set is in
  the positive tangent cone.
* `Knot.fderiv_eq_zero_of_mem_tangentConeAt`, `Knot.fderiv_nonneg_of_mem_posTangentConeAt`: the
  differential of a function that vanishes, or is non-negative, on a set, at a zero of it.
* `Knot.inner_eq_zero_of_mem_tangentConeAt`: a vector orthogonal to the curves of a surface at a
  point is orthogonal to its tangent cone.
* `Knot.eq_or_eq_neg_of_tangentConeAt`: a surface has at each point only two unit vectors
  orthogonal to its tangent cone.
-/

open scoped Manifold ContDiff Topology NNReal
open Filter

noncomputable section

namespace Knot

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {p w : E}

/-- The positive tangent cone lies in the two-sided one. -/
theorem posTangentConeAt_subset_tangentConeAt : posTangentConeAt s p ⊆ tangentConeAt ℝ s p := by
  intro y hy
  obtain ⟨α, l, hl, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  exact mem_tangentConeAt_of_seq l (fun n => (c n : ℝ)) d hd₀ hds hcd

/-- The velocity at time `0` of a curve that stays in a set from then on belongs to the positive
tangent cone of the set. -/
theorem mem_posTangentConeAt_of_hasDerivWithinAt {γ : ℝ → E} (hγ : ∀ t, 0 ≤ t → γ t ∈ s)
    (h : HasDerivWithinAt γ w (Set.Ici 0) 0) : w ∈ posTangentConeAt s (γ 0) := by
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp h.Ioi_of_Ici
  have hc : Tendsto (fun t : ℝ => γ t - γ 0) (𝓝[>] 0) (𝓝 0) := by
    have := (h.continuousWithinAt.mono Set.Ioi_subset_Ici_self).tendsto
    simpa using this.sub_const (γ 0)
  refine mem_tangentConeAt_of_seq (R := ℝ≥0) (𝓝[>] (0 : ℝ)) (fun t => (t⁻¹).toNNReal)
    (fun t => γ t - γ 0) hc ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [add_sub_cancel]
    exact hγ t (le_of_lt ht)
  · refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp [slope_def_module, NNReal.smul_def, Real.coe_toNNReal _ (inv_pos.2 ht').le]

/-- The differential at `p` of a function that is equal to `g p` on the set `s` near `p` vanishes
on the tangent cone of `s` at `p`. -/
theorem fderiv_eq_zero_of_mem_tangentConeAt {g : E → ℝ} {g' : E →L[ℝ] ℝ}
    (hg : HasFDerivAt g g' p) (h : ∀ᶠ x in 𝓝[s] p, g x = g p) (hw : w ∈ tangentConeAt ℝ s p) :
    g' w = 0 := by
  obtain ⟨α, l, hl, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  have hlim := hg.hasFDerivWithinAt.lim (s := s) hd₀ hds hcd
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have ht : Tendsto (fun n => p + d n) l (𝓝[s] p) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  filter_upwards [ht.eventually h] with n hn
  rw [hn, sub_self, smul_zero]

/-- The differential at a zero `p` of a function that is non-negative on the set `s` is
non-negative on the positive tangent cone of `s` at `p`. -/
theorem fderiv_nonneg_of_mem_posTangentConeAt {g : E → ℝ} {g' : E →L[ℝ] ℝ}
    (hg : HasFDerivAt g g' p) (h0 : g p = 0) (h : ∀ x ∈ s, 0 ≤ g x)
    (hw : w ∈ posTangentConeAt s p) : 0 ≤ g' w :=
  IsLocalMinOn.hasFDerivWithinAt_nonneg
    (eventually_mem_nhdsWithin.mono fun x hx => h0 ▸ h x hx) hg.hasFDerivWithinAt hw

end NormedSpace

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} {p a b : EuclideanSpace ℝ (Fin 3)}

/-- In a chart in which the set lies in the plane of the first coordinate zero, the differential
of the chart maps the tangent cone into that plane. -/
theorem fderiv_chart_apply_zero_of_mem_tangentConeAt
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {H : Set (EuclideanSpace ℝ (Fin 3))} (hH : ∀ y ∈ H, y 0 = 0)
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) (hp : p ∈ φ.source) (hpF : p ∈ F)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tangentConeAt ℝ F p) : fderiv ℝ φ p w 0 = 0 := by
  have h1 := (EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      (differentiableAt_chart hφ hp).hasFDerivAt
  refine fderiv_eq_zero_of_mem_tangentConeAt h1 ?_ hw
  filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hp), self_mem_nhdsWithin] with x hx hxF
  show φ x 0 = φ p 0
  rw [hH _ (chart_mem_of_mem hF hx hxF), hH _ (chart_mem_of_mem hF hp hpF)]

/-- A vector orthogonal to the velocities of the curves of a surface at a point, boundary points
included, is orthogonal to the tangent cone of the surface there. -/
theorem inner_eq_zero_of_mem_tangentConeAt (hpF : p ∈ F)
    (hchart : IsSurfaceAt F p ∨ IsSurfaceWithEdgeAt F C p)
    (ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = p → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ a w = 0)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tangentConeAt ℝ F p) : inner ℝ a w = 0 := by
  rcases hchart with ⟨φ, hφ, hp, hF⟩ | ⟨φ, hφ, hp, hF, -⟩
  · have hy : φ p 0 = 0 := chart_mem_of_mem hF hp hpF
    rw [inner_eq_mul_of_surface_chart hφ hF hp (fun s _ => by simp [hy])
      (fun s _ => by simp [hy]) ha w,
      fderiv_chart_apply_zero_of_mem_tangentConeAt hφ (fun y hy => hy) hF hp hpF hw, zero_mul]
  · have hy : φ p 0 = 0 ∧ 0 ≤ φ p 1 := chart_mem_of_mem hF hp hpF
    rw [inner_eq_mul_of_surface_chart hφ hF hp (fun s hs => ⟨by simp [hy.1], by
      have h3 : (φ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = φ p 1 + s := by simp
      rw [h3]; linarith [hy.2]⟩) (fun s _ => ⟨by simp [hy.1], by simpa using hy.2⟩) ha w,
      fderiv_chart_apply_zero_of_mem_tangentConeAt hφ (fun y hy => hy.1) hF hp hpF hw, zero_mul]

/-- At a point of a surface, boundary points included, two unit vectors orthogonal to the tangent
cone are equal or opposite. -/
theorem eq_or_eq_neg_of_tangentConeAt (hpF : p ∈ F)
    (hchart : IsSurfaceAt F p ∨ IsSurfaceWithEdgeAt F C p) (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
    (ha : ∀ w ∈ tangentConeAt ℝ F p, inner ℝ a w = 0)
    (hb : ∀ w ∈ tangentConeAt ℝ F p, inner ℝ b w = 0) : b = a ∨ b = -a :=
  normal_eq_or_eq_neg hpF hchart ha1 hb1
    (fun _ w hγ h0 hw => ha w (h0 ▸ posTangentConeAt_subset_tangentConeAt
      (mem_posTangentConeAt_of_hasDerivWithinAt hγ hw)))
    fun _ w hγ h0 hw => hb w (h0 ▸ posTangentConeAt_subset_tangentConeAt
      (mem_posTangentConeAt_of_hasDerivWithinAt hγ hw))

end Knot

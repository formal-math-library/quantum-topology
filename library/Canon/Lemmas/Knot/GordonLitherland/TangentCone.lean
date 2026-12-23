/-
The tangent cones of a smooth surface with edge in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertNormal
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Tangent cones of a surface with edge

In a chart that flattens a surface the tangent cone at a point is the plane of the vectors that
the derivative of the chart sends into `y₀ = 0`; at a point of the edge the cone of the positive
multiples is the half of that plane where also the second coordinate of the image is nonnegative.

## Main results

* `Knot.mem_tangentConeAt_iff_of_surfaceChart`: the cone at a point off the edge.
* `Knot.mem_posTangentConeAt_iff_of_edgeChart`: the positive cone at a point of the edge.
* `Knot.mem_tangentConeAt_iff_of_edgeChart`: the cone at a point near or on the edge, the whole
  plane.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter

namespace Knot

variable {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
  {F H : Set (EuclideanSpace ℝ (Fin 3))} {p w : EuclideanSpace ℝ (Fin 3)}

/-- If the chart carries `F` into a set on which the `k`-th coordinate is that of the image of
`p`, tangent vectors of `F` at `p` have images with `k`-th coordinate zero. -/
theorem fderiv_chart_apply_eq_zero_of_mem_tangentConeAt
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hp : p ∈ φ.source) {k : Fin 3} (hF : ∀ q ∈ φ.source ∩ F, φ q k = φ p k)
    (hw : w ∈ tangentConeAt ℝ F p) : fderiv ℝ φ p w k = 0 := by
  obtain ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  have hlim := ((differentiableAt_chart hφ hp).hasFDerivAt.hasFDerivWithinAt
    (s := F)).lim hd₀ hds hcd
  have hsrc : ∀ᶠ n in l, p + d n ∈ φ.source := by
    have : Tendsto (fun n => p + d n) l (𝓝 p) := by simpa using tendsto_const_nhds.add hd₀
    exact this.eventually (φ.open_source.mem_nhds hp)
  have h0 : Tendsto (fun n => (c n • (φ (p + d n) - φ p)) k) l (𝓝 (fderiv ℝ φ p w k)) :=
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hlim
  refine tendsto_nhds_unique h0 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hsrc, hds] with n hn hn'
  simp [hF _ ⟨hn, hn'⟩]

/-- If the chart carries `F` into a set on which the `k`-th coordinate is at least that of the
image of `p`, the vectors of the positive tangent cone have images with nonnegative `k`-th
coordinate. -/
theorem fderiv_chart_apply_nonneg_of_mem_posTangentConeAt
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hp : p ∈ φ.source) {k : Fin 3} (hF : ∀ q ∈ φ.source ∩ F, φ p k ≤ φ q k)
    (hw : w ∈ posTangentConeAt F p) : 0 ≤ fderiv ℝ φ p w k := by
  obtain ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  have hlim := ((differentiableAt_chart hφ hp).hasFDerivAt.hasFDerivWithinAt
    (s := F)).lim (c := fun n => (c n : ℝ)) hd₀ hds (by simpa [NNReal.smul_def] using hcd)
  have hsrc : ∀ᶠ n in l, p + d n ∈ φ.source := by
    have : Tendsto (fun n => p + d n) l (𝓝 p) := by simpa using tendsto_const_nhds.add hd₀
    exact this.eventually (φ.open_source.mem_nhds hp)
  have h0 : Tendsto (fun n => ((c n : ℝ) • (φ (p + d n) - φ p)) k) l
      (𝓝 (fderiv ℝ φ p w k)) :=
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hlim
  refine ge_of_tendsto h0 ?_
  filter_upwards [hsrc, hds] with n hn hn'
  simpa using mul_nonneg (c n).coe_nonneg (sub_nonneg.2 (hF _ ⟨hn, hn'⟩))

/-- If the chart carries `F` onto the part of `H` in its range and a short segment from the image
of `p` lies in `H`, the preimage of its direction is in the positive tangent cone of `F`. -/
theorem fderiv_chart_symm_mem_posTangentConeAt
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) (hp : p ∈ φ.source) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ p + s • v ∈ H) :
    fderiv ℝ φ.symm (φ p) v ∈ posTangentConeAt F p := by
  set δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => φ.symm (φ p + s • v) - p with hδ
  have hd : HasDerivAt (fun s : ℝ => φ.symm (φ p + s • v)) (fderiv ℝ φ.symm (φ p) v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => φ p + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ p)
    exact ((differentiableAt_chart_symm hφ (φ.map_source hp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) h1 (by simp))
  have hc0 : Tendsto (fun s : ℝ => φ.symm (φ p + s • v)) (𝓝[>] 0) (𝓝 p) := by
    have := hd.continuousAt.tendsto
    simp only [zero_smul, add_zero, φ.left_inv hp] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + δ s ∈ F := by
    have ht : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ p + s • v ∈ φ.target := by
      have : Tendsto (fun s : ℝ => φ p + s • v) (𝓝[>] 0) (𝓝 (φ p)) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds
      exact this.eventually (φ.open_target.mem_nhds (φ.map_source hp))
    filter_upwards [ht, hv] with s hs hs0
    obtain ⟨q, ⟨hq, hqF⟩, hqe⟩ : φ p + s • v ∈ φ '' (φ.source ∩ F) := by
      rw [hF]
      exact ⟨hs, hs0⟩
    simpa [hδ, ← hqe, φ.left_inv hq] using hqF
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun s => (s⁻¹).toNNReal) δ ?_ hmem ?_
  · simpa [hδ] using hc0.sub_const p
  · have hs := (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0))
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs0
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 (le_of_lt hs0))]
    simp [hδ, φ.left_inv hp]

/-- The tangent cone of a surface at a point off its edge. -/
theorem mem_tangentConeAt_iff_of_surfaceChart
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})
    (hp : p ∈ φ.source) (hpF : p ∈ F) :
    w ∈ tangentConeAt ℝ F p ↔ fderiv ℝ φ p w 0 = 0 := by
  have hflat : ∀ q ∈ φ.source ∩ F, φ q 0 = 0 := fun q hq =>
    (hF ▸ mem_image_of_mem φ hq : φ q ∈ φ.target ∩ _).2
  refine ⟨fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp fun q hq => ?_, fun h => ?_⟩
  · rw [hflat q hq, hflat p ⟨hp, hpF⟩]
  · have := tangentConeAt_mono_field (𝕜' := ℝ)
      (fderiv_chart_symm_mem_posTangentConeAt hφ hF hp (v := fderiv ℝ φ p w)
        (Eventually.of_forall fun s => by simp [hflat p ⟨hp, hpF⟩, h]))
    rwa [fderiv_chart_symm_comp hφ hp] at this

/-- The positive tangent cone of a surface at a point of its edge. -/
theorem mem_posTangentConeAt_iff_of_edgeChart
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    (hp : p ∈ φ.source) (hpF : p ∈ F) (hp1 : φ p 1 = 0) :
    w ∈ posTangentConeAt F p ↔ fderiv ℝ φ p w 0 = 0 ∧ 0 ≤ fderiv ℝ φ p w 1 := by
  have hflat : ∀ q ∈ φ.source ∩ F, φ q 0 = 0 ∧ 0 ≤ φ q 1 := fun q hq =>
    (hF ▸ mem_image_of_mem φ hq : φ q ∈ φ.target ∩ _).2
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp
      (fun q hq => by rw [(hflat q hq).1, (hflat p ⟨hp, hpF⟩).1]) (tangentConeAt_mono_field h)
  · exact fderiv_chart_apply_nonneg_of_mem_posTangentConeAt hφ hp
      (fun q hq => by rw [hp1]; exact (hflat q hq).2) h
  · have := fderiv_chart_symm_mem_posTangentConeAt hφ hF hp (v := fderiv ℝ φ p w)
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨by simp [(hflat p ⟨hp, hpF⟩).1, h.1],
          by simpa [hp1] using mul_nonneg (le_of_lt hs) h.2⟩)
    rwa [fderiv_chart_symm_comp hφ hp] at this

/-- The tangent cone of a surface at every point of the domain of an edge chart, the edge
included, is the whole plane. -/
theorem mem_tangentConeAt_iff_of_edgeChart
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    (hp : p ∈ φ.source) (hpF : p ∈ F) :
    w ∈ tangentConeAt ℝ F p ↔ fderiv ℝ φ p w 0 = 0 := by
  have hflat : ∀ q ∈ φ.source ∩ F, φ q 0 = 0 ∧ 0 ≤ φ q 1 := fun q hq =>
    (hF ▸ mem_image_of_mem φ hq : φ q ∈ φ.target ∩ _).2
  refine ⟨fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp fun q hq => ?_, fun h => ?_⟩
  · rw [(hflat q hq).1, (hflat p ⟨hp, hpF⟩).1]
  rcases eq_or_lt_of_le (hflat p ⟨hp, hpF⟩).2 with hp1 | hp1
  · rcases le_total 0 (fderiv ℝ φ p w 1) with h1 | h1
    · exact tangentConeAt_mono_field
        ((mem_posTangentConeAt_iff_of_edgeChart hφ hF hp hpF hp1.symm).2 ⟨h, h1⟩)
    · obtain ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt
        ((mem_posTangentConeAt_iff_of_edgeChart (w := -w) hφ hF hp hpF hp1.symm).2
          ⟨by simp [h], by simpa using h1⟩)
      refine mem_tangentConeAt_of_seq l (fun n => -(c n : ℝ)) d hd₀ hds ?_
      simpa [NNReal.smul_def] using hcd.neg
  · have hlim : Tendsto (fun s : ℝ => φ p 1 + s * fderiv ℝ φ p w 1) (𝓝[>] 0) (𝓝 (φ p 1)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    have := tangentConeAt_mono_field (𝕜' := ℝ)
      (fderiv_chart_symm_mem_posTangentConeAt hφ hF hp (v := fderiv ℝ φ p w) (by
        filter_upwards [hlim.eventually (lt_mem_nhds hp1)] with s hs
        exact ⟨by simp [(hflat p ⟨hp, hpF⟩).1, h], by simpa using hs.le⟩))
    rwa [fderiv_chart_symm_comp hφ hp] at this

end Knot

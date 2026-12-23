/-
Maps out of a 4-manifold that are smooth on the pieces of a closed cover.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Seam

/-!
# Smoothness read on a piece with smooth boundary

A local diffeomorphism within a region with smooth boundary is undone near a point by a smooth map
of the 4-manifold.  So a map out of the manifold is smooth at a point as soon as its composite with
such a local diffeomorphism is, if the piece covers a neighbourhood of the point.

## Main results

* `Kirby.exists_leftInverse_within`: the smooth map that undoes the local diffeomorphism.
* `Kirby.nhds_le_map_nhdsWithin`: an injective map of a compact set whose image is a neighbourhood
  of the image of a point is open there.
* `Kirby.contMDiffAt_of_piece`: the map is smooth.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Kirby

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- A local diffeomorphism within a region with smooth boundary is undone, near each point, by a
smooth map defined near the image of the point. -/
theorem exists_leftInverse_within {f : E → W} {s : Set E} {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {p v : E} (hv : fderiv ℝ ρ p v ≠ 0) (hs : ∀ᶠ y in 𝓝 p, y ∈ s ↔ 0 ≤ ρ y) (hps : p ∈ s)
    (hud : UniqueDiffWithinAt ℝ s p)
    (hf : ∀ᶠ y in 𝓝[s] p, IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s y) :
    ∃ r : W → E, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, E) ∞ r (f p) ∧ ∀ᶠ y in 𝓝[s] p, r (f y) = y := by
  obtain ⟨Γ, hpΓ, -, hΓ', hΓf⟩ := exists_chart_extension hρ hv hs hps hud
    ((eventually_nhdsWithin_iff.1 hf).mono fun y hy hys => (hy hys).1) (hf.self_of_nhdsWithin hps)
  set κ := extChartAt (𝓡∂ 4) (f p)
  refine ⟨Γ.symm ∘ κ, ?_, ?_⟩
  · have h1 : κ (f p) = Γ p := ((hΓf p hpΓ).2 hps).2.symm
    have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ Γ.symm (κ (f p)) := by
      rw [h1]
      exact (hΓ'.contDiffAt (Γ.open_target.mem_nhds (Γ.map_source hpΓ))).contMDiffAt
    exact h2.comp (f p) contMDiffAt_extChartAt
  · filter_upwards [nhdsWithin_le_nhds (Γ.open_source.mem_nhds hpΓ), self_mem_nhdsWithin]
      with y hy hys
    change Γ.symm (κ (f y)) = y
    rw [← ((hΓf y hy).2 hys).2, Γ.left_inv hy]

/-- An injective continuous map of a compact set is open at a point within the set if the image of
the set is a neighbourhood of the image of the point. -/
theorem nhds_le_map_nhdsWithin {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s) (hi : InjOn f s) {p : X}
    (hp : p ∈ s) (h : f '' s ∈ 𝓝 (f p)) : 𝓝 (f p) ≤ map f (𝓝[s] p) := by
  intro U hU
  obtain ⟨O, hO, hpO, hOU⟩ := mem_nhdsWithin.1 (mem_map.1 hU)
  have hC : IsClosed (f '' (s \ O)) := ((hs.diff hO).image_of_continuousOn
    (hf.mono sdiff_subset)).isClosed
  filter_upwards [h, hC.isOpen_compl.mem_nhds (show f p ∈ (f '' (s \ O))ᶜ by
    rintro ⟨y, ⟨hy, hyO⟩, e⟩
    exact hyO (hi hy hp e ▸ hpO))]
  rintro _ ⟨y, hy, rfl⟩ hy'
  exact hOU ⟨by_contra fun hyO => hy' ⟨y, ⟨hy, hyO⟩, rfl⟩, hy⟩

/-- **Smoothness read on a piece.**  Let `f` be a local diffeomorphism within a compact region `s`
with smooth boundary near `p`, injective on `s`, whose image is a neighbourhood of `f p`.  A map
`Ψ` of the manifold is smooth at `f p` if `Ψ ∘ f` is smooth at `p` within `s`. -/
theorem contMDiffAt_of_piece [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
    [TopologicalSpace W'] [ChartedSpace H' W'] {f : E → W} {s : Set E} (hsc : IsCompact s)
    (hfc : ContinuousOn f s) (hfi : InjOn f s) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {p v : E}
    (hv : fderiv ℝ ρ p v ≠ 0) (hs : ∀ᶠ y in 𝓝 p, y ∈ s ↔ 0 ≤ ρ y) (hps : p ∈ s)
    (hud : UniqueDiffWithinAt ℝ s p)
    (hf : ∀ᶠ y in 𝓝[s] p, IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s y) (hn : f '' s ∈ 𝓝 (f p))
    {Ψ : W → W'} (hΨ : ContMDiffWithinAt 𝓘(ℝ, E) I' ∞ (Ψ ∘ f) s p) :
    ContMDiffAt (𝓡∂ 4) I' ∞ Ψ (f p) := by
  obtain ⟨r, hr, hrf⟩ := exists_leftInverse_within hρ hv hs hps hud hf
  have hrp : r (f p) = p := hrf.self_of_nhdsWithin hps
  have hev : ∀ᶠ w in 𝓝 (f p), r w ∈ s ∧ f (r w) = w := by
    refine nhds_le_map_nhdsWithin hsc hfc hfi hps hn (mem_map.2 ?_)
    filter_upwards [hrf, self_mem_nhdsWithin] with y hy hys
    exact ⟨hy.symm ▸ hys, congrArg f hy⟩
  have h1 : ContMDiffWithinAt (𝓡∂ 4) I' ∞ ((Ψ ∘ f) ∘ r) (r ⁻¹' s) (f p) :=
    ContMDiffWithinAt.comp (t := s) (f p) (hrp.symm ▸ hΨ) hr.contMDiffWithinAt Subset.rfl
  refine (h1.contMDiffAt (hev.mono fun w hw => hw.1)).congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw using (congrArg Ψ hw.2).symm

end Kirby

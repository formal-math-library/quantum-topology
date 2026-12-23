import Canon.Lemmas.Skein.BandGerm

/-!
# Frame bands modulo a lattice

Let `π : ℝ³ → M` be a cover with fibres the cosets of a subgroup `Γ`
(`FurtherProofs.DInvariant.Skein.IsLatticeCover`) and `b` a family of germs of bands modulo `Γ` in
`ℝ³`. Along the core of each band the normal part `Skein.coreNormal b i τ` of the derivative of the
band across its core, and its quarter turn about the core, form a frame of the planes normal to the
core. The *frame band* `Skein.frameBand b w θ` is the straight band of half-width `w` along the same
cores whose cross-section at the parameter `τ` of the `i`-th core is the normal turned by the angle
`θ i τ`. -/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein

open _root_.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The fibres of a cover are discrete -/

section Discrete

variable [IsManifold I ∞ M]

/-- A smooth map from a finite-dimensional normed space into a manifold is injective near a point
where its differential is injective. -/
theorem exists_nhds_injOn_of_injective_mfderiv [FiniteDimensional ℝ V] {f : V → M}
    (hf : ContMDiff 𝓘(ℝ, V) I ∞ f) {x₀ : V}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, V) I f x₀)) : ∃ U ∈ 𝓝 x₀, InjOn f U := by
  set y : M := f x₀ with hy
  have hW : IsOpen (f ⁻¹' (extChartAt I y).source) :=
    isOpen_preimage_extChartAt_source hf.continuous y
  have hx₀ : x₀ ∈ f ⁻¹' (extChartAt I y).source := mem_extChartAt_source (I := I) y
  have hg : HasStrictFDerivAt (extChartAt I y ∘ f) (fderiv ℝ (extChartAt I y ∘ f) x₀) x₀ :=
    ((contDiffOn_extChartAt_comp hf y).contDiffAt (hW.mem_nhds hx₀)).hasStrictFDerivAt (by simp)
  have hD := (injective_mfderiv_iff_fderiv_extChartAt_comp hf y hx₀).1 hinj
  obtain ⟨U, hU, hUinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hg hD
  exact ⟨U, hU, fun a ha b hb hab => hUinj ha hb (by simp only [Function.comp_apply, hab])⟩

end Discrete

end FurtherProofs.DInvariant.Skein

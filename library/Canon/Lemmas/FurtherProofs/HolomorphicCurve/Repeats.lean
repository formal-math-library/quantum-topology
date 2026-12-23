/-
Repeated values of a holomorphic curve continue along a connected set.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Coincidence
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Repeated values of holomorphic curves

An immersed holomorphic curve takes over a part of a connected set the values that a second one
takes elsewhere.  As the second one is proper over the set, the coincidences continue along it: at
a limit point the second curve is a holomorphic reparametrisation of the first, which is an open
map.

## Main results

* `HolomorphicCurve.exists_repeat_of_isPreconnected`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HolomorphicCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A holomorphic curve is injective near a point where its derivative does not vanish. -/
theorem IsHolomorphicOn.exists_nhds_injOn {J : E → E →L[ℝ] E} {g : ℂ → E} {M : Set ℂ}
    (hg : IsHolomorphicOn J g M) (hM : IsOpen M) {z : ℂ} (hz : z ∈ M)
    (hJ : ∀ v, J (g z) (J (g z) v) = -v) (h : fderiv ℝ g z ≠ 0) : ∃ U ∈ 𝓝 z, InjOn g U := by
  refine ((hg.1.contDiffAt (hM.mem_nhds hz)).hasStrictFDerivAt (by simp)).exists_nhds_injOn
    ((injective_iff_map_eq_zero _).2 fun ζ h0 => by_contra fun hζ => h ?_)
  ext w
  have hw : w = (w / ζ).re • ζ + (w / ζ).im • (Complex.I * ζ) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ hζ]
  rw [hw, map_add, map_smul, map_smul, hg.fderiv_mul_I hz hJ, h0]
  simp

/-- Let `f` take on a part of the connected set `M` the values of the immersed curve `g`, at
other points.  Then it takes all of them, if it is proper over `M`. -/
theorem exists_repeat_of_isPreconnected [FiniteDimensional ℝ E] {J : E → E →L[ℝ] E}
    {X : Set E} (hX : IsOpen X) (hJ : ContDiffOn ℝ ∞ J X)
    (hJ2 : ∀ x ∈ X, ∀ v, J x (J x v) = -v) {f g : ℂ → E} {Ω M : Set ℂ} (hΩ : IsOpen Ω)
    (hM : IsOpen M) (hMc : IsPreconnected M) (hf : IsHolomorphicOn J f Ω)
    (hg : IsHolomorphicOn J g M) (hfX : MapsTo f Ω X) (himm : ∀ z ∈ M, fderiv ℝ g z ≠ 0)
    (hdiag : ∀ z ∈ M, f z ≠ g z ∨ ∀ᶠ y in 𝓝 z, f y = g y)
    (hprop : ∀ C ⊆ M, IsCompact C → ∃ C' ⊆ Ω, IsCompact C' ∧
      ∀ z ∈ C, ∀ z' ∈ Ω, f z' = g z → z' ∈ C')
    {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) (hOM : O ⊆ M)
    (hrep : ∀ z ∈ O, ∃ z' ∈ Ω, z' ≠ z ∧ f z' = g z) :
    ∀ z ∈ M, ∃ z' ∈ Ω, z' ≠ z ∧ f z' = g z := by
  set A : Set ℂ := {z | ∃ z' ∈ Ω, z' ≠ z ∧ f z' = g z}
  suffices M ⊆ interior A from fun z hz =>
    interior_subset (s := A) (this hz)
  refine hMc.subset_of_closure_inter_subset isOpen_interior
    (hne.mono fun z hz => ⟨hOM hz, interior_maximal hrep hO hz⟩) ?_
  rintro z₁ ⟨hcl, hz₁⟩
  by_contra hzA
  -- a sequence of repeated values with convergent partners
  obtain ⟨z, hzA', hz⟩ := mem_closure_iff_seq_limit.1 hcl
  choose z' hz'Ω hz' hfg using fun n => interior_subset (hzA' n)
  obtain ⟨C, hC, hCM, hCc⟩ := local_compact_nhds (hM.mem_nhds hz₁)
  obtain ⟨C', hC'Ω, hC'c, hC'⟩ := hprop C hCM hCc
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hC'c.tendsto_subseq' (x := z')
    ((hz.eventually_mem hC).mono fun n hn => hC' _ hn _ (hz'Ω n) (hfg n)).frequently
  have hzφ := hz.comp hφ.tendsto_atTop
  have hwΩ := hC'Ω hw
  have hfw : f w = g z₁ := tendsto_nhds_unique
    (((hf.1.continuousOn.continuousAt (hΩ.mem_nhds hwΩ)).tendsto.comp hlim).congr fun n => hfg _)
    ((hg.1.continuousOn.continuousAt (hM.mem_nhds hz₁)).tendsto.comp hzφ)
  have hgX : g z₁ ∈ X := hfw ▸ hfX hwΩ
  obtain ⟨U, hU, hinj⟩ := hg.exists_nhds_injOn hM hz₁ (hJ2 _ hgX) (himm z₁ hz₁)
  have hne₁ : ∀ n, z (φ n) ≠ z₁ := fun n h => hzA (h ▸ hzA' _)
  -- the value at `z₁` is not that of a point nearby
  have hvalue : ∀ᶠ n in atTop, g (z (φ n)) ≠ g z₁ := (hzφ.eventually_mem hU).mono fun n hn h =>
    hne₁ n (hinj hn (mem_of_mem_nhds hU) h)
  have hwz : w ≠ z₁ := by
    rintro rfl
    have hfgw := (hdiag w hz₁).resolve_left (not_not.2 hfw)
    obtain ⟨n, ⟨hn, hn'⟩, hn''⟩ := (((hlim.eventually hfgw).and (hlim.eventually_mem hU)).and
      (hzφ.eventually_mem hU)).exists
    exact hz' (φ n) (hinj hn' hn'' (hn.symm.trans (hfg _)))
  rcases eventually_ne_or_exists_factor hX hJ hJ2 hΩ hM hf hg hwΩ hz₁ hfw (hfX hwΩ)
    (himm z₁ hz₁) with ⟨N, hN, N', hN', h⟩ | ⟨ψ, hψ, hψw, h⟩
  · obtain ⟨n, ⟨hn, hn'⟩, hn''⟩ := (((hlim.eventually_mem hN).and (hzφ.eventually_mem hN')).and
      hvalue).exists
    exact hn'' ((hfg _).symm.trans ((congrArg f (h _ hn _ hn' (hfg _))).trans hfw))
  rcases hψ.eventually_constant_or_nhds_le_map_nhds with hc | hopen
  · obtain ⟨n, ⟨hn, hn'⟩, hn''⟩ := (((hlim.eventually h).and (hlim.eventually hc)).and
      hvalue).exists
    exact hn'' ((hfg _).symm.trans (hn.trans (congrArg g (hn'.trans hψw))))
  · refine hzA (mem_interior_iff_mem_nhds.2 ?_)
    rw [hψw] at hopen
    refine hopen (mem_map.2 ?_)
    have hne := (continuousAt_id.ne_iff_eventually_ne hψ.continuousAt).1 (hψw.symm ▸ hwz)
    filter_upwards [h, hΩ.mem_nhds hwΩ, hne] with y hy hyΩ hyne
    exact ⟨y, hyΩ, hyne, hy⟩

end HolomorphicCurve

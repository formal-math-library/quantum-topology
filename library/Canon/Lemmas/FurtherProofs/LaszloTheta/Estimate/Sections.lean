/-
Sections of flat unitary bundles with a pole at the marked point.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Basic
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Divisor
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Wedge

/-!
# Sections with a pole as meromorphic functions

The sections of a flat unitary bundle with a pole at the marked point are meromorphic functions on
the upper half-plane, on which every element of the surface group acts by a unitary matrix.

## Main results

* `LaszloTheta.exists_unitary`: the action of an element of the group on all sections.
* `LaszloTheta.inner_wedge_smul`: the exterior products of sections have invariant inner products.
* `LaszloTheta.meromorphicAt_of_mem`: the orders of a section.
-/

noncomputable section

open Set Filter Finsupp Function Matrix Module
open scoped InnerProductSpace Manifold MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops LowDimensionalTopology.TwistedHodge QuantumRep.SUn

namespace LaszloTheta

variable {g k M n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}

/-- An element of the group acts on all sections by the same unitary matrix. -/
theorem exists_unitary (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) (y : SurfaceGroupExtension g) :
    ∃ U ∈ unitaryGroup (Fin M) ℂ, ∀ n, ∀ f ∈ polarSections h R n, ∀ z : ℍ,
      f (h y • z : ℍ) = U *ᵥ f z := by
  let S : Subgroup (SurfaceGroupExtension g) :=
    { carrier := {y | ∃ U ∈ unitaryGroup (Fin M) ℂ, ∀ n, ∀ f ∈ polarSections h R n, ∀ z : ℍ,
        f (h y • z : ℍ) = U *ᵥ f z}
      one_mem' := ⟨1, one_mem _, fun n f _ z => by simp⟩
      mul_mem' := by
        rintro a b ⟨U, hU, hUf⟩ ⟨V, hV, hVf⟩
        exact ⟨U * V, mul_mem hU hV, fun n f hf z => by
          rw [map_mul, mul_smul, hUf n f hf, hVf n f hf, mulVec_mulVec]⟩
      inv_mem' := by
        rintro a ⟨U, hU, hUf⟩
        refine ⟨star U, Unitary.star_mem hU, fun n f hf z => ?_⟩
        have h1 := hUf n f hf (h a⁻¹ • z)
        rw [map_inv, smul_inv_smul] at h1
        rw [h1, mulVec_mulVec, mem_unitaryGroup_iff'.1 hU, one_mulVec, map_inv] }
  suffices S = ⊤ from (this ▸ Subgroup.mem_top y : y ∈ S)
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | x, rfl⟩
  · refine ⟨1, one_mem _, fun n f _ z => ?_⟩
    rw [show h (PresentedGroup.of none) = 1 from hc, one_smul, one_mulVec]
  · refine ⟨R x, hR x, fun n f hf z => ?_⟩
    by_cases hz : (z : ℂ) ∈ markedOrbit h
    · rw [hf.2.2.1 _ (Or.inr ((smul_mem_markedOrbit_iff h _ z).2 hz)), hf.2.2.1 _ (Or.inr hz),
        mulVec_zero]
    · exact hf.2.1 x z hz

/-- The inner products of the values of sections are invariant. -/
theorem star_dotProduct_smul (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) {n' : ℕ} {f f' : ℂ → Fin M → ℂ}
    (hf : f ∈ polarSections h R n) (hf' : f' ∈ polarSections h R n') (y : SurfaceGroupExtension g)
    (z : ℍ) : star (f (h y • z : ℍ)) ⬝ᵥ f' (h y • z : ℍ) = star (f z) ⬝ᵥ f' z := by
  obtain ⟨U, hU, hUf⟩ := exists_unitary hc hR y
  rw [hUf _ f hf, hUf _ f' hf', star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU, one_mulVec]

/-- The inner products of exterior products of sections are invariant. -/
theorem inner_wedge_smul (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) {u u' : Fin k → ℂ → Fin M → ℂ} {n' : ℕ}
    (hu : ∀ a, u a ∈ polarSections h R n) (hu' : ∀ a, u' a ∈ polarSections h R n')
    (y : SurfaceGroupExtension g) (z : ℍ) :
    ⟪wedge fun a => u a (h y • z : ℍ), wedge fun a => u' a (h y • z : ℍ)⟫_ℂ =
      ⟪wedge fun a => u a z, wedge fun a => u' a z⟫_ℂ := by
  simp only [inner_wedge, star_dotProduct_smul hc hR (hu _) (hu' _)]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}

/-- The points off the marked orbit form an open set. -/
theorem eventually_notMem_markedOrbit (hP : IsUniformisation h P) {z : ℍ}
    (hz : (z : ℂ) ∉ markedOrbit h) : {z : ℂ | 0 < z.im} \ markedOrbit h ∈ 𝓝 (z : ℂ) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
    (hP.mdifferentiableAt z).continuousAt.eventually_ne
      fun hm => hz ((hP.eq_iff_mem_markedOrbit z).1 hm)] with w hw hw'
  exact ⟨hw, fun hm => hw' ((hP.eq_iff_mem_markedOrbit ⟨w, hw⟩).2 hm)⟩

/-- Off the marked orbit a section is holomorphic. -/
theorem analyticAt_of_mem (hP : IsUniformisation h P) {f : ℂ → Fin M → ℂ}
    (hf : f ∈ polarSections h R n) {z : ℍ} (hz : (z : ℂ) ∉ markedOrbit h) : AnalyticAt ℂ f z :=
  analyticAt_pi_iff.2 fun i => (hf.1 i).analyticAt (eventually_notMem_markedOrbit hP hz)

/-- **A section is meromorphic**, with poles of order at most `n` on the marked orbit. -/
theorem meromorphicAt_of_mem (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    {f : ℂ → Fin M → ℂ} (hf : f ∈ polarSections h R n) (z : ℍ) : MeromorphicAt f z ∧
      ((-single (P Complex.I) (n : ℤ) (P z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  by_cases hz : (z : ℂ) ∈ markedOrbit h
  swap
  · have ha := analyticAt_of_mem hP hf hz
    rw [single_eq_of_ne fun hm => hz ((hP.eq_iff_mem_markedOrbit z).1 hm)]
    exact ⟨ha.meromorphicAt, by simpa using ha.meromorphicOrderAt_nonneg⟩
  rw [(hP.eq_iff_mem_markedOrbit z).2 hz, single_eq_same]
  obtain ⟨y, hy⟩ := hz
  obtain rfl : h y • UpperHalfPlane.I = z := UpperHalfPlane.ext hy
  obtain ⟨U, hU, hUf⟩ := exists_unitary hc hR y
  obtain ⟨b, hb, hfb⟩ := hf.2.2.2
  have h0 : Tendsto (fun w => w - Complex.I) (𝓝[≠] Complex.I) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right Complex.I).tendsto' _ _
      (sub_self _)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with w hw using sub_ne_zero.2 hw⟩
  have hb' : AnalyticAt ℂ (fun w => b (w - Complex.I)) Complex.I :=
    AnalyticAt.comp_of_eq hb (by fun_prop) (sub_self _)
  have h1 : ∀ᶠ w in 𝓝[≠] Complex.I, f w = (w - Complex.I) ^ (-n : ℤ) • b (w - Complex.I) := by
    filter_upwards [h0.eventually hfb, self_mem_nhdsWithin] with w hw hne
    rw [← hw, add_sub_cancel, smul_smul, ← zpow_natCast, ← zpow_add₀ (sub_ne_zero.2 hne),
      neg_add_cancel, zpow_zero, one_smul]
  have h2 : MeromorphicAt (fun w : ℂ => (w - Complex.I) ^ (-n : ℤ)) Complex.I := by fun_prop
  have hfI : MeromorphicAt f Complex.I :=
    (h2.fun_smul hb'.meromorphicAt).congr (h1.mono fun w hw => hw.symm)
  have hfn := (le_meromorphicOrderAt_iff hfI).2 ⟨_, hb', h1⟩
  set z := h y • UpperHalfPlane.I
  have hm : moebius (h y)⁻¹ z = Complex.I := by
    rw [moebius_coe, inv_smul_smul]
    rfl
  have ha : AnalyticAt ℂ (moebius (h y)⁻¹) z :=
    (differentiableOn_halfPlane_moebius (h y)⁻¹).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hd : deriv (moebius (h y)⁻¹) z ≠ 0 := by
    rw [(hasDerivAt_moebius (h y)⁻¹ z.im_pos).deriv]
    exact inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero (h y)⁻¹ z.im_pos))
  have h3 : MeromorphicAt (f ∘ moebius (h y)⁻¹) z :=
    (meromorphicAt_comp_iff_of_deriv_ne_zero ha hd).2 (hm.symm ▸ hfI)
  have h4 : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f ∘ moebius (h y)⁻¹) z := by
    rwa [meromorphicOrderAt_comp_of_deriv_ne_zero ha hd, hm]
  let L := (mulVecLin U).toContinuousLinearMap
  have h5 : f =ᶠ[𝓝[≠] (z : ℂ)] fun w => L ((f ∘ moebius (h y)⁻¹) w) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)]
      with w hw
    have h6 := hUf n f hf ((h y)⁻¹ • ⟨w, hw⟩)
    rwa [smul_inv_smul, ← moebius_coe] at h6
  exact ⟨(meromorphicAt_clm L h3).congr h5.symm,
    (le_meromorphicOrderAt_clm L h3 h4).trans (meromorphicOrderAt_congr h5).ge⟩

end LaszloTheta

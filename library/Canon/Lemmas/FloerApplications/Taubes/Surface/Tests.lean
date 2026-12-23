/-
Test functions on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.TestSpace
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates
import Canon.Lemmas.FloerApplications.Taubes.Surface.Leibniz

/-!
# Test functions on a punctured surface

Smooth functions that vanish near the punctures are the test functions of the operators of
Cauchy-Riemann type on a punctured surface.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {f : v.Domain → ℂ} {z : v.Domain}

/-- A function that is smooth off the punctures is differentiable there. -/
theorem mdifferentiableAt_of_contMDiffOn [T1Space v.Domain] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : v.Domain → W} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ f v.interior)
    (hz : z ∈ v.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) f z :=
  (hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)

/-- A function that is continuous off the punctures and bounded near them is bounded. -/
theorem exists_norm_le_of_punctures [CompactSpace v.Domain] [T1Space v.Domain] {W : Type*}
    [NormedAddCommGroup W] {F : v.Domain → W} (hF : ContinuousOn F v.interior)
    (h : ∀ p ∈ v.punctures, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖F z‖ ≤ C) : ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C := by
  have h1 (z : v.Domain) : ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ‖F w‖ ≤ C := by
    by_cases hz : z ∈ v.interior
    · exact ⟨‖F z‖ + 1, (hF.continuousAt (isOpen_punctured.mem_nhds hz)).norm.eventually_le_const
        (lt_add_one _)⟩
    · obtain ⟨C, hC⟩ := h z (not_not.1 hz)
      refine ⟨max C ‖F z‖, (eventually_nhdsWithin_iff.1 hC).mono fun w hw => ?_⟩
      by_cases hwz : w = z
      · exact hwz ▸ le_max_right _ _
      · exact (hw hwz).trans (le_max_left _ _)
  choose C hC using h1
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hC
  refine ⟨∑ z ∈ t, |C z|, fun w => ?_⟩
  obtain ⟨z, hz, hw⟩ := mem_iUnion₂.1 (ht.ge (mem_univ w))
  exact (hw.trans (le_abs_self _)).trans (Finset.single_le_sum (fun z _ => abs_nonneg (C z)) hz)

variable (v) in
/-- The smooth functions that vanish near the punctures. -/
def surfaceTests : Submodule ℝ (v.Domain → ℂ) where
  carrier := {f | ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ ∀ p ∈ v.punctures, f =ᶠ[𝓝 p] 0}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun p hp => by simpa using (hf.2 p hp).add (hg.2 p hp)⟩
  zero_mem' := ⟨contMDiffOn_const, fun _ _ => .rfl⟩
  smul_mem' c f hf := by
    have h : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : v.Domain => c) v.interior := contMDiffOn_const
    exact ⟨h.smul hf.1, fun p hp => by simpa using (hf.2 p hp).const_smul c⟩

/-- Test functions are continuous. -/
theorem continuous_of_mem_surfaceTests [T1Space v.Domain] (hf : f ∈ surfaceTests v) :
    Continuous f := continuous_iff_continuousAt.2 fun z => by
  by_cases hz : z ∈ v.punctures
  · exact (hf.2 z hz).continuousAt
  · exact (hf.1.contMDiffAt (isOpen_punctured.mem_nhds hz)).continuousAt

/-- The operator keeps the test functions. -/
theorem surfaceOperator_mem_surfaceTests [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) {T : v.Domain → ℂ →L[ℝ] ℂ}
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior) (hf : f ∈ surfaceTests v) :
    surfaceOperator v X T f ∈ surfaceTests v := by
  refine ⟨contMDiffOn_surfaceOperator (fun _ => exists_isCoordinate hX) hT hf.1, fun p hp => ?_⟩
  filter_upwards [(hf.2 p hp).eventuallyEq_nhds] with z hz
  by_cases hz' : z ∈ v.punctures
  · rw [surfaceOperator_of_mem_punctures hz', Pi.zero_apply]
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (0 : ℂ →L[ℝ] ℂ) :=
      (hasMFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq hz
    rw [surfaceOperator_eq hz' h1, hz.eq_of_nhds]
    simp

/-- The test functions on a punctured surface with the operator `f ↦ df(X) + i df(iX)`. -/
def testSpace [CompactSpace v.Domain] [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) : TestSpace v.Domain where
  tests := surfaceTests v
  dbar := surfaceOperator v X 0
  exists_bound hf := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_of_mem_surfaceTests hf).continuousOn
    exact ⟨C, fun x => hC x (mem_univ x)⟩
  isLinearMap := ⟨fun f g => surfaceOperator_add
      (fun _ => mdifferentiableAt_of_contMDiffOn f.2.1)
      fun _ => mdifferentiableAt_of_contMDiffOn g.2.1,
    fun c f => surfaceOperator_smul (fun _ => mdifferentiableAt_of_contMDiffOn f.2.1) c⟩
  dbar_mem := surfaceOperator_mem_surfaceTests hX contMDiffOn_const

end FarFloer.Taubes

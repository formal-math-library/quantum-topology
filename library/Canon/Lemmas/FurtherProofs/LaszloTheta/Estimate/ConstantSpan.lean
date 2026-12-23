/-
Frames of degree zero.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.ConstantLine
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Filtration

/-!
# Frames of degree zero span a constant subspace

If the exterior product of sections of a flat unitary bundle has as many zeros as poles, the values
of the sections span one subspace, which all multipliers preserve.

## Main results

* `LaszloTheta.frameSpan_eq_span`: the span of a frame at a point.
* `LaszloTheta.exists_constant_span`: the constant subspace.
-/

noncomputable section

open Set Filter Function Module
open Matrix (unitaryGroup)
open scoped Matrix MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

variable {g k m M n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ} {u : Fin k → ℂ → Fin M → ℂ}

/-- Where sections are independent, the span of their values is a span. -/
theorem frameSpan_eq_span {z : ℂ} (hu : LinearIndependent ℂ fun a => u a z) :
    frameSpan u z = Submodule.span ℂ (range fun a => u a z) :=
  Submodule.ext fun _ => wedgeMul_wedge_eq_zero_iff hu

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}
  {D : X →₀ ℤ}

/-- A frame is independent at the points off its divisor. -/
theorem linearIndependent_of_eq_zero (hP : IsUniformisation h P) (hu : IsSectionFrame h R m u)
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) = meromorphicOrderAt (fun w => wedge fun a => u a w) z)
    {z : ℍ} (hz : (z : ℂ) ∉ markedOrbit h) (hDz : D (P z) = 0) :
    LinearIndependent ℂ fun a => u a z := by
  have ha := hu.analyticAt hP hz
  refine wedge_ne_zero_iff.1 fun h0 => ?_
  have h1 := (tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt).1
    (h0 ▸ ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← hD, hDz] at h1
  exact lt_irrefl _ h1

variable [CompactSpace X] [ConnectedSpace X]

/-- **A frame of degree zero spans a constant subspace.** -/
theorem exists_constant_span (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hu : IsSectionFrame h R m u)
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) = meromorphicOrderAt (fun w => wedge fun a => u a w) z)
    (hdeg : D.degree = 0) :
    ∃ W : Submodule ℂ (Fin M → ℂ), finrank ℂ W = k ∧ (∀ x, ∀ v ∈ W, R x *ᵥ v ∈ W) ∧
      ∀ n, ∀ f ∈ polarSections h R n ⊓ Submodule.pi univ (frameSpan u), ∀ z, f z ∈ W := by
  obtain ⟨x, hx, hxD⟩ := exists_inDifferentOrbits_notMem hP D.support.finite_toSet 1
  have hx₀ := hx.1 0
  have hDx₀ : D (P (x 0)) = 0 := by simpa using hxD 0
  set x₀ := x 0
  have hu₀ := linearIndependent_of_eq_zero hP hu hD hx₀ hDx₀
  obtain ⟨j, hj⟩ : ∃ j, (wedge fun a => u a x₀) j ≠ 0 := by
    by_contra! hall
    exact wedge_ne_zero_iff.2 hu₀ (PiLp.ext hall)
  have hspan : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → LinearIndependent ℂ (fun a => u a z) →
      frameSpan u z = frameSpan u x₀ := fun z hz huz => by
    have h1 : wedge (fun a => u a z) =
        ((wedge fun a => u a z) j / (wedge fun a => u a x₀) j) • wedge fun a => u a x₀ := by
      ext i
      rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
      exact mul_eq_mul_of_degree_eq_zero hP
        (fun z hz => (hu.meromorphicAt hP hc hR ⟨z, hz⟩).1) (hu.norm_wedge_smul hc hR)
        (hu.order_ne_top hP hc hR) (fun z => (hD z).le) hdeg (hu.analyticAt hP hz)
        (hu.analyticAt hP hx₀) hDx₀ i j
    have h2 : (wedge fun a => u a z) j / (wedge fun a => u a x₀) j ≠ 0 := fun h0 =>
      wedge_ne_zero_iff.2 huz (h1.trans (by rw [h0, zero_smul]))
    ext v
    rw [mem_frameSpan, mem_frameSpan, h1, map_smul, smul_eq_zero_iff_right h2]
  refine ⟨frameSpan u x₀, ?_, fun y v hv => ?_, fun n f hf z => ?_⟩
  · rw [frameSpan_eq_span hu₀, finrank_span_eq_card hu₀, Fintype.card_fin]
  · have hγ : ((markedGenerator h y • x₀ : ℍ) : ℂ) ∉ markedOrbit h := fun hm =>
      hx₀ ((smul_mem_markedOrbit_iff h _ x₀).1 hm)
    have huγ : LinearIndependent ℂ fun a => u a (markedGenerator h y • x₀ : ℍ) := by
      rw [← wedge_ne_zero_iff, ← norm_ne_zero_iff] at hu₀ ⊢
      exact (hu.norm_wedge_smul hc hR (PresentedGroup.of (some y)) x₀).trans_ne hu₀
    have h1 : (frameSpan u x₀).map (R y).mulVecLin ≤ frameSpan u x₀ := by
      conv_lhs => rw [frameSpan_eq_span hu₀]
      rw [Submodule.map_span_le]
      rintro _ ⟨a, rfl⟩
      rw [← hspan _ hγ huγ, frameSpan_eq_span huγ, Matrix.mulVecLin_apply,
        ← (hu.mem a).2.1 y x₀ hx₀]
      exact Submodule.subset_span ⟨a, rfl⟩
    exact h1 ⟨v, hv, rfl⟩
  · by_cases hz : z.im ≤ 0 ∨ z ∈ markedOrbit h
    · rw [hf.1.2.2.1 z hz]
      exact zero_mem _
    rw [not_or, not_le] at hz
    have h1 := analyticAt_bilinear wedgeMul.toContinuousBilinearMap
      (analyticAt_of_mem hP hf.1 (z := ⟨z, hz.1⟩) hz.2)
      (analyticAt_const (v := wedge fun a => u a x₀))
    refine mem_frameSpan.2 (tendsto_nhds_unique (l := 𝓝[≠] z)
      (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_notMem_markedOrbit hP
      (z := ⟨z, hz.1⟩) hz.2), (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hu.meromorphicAt hP hc hR ⟨z, hz.1⟩).1).1 (hu.order_ne_top hP hc hR ⟨z, hz.1⟩)] with w hw hw'
    have h2 := hf.2 w (mem_univ w)
    exact (mem_frameSpan.1 (hspan ⟨w, hw.1⟩ hw.2 (wedge_ne_zero_iff.1 hw') ▸ h2)).symm

end LaszloTheta

/-
Meromorphic automorphic functions as averages of test functions with poles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Duality
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.PoleFunction

/-!
# Meromorphic automorphic functions from test functions with poles

If the average of the derivative `∂̄` of a test function with poles is zero, then its own average is
holomorphic off the orbits of the poles and has the residues of the test function.

## Main results

* `FurtherTheory.Faithful.IsMeromorphicData`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {A σ : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [Fintype σ] {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {V : ℂ → A} {p : σ → ℂ} {a : σ → A} {y z : ℂ}

/-- A factor of automorphy as a constant family. -/
theorem IsFactor.isFactorFamily (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι) :
    IsFactorFamily (univ : Set ℝ) 0 (fun _ => ι) (fun γ _ => moebius (ι γ)) fun γ _ => j γ where
  mem := mem_univ _
  isProperCocompact := h
  continuousWithinAt _ _ _ := continuousWithinAt_const
  contDiffAt_moebius γ z hz := ((contDiffOn_moebius (ι γ)).contDiffAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).comp ((0 : ℝ), z) contDiffAt_snd
  contDiffAt_factor γ z hz := ((contDiffOn_barFactor (ι := ι) (hjh γ)).1.contDiffAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).comp ((0 : ℝ), z) contDiffAt_snd
  eq_moebius _ _ _ _ _ := rfl
  isFactor _ _ := hj
  differentiableOn _ _ := hjh

omit [CompleteSpace A] [Fintype σ] in
/-- A test function with poles as a constant family. -/
theorem IsTestFunction.isPoleFamily (hV : IsTestFunction V) (hp : ∀ i, p i ∈ upperHalfPlaneSet) :
    IsPoleFamily (0 : ℝ) (fun _ => V) (fun i _ => p i) fun i _ => a i where
  contDiffAt y := hV.contDiff.contDiffAt.comp ((0 : ℝ), y) contDiffAt_snd
  exists_isCompact := ⟨tsupport V, hV.hasCompactSupport, hV.tsupport_subset, fun _ _ hy =>
    image_eq_zero_of_notMem_tsupport hy⟩
  contDiffAt_point _ := contDiffAt_const
  mem := hp
  contDiffAt_coeff _ := contDiffAt_const

/-- A test function with poles such that the average of its derivative `∂̄` off the poles is
zero. -/
structure IsMeromorphicData (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (V : ℂ → A) (p : σ → ℂ)
    (a : σ → A) : Prop where
  isTestFunction : IsTestFunction V
  mem : ∀ i, p i ∈ upperHalfPlaneSet
  average_eq_zero : ∀ z ∈ upperHalfPlaneSet,
    average ι (barFactor ι j) (poleFunctionBar V p a) z = 0

namespace IsMeromorphicData

omit [CompleteSpace A] in
/-- The test function has compact support. -/
theorem exists_tsupport (hV : IsMeromorphicData ι j V p a) :
    ∃ L, IsCompact L ∧ L ⊆ upperHalfPlaneSet ∧ tsupport (poleFunction V p a) ⊆ L := by
  obtain ⟨L, hL, hLU, hs⟩ := IsFactorFamily.exists_support_poleFunction (R := univ)
    (hV.isTestFunction.isPoleFamily (a := a) hV.mem)
  exact ⟨L, hL, hLU, closure_minimal (hs.self_of_nhdsWithin (mem_univ _)) hL.isClosed⟩

omit [CompleteSpace A] in
/-- The average is automorphic. -/
theorem isAutomorphic (hV : IsMeromorphicData ι j V p a) (hj : IsFactor ι j)
    (h : IsProperCocompact ι) : IsAutomorphic ι j (average ι j (poleFunction V p a)) := by
  obtain ⟨L, hL, hLU, hs⟩ := hV.exists_tsupport
  exact hj.isAutomorphic_average h hL hLU ((subset_tsupport _).trans hs)

omit [CompleteSpace A] in
/-- The derivative `∂̄` of the test function off the poles. -/
theorem dzbar_poleFunction (hV : IsMeromorphicData ι j V p a) (hy : ∀ i, y ≠ p i) :
    DifferentiableAt ℝ (poleFunction V p a) y ∧
      dzbar (poleFunction V p a) y = poleFunctionBar V p a y := by
  have h1 : ∀ i, DifferentiableAt ℝ (fun y => cutPole y (p i)) y := fun i =>
    ((contDiffAt_cutPole (hV.mem i) (hy i)).differentiableAt (by simp)).comp y
      (f := fun y => (y, p i)) (by fun_prop)
  have h2 : DifferentiableAt ℝ (fun y => ∑ i, cutPole y (p i) • a i) y :=
    DifferentiableAt.fun_sum fun i _ => (h1 i).smul_const (a i)
  have h3 := hV.isTestFunction.contDiff.differentiable (by simp) y
  refine ⟨h3.add h2, (dz_add h3 h2).2.trans (congrArg (dzbar V y + ·) ?_)⟩
  have h4 : ∀ i, dzbar (fun y => cutPole y (p i) • a i) y = cutPoleBar y (p i) • a i := fun i => by
    rw [(dz_smul_vec (a i) (h1 i)).2, ← dzbar_eq_wirtingerBar, dzbar_cutPole (hV.mem i) (hy i)]
  rw [dzbar, fderiv_fun_sum fun i _ => (h1 i).smul_const (a i)]
  simp only [← h4, dzbar, FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]

/-- **The average is holomorphic off the orbits of the poles.** -/
theorem differentiableAt (hV : IsMeromorphicData ι j V p a) (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hz : z ∈ upperHalfPlaneSet) (hne : ∀ i γ, moebius (ι γ) z ≠ p i) :
    DifferentiableAt ℂ (average ι j (poleFunction V p a)) z := by
  obtain ⟨L, hL, hLU, hs⟩ := hV.exists_tsupport
  have h1 := ((hj.isFactorFamily hjh h).isSmoothWithin_average_poleFunction
    (hV.isTestFunction.isPoleFamily (a := a) hV.mem) hz hne).contDiffAt (by simp)
  have h2 : ContDiffAt ℝ ∞ (average ι j (poleFunction V p a)) z :=
    ContDiffAt.comp z (f := fun z => ((0 : ℝ), z)) h1 (by fun_prop)
  refine differentiableAt_of_dzbar_eq_zero (h2.differentiableAt (by simp)) ?_
  rw [dzbar_average h hL hLU hs hjh hz fun γ => (hV.dzbar_poleFunction fun i => hne i γ).1,
    ← hV.average_eq_zero z hz]
  exact finsum_congr fun γ => by rw [(hV.dzbar_poleFunction fun i => hne i γ).2]

/-- **The residues of the average** are those of the test function. -/
theorem hasResidue [DecidableEq σ] (hV : IsMeromorphicData ι j V p a) (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι) {i : σ}
    (hne : ∀ k γ, moebius (ι γ) (p i) = p k → γ = 1 ∧ k = i) :
    HasResidue (average ι j (poleFunction V p a)) (p i) ((π : ℂ)⁻¹ • a i) := by
  have h1 := ((hj.isFactorFamily hjh h).isSmoothWithin_average_poleFunction_sub
    (hV.isTestFunction.isPoleFamily (a := a) hV.mem) hne).contDiffAt (by simp)
  have h2 : ContinuousAt (fun z => average ι j (poleFunction V p a) z -
      (π * (z - p i) : ℂ)⁻¹ • a i) (p i) :=
    ContinuousAt.comp (x := p i) (f := fun z => ((0 : ℝ), z)) h1.continuousAt (by fun_prop)
  refine hasResidue_of_continuousAt (by simpa only [smul_smul, mul_inv, mul_comm] using h2) ?_
  have h3 : ∀ k, ∀ᶠ z in 𝓝[≠] p i, z ∈ upperHalfPlaneSet ∧ ∀ γ, moebius (ι γ) z ≠ p k := fun k =>
    eventually_moebius_ne h (hV.mem k) (hV.mem i)
  filter_upwards [h3 i, eventually_all.2 h3] with z hz hz'
  exact hV.differentiableAt hj hjh h hz.1 fun k => (hz' k).2

end IsMeromorphicData

end FurtherTheory.Faithful

end

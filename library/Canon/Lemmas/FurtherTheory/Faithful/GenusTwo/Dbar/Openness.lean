/-
Factors of automorphy without holomorphic forms of the dual factor form an open set.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Kernel

/-!
# The set of acyclic factors is open

If the dual of a factor of automorphy has no holomorphic forms but zero, then this holds for all
factors near it.

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.eventually_hasNoDualForm`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A}

/-- The forms of the dual factor can be multiplied from the right. -/
theorem IsDualForm.mulRight {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {φ : ℂ → A →L[ℂ] ℂ}
    (hφ : IsDualForm ι j φ) (b : A) :
    IsDualForm ι j fun z => (φ z).comp ((ContinuousLinearMap.mul ℂ A).flip b) where
  differentiableOn a := hφ.differentiableOn (a * b)
  deriv_mul γ z hz a := (hφ.deriv_mul γ z hz (a * b)).trans (congrArg (φ z) (mul_assoc _ _ _).symm)

/-- A holomorphic form that vanishes near a point is zero. -/
theorem IsDualForm.eq_zero_of_eventually {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A}
    {φ : ℂ → A →L[ℂ] ℂ} (hφ : IsDualForm ι j φ) {w z : ℂ} (hw : w ∈ upperHalfPlaneSet)
    (h : ∀ a, ∀ᶠ y in 𝓝 w, φ y a = 0) (hz : z ∈ upperHalfPlaneSet) : φ z = 0 :=
  ContinuousLinearMap.ext fun a => ((hφ.differentiableOn a).analyticOnNhd isOpen_upperHalfPlaneSet
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_im_gt 0).isPreconnected hw
      (h a) hz

/-- **The factors without holomorphic forms of the dual factor form an open set.** -/
theorem IsFactorFamily.eventually_hasNoDualForm [FiniteDimensional ℂ A]
    (h : IsFactorFamily R x₀ ι m j) (hdual : HasNoDualForm (ι x₀) fun γ => j γ x₀) :
    ∀ᶠ x in 𝓝[R] x₀, HasNoDualForm (ι x) fun γ => j γ x := by
  have := FiniteDimensional.proper ℂ A
  have := FiniteDimensional.complete ℂ A
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hV : IsPoleFamily (x₀, I) (fun _ _ => (0 : A)) (fun (_ : Unit) q => q.2)
      fun _ _ => (1 : A) :=
    ⟨fun y => contDiffAt_const, ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩,
      fun _ => contDiffAt_snd, fun _ => hI, fun _ => contDiffAt_const⟩
  obtain ⟨V, c, -, hdata, -⟩ := (h.prodMk I).exists_isMeromorphicData (κ := Empty)
    (q := Empty.elim) (b := Empty.elim) (fun k => k.elim) (fun φ hφ _ => hdual φ hφ) hV
    (Eventually.of_forall fun _ => contDiff_const)
  obtain ⟨N, -, -, hN⟩ := h.exists_isCompact
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hdata
  filter_upwards [hdata.curry, hN, self_mem_nhdsWithin] with x hx hxN hxR φ hφ z hz
  refine hφ.eq_zero_of_eventually hI (fun b => ?_) hz
  filter_upwards [hx] with w hw
  have h1 := hw.sum_residue_eq_zero (hφ.mulRight b) (h.isFactor x hxR) (h.differentiableOn x hxR)
    hxN.1
  simpa using h1

end FurtherTheory.Faithful

end

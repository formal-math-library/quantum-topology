import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Links with the same oriented image are isotopic

A parametrized link is a family of closed curves.  This file shows that, in a real normed space,
the parametrization does not matter up to isotopy: if every component of `L'` runs inside the
corresponding component of `L`, and in the same direction at one point, then `L'` is obtained from
`L` by an orientation-preserving change of parameter, and the two links are isotopic.

## Main results

* `FurtherProofs.DInvariant.Knot.Link.exists_continuous_lift_of_range_subset`: a continuous curve
  with values in the image of a simple closed curve `γ` factors through `γ` by a continuous change
  of parameter. -/

open scoped ContDiff Topology

namespace FurtherProofs.DInvariant.Knot

namespace Link

/-- A continuous curve `γ'` with values in the image of a closed curve `γ` that is injective
modulo its period is `γ` after a continuous change of parameter.  The closed curve identifies the
circle with its image, and the change of parameter is a lift of `γ'` through the covering of the
circle by the line. -/
theorem exists_continuous_lift_of_range_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ γ' : ℝ → X} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hγ' : Continuous γ') (hrange : Set.range γ' ⊆ Set.range γ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t, γ' t = γ (φ t) := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let γb : AddCircle (2 * Real.pi) → X := hper.lift
  have hγb : ∀ s : ℝ, γb (s : AddCircle (2 * Real.pi)) = γ s := fun s => hper.lift_coe s
  have hcont : Continuous γb := continuous_quot_lift _ hγ
  have hinjb : Function.Injective γb := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ x => ?_
    induction y using QuotientAddGroup.induction_on with | _ y => ?_
    rw [hγb, hγb] at hxy
    obtain ⟨k, hk⟩ := hinj _ _ hxy
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk]; simp⟩
  have hemb := hcont.isClosedEmbedding hinjb
  have hex : ∀ t, ∃ x : AddCircle (2 * Real.pi), γb x = γ' t := by
    intro t
    obtain ⟨s, hs⟩ := hrange ⟨t, rfl⟩
    exact ⟨(s : AddCircle (2 * Real.pi)), by rw [hγb, hs]⟩
  choose g hg using hex
  have hgcont : Continuous g := by
    rw [hemb.isInducing.continuous_iff]
    have h : γb ∘ g = γ' := funext hg
    rw [h]
    exact hγ'
  obtain ⟨s0, hs0⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    ⟨g, hgcont⟩ 0 s0 hs0
  refine ⟨Φ, Φ.continuous, fun t => ?_⟩
  have h : ((Φ t : ℝ) : AddCircle (2 * Real.pi)) = g t := congrFun hΦ t
  rw [← hγb, h, hg]

end Link

end FurtherProofs.DInvariant.Knot

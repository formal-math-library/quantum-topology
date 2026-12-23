/-
The brackets of a classical theory.
-/
import Canon.Lemmas.FurtherNotions.ClassicalObservables.InteractionField

/-!
# The brackets of a classical theory

The differential of a classical theory and the Hamiltonian field of its interaction are the
brackets of a local L∞ algebra.  The differential of the classical observables is the coderivation
of these brackets.

## Main definitions

* `FurtherNotions.ClassicalObservables.bracket`: the brackets.

## Main statements

* `FurtherNotions.ClassicalObservables.isInsertion_bracket`: they are insertions of degree one.
* `FurtherNotions.ClassicalObservables.observableDifferential_eq_coderivation`: the differential of
  the observables.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] (T : ClassicalTheory n M)
  {k : ℕ}

/-- The brackets of a classical theory: its differential, and the Hamiltonian field of its
interaction. -/
def bracket (k : ℕ) : MultiOp T.bundle k :=
  T.linearBracket k + interactionField T k

/-- With fewer than two arguments only the differential is left. -/
theorem bracket_of_lt (hk : k < 2) : bracket T k = T.linearBracket k := by
  rw [bracket, interactionField_of_lt T hk, add_zero]

/-- With two arguments or more only the interaction is left. -/
theorem bracket_of_le (hk : 2 ≤ k) : bracket T k = interactionField T k := by
  rw [bracket, T.linearBracket_of_ne (by omega), zero_add]

/-- **The brackets are insertions of degree one.** -/
theorem isInsertion_bracket (k : ℕ) : IsInsertion 1 (bracket T k) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [bracket_of_lt T hk]
    exact T.linearTheory.isInsertion_bracket k
  · rw [bracket_of_le T hk]
    exact isInsertion_interactionField T k

/-- **The brackets are polydifferential.** -/
theorem isPolyDifferentialOperator_bracket [SigmaCompactSpace M] (k : ℕ) :
    IsPolyDifferentialOperator (bracket T k) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [bracket_of_lt T hk]
    exact T.isPolyDifferentialOperator_linearBracket k
  · rw [bracket_of_le T hk]
    exact isPolyDifferentialOperator_interactionField T ⟨0, by omega⟩

variable {T} {U : Set M} {p : ℤ} {O : Jet T.bundle}

/-- **The differential of the classical observables is the coderivation of the brackets.** -/
theorem observableDifferential_eq_coderivation (hO : IsClassicalObservable U p O) :
    T.observableDifferential O = coderivation 1 (bracket T) O := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · exact (onSmooth_of_not _ hw).trans (onSmooth_of_not _ hw).symm
  choose D _ hD hOD using hO.hasCompactSupportIn
  obtain ⟨ψ, hψ, hψc, h1⟩ := exists_cutoff (n := n)
    ((Finset.range (m + 2)).isCompact_biUnion fun j _ => hD j)
  have hC : ∀ j ≤ m + 1, distSupport (O j) ⊆
      univ.pi fun _ => ⋃ j ∈ Finset.range (m + 2), D j := fun j hj => (hOD j).trans
    (pi_mono fun _ _ => subset_biUnion_of_mem (u := D) (Finset.mem_coe.2
      (Finset.mem_range.2 (by omega))))
  have hJ := ClassicalTheory.isClassicalObservable_cutInteraction (T := T) hψ hψc
    (subset_univ (tsupport ψ))
  have hJ2 := ClassicalTheory.hasSmoothFirstDerivative_cutInteraction (T := T) hψ hψc
  rw [ClassicalTheory.observableDifferential_eq hψ hψc hO h1 hC,
    LInfinityTheory.ceDifferential_eq_coderivation,
    LInfinityTheory.poissonBracket_eq_coderivation (T := T.linearTheory) hJ hJ2 hO, zero_add,
    Pi.add_apply, coderivation_apply _ _ hw, coderivation_apply _ _ hw, coderivation_apply _ _ hw,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hr := Finset.mem_antidiagonal.mp r.2
  set v := reindex π (castKernel hr.symm (degreeTwist 1 w))
  have hv : IsSmoothKernel v := ((hw.degreeTwist 1).castKernel _).reindex π
  have hd := hO.isDistribution (1 + r.1.2)
  have hc := (hO.hasCompactSupportIn (1 + r.1.2)).isCompact_distSupport
  have h2 := (isInsertion_interactionField T r.1.1).isSmoothKernel_applyFirst hv
  have h3 := (T.linearTheory.isInsertion_bracket r.1.1).isSmoothKernel_applyFirst hv
  have h4 := (LInfinityTheory.isInsertion_hamiltonianField (T := T.linearTheory) hJ hJ2
    r.1.1).isSmoothKernel_applyFirst hv
  show O _ (applyFirst (T.linearBracket r.1.1) v) + O _ (applyFirst
    (T.linearTheory.hamiltonianField 0 (cutJet ψ T.interaction) r.1.1) v) =
      O _ (applyFirst (T.linearBracket r.1.1) v + applyFirst (interactionField T r.1.1) v)
  rw [hd.map_add _ _ ((isAdmissible_iff hc).2 h3) ((isAdmissible_iff hc).2 h2)]
  refine congrArg (_ + ·) (hd.apply_congr hc h4 h2 fun y hy => ?_)
  have hy0 : ∀ᶠ z in 𝓝 y, ψ =ᶠ[𝓝 (z (Fin.castAdd r.1.2 0))] 1 :=
    ((continuous_apply (Fin.castAdd r.1.2 (0 : Fin 1))).tendsto y).eventually
      (h1 _ (hC _ (by omega) hy _ trivial)).eventually_nhds
  filter_upwards [hy0] with z hz
  funext γ
  exact congrFun (interactionField_apply hψ hψc hz _).symm _

end FurtherNotions.ClassicalObservables

/-
The Chern–Weil form of a connection as a form on the base.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.ChernWeilForm
import Canon.Lemmas.Gauge.ChernWeilClosed

/-!
# The Chern–Weil form on the base

Freed's Proposition A.5 speaks of a closed form on the base of a principal bundle.  The Chern–Weil
form of a connection on the total space is the pullback of exactly one form on the base, which is
smooth and closed.

## Main results

* `LieGroup.exists_baseForm_iff`: the form on the base exists, is closed, and is unique.

## See more

* Freed, *Remarks on Chern–Simons theory*, Proposition A.5
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {hP : P.IsSmooth IM I IP} {Θ : ∀ q : P.E, TangentSpace IP q →L[ℝ] GroupLieAlgebra I G}

/-- **The Chern–Weil form of a connection is a closed form on the base** (Proposition A.5): for an
invariant form of any degree there is one and only one form on the base whose pullback to the total
space is the Chern–Weil form of the connection, and it is smooth and closed. -/
theorem exists_baseForm_iff {p : ℕ} (hΘ : P.IsConnection I IP hP Θ) (pol : invariantForms I G p) :
    ∃ Ω : (b : M) → TangentSpace IM b [⋀^Fin (2 * p)]→L[ℝ] ℝ,
      IsSmoothForm IM Ω ∧ extDeriv IM Ω = 0 ∧
        ∀ Ω' : (b : M) → TangentSpace IM b [⋀^Fin (2 * p)]→L[ℝ] ℝ,
          pullback IP IM P.proj Ω' = invariantForms.chernWeilForm I IP pol Θ ↔ Ω' = Ω := by
  obtain ⟨Ω, hΩ, h⟩ := FurtherTheory.ChernWeil.exists_baseForm hΘ pol
  refine ⟨Ω, hΩ, ?_, fun Ω' => ⟨fun h' => ?_, fun h' => h' ▸ h⟩⟩
  · refine eq_zero_of_pullback_eq_zero (I := IP) P.surjective_proj hP.surjective_mfderiv_proj ?_
    rw [← extDeriv_pullback hΩ hP.contMDiff_proj, h]
    exact extDeriv_chernWeilForm pol (isSmoothForm_oneForm hΘ.contMDiff)
  · exact ChernSimons.Universal.eq_of_pullback_proj_eq hP (h'.trans h.symm)

end LieGroup

end

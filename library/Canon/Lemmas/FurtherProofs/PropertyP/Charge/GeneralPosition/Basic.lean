/-
Definitions and first lemmas: twisted functions in general position.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Twisted functions in general position: definitions and first lemmas

## Main definitions

* `FurtherProofs.PropertyP.IsRegularAt I v x`: the point is no degenerate zero of the function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The point `x` is not a degenerate zero of the function `v`. -/
def IsRegularAt (v : M → ℍ[ℝ]) (x : M) : Prop :=
  v x = 0 → Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v x)

theorem IsRegularAt.congr {v w : M → ℍ[ℝ]} {x : M} (h : IsRegularAt I v x) (hw : w =ᶠ[𝓝 x] v) :
    IsRegularAt I w x := fun h0 => by
  rw [hw.mfderiv_eq]
  exact h (hw.eq_of_nhds ▸ h0)

/-- **Non-degenerate zeros are isolated**, so there are finitely many in a compact set. -/
theorem finite_setOf_eq_zero [FiniteDimensional ℝ E] {v : M → ℍ[ℝ]}
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hr : ∀ x, IsRegularAt I v x) {K : Set M} (hK : IsCompact K)
    (hvK : ∀ x ∉ K, v x ≠ 0) : {x | v x = 0}.Finite := by
  refine (hK.of_isClosed_subset (isClosed_singleton.preimage hv.continuous)
    fun x hx => not_not.1 fun h => hvK x h hx).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  let L : E →L[ℝ] ℍ[ℝ] := mfderiv I 𝓘(ℝ, ℍ[ℝ]) v x
  have h1 : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, ℍ[ℝ]) x v) L (range I)
    (extChartAt I x x) := ((hv x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have h2 := h1.eventually_ne (c := (0 : ℍ[ℝ])) ((L.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hr x hx))).imp fun C hC => hC.2)
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
    (((continuousAt_extChartAt (I := I) x).eventually h2).and
      ((isOpen_extChartAt_source (I := I) x).eventually_mem (mem_extChartAt_source x)))
  refine ⟨N, hNo, eq_singleton_iff_unique_mem.2 ⟨⟨hxN, hx⟩, fun z hz => ?_⟩⟩
  by_contra hzx
  obtain ⟨h3, h4⟩ := hN z hz.1
  refine h3 ⟨⟨_, rfl⟩, fun h5 => hzx ((extChartAt I x).injOn h4 (mem_extChartAt_source x) h5)⟩ ?_
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq, (extChartAt I x).left_inv h4]
  exact hz.2

end FurtherProofs.PropertyP

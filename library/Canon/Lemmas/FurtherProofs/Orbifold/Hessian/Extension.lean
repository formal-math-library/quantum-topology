/-
The perturbed Hessian on square integrable sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Kernels
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.OrderZero

/-!
# The perturbed Hessian as an operator of Dirac type

Over a closed three-dimensional orbifold the perturbed Hessian at a connection is an operator of
Dirac type.  Its part of order zero is bounded on the square integrable sections, and need not be
local.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.hessian_eq_operator`: the reference connection.
* `FurtherProofs.Orbifold.SliceTerm.exists_isExtension_hessian`: the perturbed Hessian.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (hessianMap hessianSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The extended Hessian at the reference connection** in terms of its symbol. -/
theorem QuaternionBundle.hessian_eq_operator (h0 : F.forms.IsSmooth 0) :
    F.hessian h0 = F.isParallelSymbol_imaginaryPairs.operator :=
  LinearMap.ext fun u => DFunLike.ext _ _ fun x => Subtype.ext <| by
    rw [coe_hessian, IsParallelSymbol.operator_apply, AddSubmonoidClass.coe_finsetSum,
      Pi.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
    exact Finset.sum_congr rfl fun i _ => congrArg (hessianMap i)
      (MetricBundle.coe_deriv_restrict _ i u x).symm

variable [MeasurableSpace N] [BorelSpace N]

/-- The part of order zero of the perturbed Hessian is bounded. -/
private theorem exists_norm_hessian_sub_operator_le (S : SliceTerm F) (hA : F.IsConnection A) :
    ∃ C : ℝ, ∀ u, ‖S.hessian hA u - F.isParallelSymbol_imaginaryPairs.operator u‖ ≤ C * ‖u‖ := by
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun x i => rfl⟩
  obtain ⟨C, -, hC⟩ := S.exists_norm_hessian_sub_le
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hA.1.continuous_norm.continuousOn
  refine ⟨C * K + S.majorant.bound, fun u => ?_⟩
  have h1 : S.hessian hA u - F.isParallelSymbol_imaginaryPairs.operator u =
      (S.hessian hA u - S.hessian h0 u) + S.hessianTerm h0 u := by
    rw [← QuaternionBundle.hessian_eq_operator h0.1]
    show _ = _ - (F.hessian h0.1 u + S.hessianTerm h0 u) + _
    abel
  rw [h1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hC A 0 hA h0 K (fun x => ?_) u)
    (S.norm_hessianTerm_le h0 u))
  simpa using hK x (mem_univ x)

/-- **The perturbed Hessian is an operator of Dirac type.** -/
theorem SliceTerm.exists_isExtension_hessian [T2Space N] (S : SliceTerm F)
    (hA : F.IsConnection A) : ∃ K, IsExtension
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) K (S.hessian hA) :=
  F.isParallelSymbol_imaginaryPairs.exists_isExtension
    (exists_norm_hessian_sub_operator_le S hA).choose_spec

end FurtherProofs.Orbifold

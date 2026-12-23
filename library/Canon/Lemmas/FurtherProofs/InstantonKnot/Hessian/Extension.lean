/-
The perturbed Hessian on square integrable sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Kernels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OrderZero

/-!
# The perturbed Hessian as an operator of Dirac type

Over a closed three-manifold the perturbed Hessian at a connection is an operator of Dirac type.
Its part of order zero is bounded on the square integrable sections, and need not be local.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.exists_isExtension_hessian`: the perturbed Hessian.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [MeasurableSpace N] [BorelSpace N] in
/-- The extended Hessian at the reference connection. -/
private theorem hessian_zero (h0 : F.forms.IsSmooth 0) (u : SmoothSection F.imaginaryPairs) :
    F.hessian h0 u = F.isParallelSymbol_imaginaryPairs.operator u := by
  refine DFunLike.ext _ _ fun x => Subtype.ext ((QuaternionBundle.coe_hessian h0 u x).trans ?_)
  rw [Pi.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
  refine Eq.trans ?_ (congrArg Subtype.val
    (F.isParallelSymbol_imaginaryPairs.operator_apply u x)).symm
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ => congrArg (hessianMap i)
    (MetricBundle.coe_deriv_restrict _ i u x).symm

/-- The part of order zero of the perturbed Hessian is bounded. -/
private theorem exists_norm_hessian_sub_operator_le (S : SliceTerm F) (hA : F.IsConnection A) :
    ∃ C : ℝ, ∀ u, ‖S.hessian hA u - F.isParallelSymbol_imaginaryPairs.operator u‖ ≤ C * ‖u‖ := by
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun x i => rfl⟩
  obtain ⟨C, -, hC⟩ := S.exists_norm_hessian_sub_le
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hA.1.continuous_norm.continuousOn
  refine ⟨C * K + S.majorant.bound, fun u => ?_⟩
  have h1 : S.hessian hA u - F.isParallelSymbol_imaginaryPairs.operator u =
      (S.hessian hA u - S.hessian h0 u) + S.hessianTerm h0 u := by
    rw [← hessian_zero h0.1]
    show _ = _ - (F.hessian h0.1 u + S.hessianTerm h0 u) + _
    abel
  rw [h1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hC A 0 hA h0 K (fun x => ?_) u)
    (S.norm_hessianTerm_le h0 u))
  simpa using hK x (mem_univ x)

/-- **The perturbed Hessian is an operator of Dirac type.** -/
theorem SliceTerm.exists_isExtension_hessian (S : SliceTerm F) (hA : F.IsConnection A) :
    ∃ K, IsExtension (fun i => (hessianSymbol ℍ[ℝ] i).restrict
      (QuaternionBundle.hessianSymbol_mem i)) K (S.hessian hA) :=
  F.isParallelSymbol_imaginaryPairs.exists_isExtension
    (exists_norm_hessian_sub_operator_le S hA).choose_spec

end FurtherProofs.InstantonKnot

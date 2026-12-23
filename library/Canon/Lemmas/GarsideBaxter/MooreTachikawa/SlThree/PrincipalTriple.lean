/-
The principal triple of `𝔰𝔩₃` and its Kostant slice for the Killing form.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearConnected
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CapMoment

/-!
# The principal triple of `𝔰𝔩₃`

The functions on `SL₃` form a domain, so the group is connected.  The Killing form of `𝔰𝔩₃` is six
times the trace form, so the Lie algebra is semisimple.  The shift matrix is regular, and the slice
of its triple contains six times the trace form of `!![0, 1, 0; 0, 0, 1; c, 0, 0]`.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.connectedSpace_primeSpectrum`: `SL₃` is connected.
* `GarsideBaxter.MooreTachikawa.SlThree.isSemisimple_lie`: its Lie algebra is semisimple.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_principalTriple_slice`: the triple and the slice.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup Matrix
open SlThree (Lie mat mat_injective mat_lie)

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The functions on `SL₃` form a domain. -/
theorem isDomain_functions : IsDomain (specialLinear 3).functions :=
  isDomain_functions_specialLinear 2

/-- The group `SL₃` is connected. -/
theorem connectedSpace_primeSpectrum :
    ConnectedSpace (PrimeSpectrum (specialLinear 3).functions) := by
  have := isDomain_functions
  infer_instance

/-- The Killing form of `𝔰𝔩₃` is six times the trace form. -/
theorem killingForm_apply (ξ η : Lie) :
    killingForm ℂ Lie ξ η = 6 * (mat ξ * mat η).trace :=
  (SpecialLinearLie.killingForm_apply ξ η).trans (congrArg (· * _) (by norm_num))

/-- The Lie algebra of `SL₃` is semisimple. -/
theorem isSemisimple_lie :
    LieAlgebra.IsSemisimple ℂ (HopfAlgebra.PointDerivation ℂ (specialLinear 3).functions) :=
  SpecialLinearLie.isSemisimple 3

/-- The shift matrix is in a principal triple, and its slice holds the forms of its companions. -/
theorem exists_principalTriple_slice [LieAlgebra.IsSemisimple ℂ Lie] :
    ∃ (e h f : Lie) (hehf : IsPrincipalSl2Triple e h f),
      ∀ c : ℂ, traceDual ((6 : ℂ) • !![0, 1, 0; 0, 0, 1; c, 0, 0]) ∈ kostantSlice hehf := by
  obtain ⟨e, h, f, he, -, hf, ht, hreg, -⟩ :=
    SpecialLinearLie.exists_jordanTriple (m := 2) two_pos
  refine ⟨e, h, f, ⟨ht, hreg⟩, fun c ↦ ?_⟩
  have he' : mat e = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
    refine (show mat e = SpecialLinearLie.jordan 3 from he).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearLie.jordan]
  have hf' : mat f = !![0, 0, 0; 2, 0, 0; 0, 2, 0] := by
    refine (show mat f = SpecialLinearLie.lower 3 from hf).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearLie.lower] <;> norm_num
  obtain ⟨v, hv⟩ : ∃ ξ : Lie, mat ξ = !![0, 0, 0; 0, 0, 0; c, 0, 0] :=
    SpecialLinearFunctions.exists_tangent (by simp [trace_fin_three])
  refine (mem_kostantSlice_iff _).2 ⟨v, mat_injective ?_, LinearMap.ext fun ξ ↦ ?_⟩
  · rw [mat_lie, hf', hv, map_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [killingForm_apply, map_add, he', hv]
    show (((6 : ℂ) • !![0, 1, 0; 0, 0, 1; c, 0, 0]) * mat ξ).trace = _
    simp [trace_fin_three, vecMul, dotProduct, Fin.sum_univ_three]
    ring

end GarsideBaxter.MooreTachikawa.SlThree

end

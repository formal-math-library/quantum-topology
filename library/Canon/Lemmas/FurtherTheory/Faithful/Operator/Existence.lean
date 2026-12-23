import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Invariance
import Canon.Lemmas.FurtherTheory.Faithful.Operator.InvariantDensity
import Canon.Lemmas.FurtherTheory.Faithful.Operator.InvariantPotential
import Canon.Lemmas.FurtherTheory.Faithful.Operator.LevelFormula
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Potential
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Solves
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumDensity
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.HitchinTensor

/-!
# Hitchin's operators over a closed moduli space

On a closed moduli space Hitchin's operators exist at every level, over holomorphic tensors,
densities and functions as in `Operator/Data.lean`.

## Main results

* `FurtherTheory.Faithful.exists_moduliOperator`,
  `FurtherTheory.Faithful.hasLevelFormula_of_eq_univ`: they exist, with one formula for all
  levels.
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

variable (C) (hirr : irreducibleModuli g n d = Set.univ) (hr : moduliDim g n = 2 * r)

include hirr hr

/-- **Hitchin's operators exist** over a closed moduli space. -/
theorem exists_moduliOperator :
    letI := Q.charted
    letI := Q.isManifold
    ∃ (q : ℕ) (H : Fin q → irreducibleModuli g n d → ℝ)
      (X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
      (W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
      (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ),
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W ∧ IsDensityFamily Q C r φ ∧
        IsPotentialFamily Q C r φ ψ ∧
          ∀ k : ℕ+, IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨q, H, hH, h0, hσ⟩ := exists_functions_twistModuli Q
  obtain ⟨X, Y, W, hF⟩ := exists_isHamiltonianFrame Q hH h0
  obtain ⟨φ, hφ⟩ := exists_isDensityFamily (Q := Q) hirr C hr
  obtain ⟨φ, hφ, hφχ⟩ := hφ.exists_invariant
  obtain ⟨ψ, hψ⟩ := exists_isPotentialFamily hirr hr hφ
  obtain ⟨ψ, hψ, hψχ⟩ := hψ.exists_invariant (fun m v => (contDiff_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) C.isTeichmullerPoint_lift C.contDiff_lift
    m v).differentiable (by simp)) hφχ
  exact ⟨q, H, X, Y, W, φ, ψ, hF, hφ, hψ, fun k =>
    isCoordinateFamily_of_invariant hF hφ hψ hσ hφχ hψχ hirr hr k⟩

include C in
/-- Over a closed moduli space there are Hitchin's operators with one formula for all levels. -/
theorem hasLevelFormula_of_eq_univ : HasLevelFormula Q := by
  obtain ⟨q, H, X, Y, W, φ, ψ, hF, hφ, hψ, hU⟩ := exists_moduliOperator C hirr hr
  exact hasLevelFormula hF (contMDiff_complexStructure_dual hF) hφ.contMDiff hψ.contMDiff hU

end FurtherTheory.Faithful

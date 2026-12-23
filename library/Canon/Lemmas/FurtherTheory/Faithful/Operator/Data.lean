import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global
import Canon.Lemmas.FurtherTheory.Faithful.Operator.HitchinChart

/-!
# The data of Hitchin's operators over the moduli space

Over the coordinate space of Teichmüller space Hitchin's operators are made of holomorphic tensors,
of densities with a multiple of the Kähler form as Levi form and of functions that solve an equation
given by these two.

## Main definitions

* `FurtherTheory.Faithful.HasVariationTensors`: the tensors.
* `FurtherTheory.Faithful.IsDensityFamily`: the densities.
* `FurtherTheory.Faithful.IsPotentialFamily`: the functions.
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N) (r : ℕ)

/-- The variations of the complex structures in the directions of the coordinates are given, in
every holomorphic chart, by symmetric holomorphic tensors. -/
def HasVariationTensors : Prop :=
  letI := Q.charted
  ∀ y a (c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)),
    IsHolomorphicChart (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) c →
        ∃ G, IsVariationTensor (curvatureMap Q) c G (coordVariation Q C y a)

/-- The functions `φ y` are densities on the moduli space whose Levi forms, for the complex
structures of the points `y`, are the multiple of the Kähler form that Hitchin's connection needs,
and they depend smoothly on `y`. -/
structure IsDensityFamily (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ) : Prop where
  contMDiff : letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2
  levi_logDensity : letI := Q.charted
    ∀ y (τ : (Fin r → ℂ) → irreducibleModuli g n d) (z : Fin r → ℂ),
      IsHolomorphicParam (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) τ z →
          levi (logDensity (𝓡 (moduliDim g n)) Q.form (φ y) τ) z =
            (-2 * Nat.gcd n d.val : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ z

/-- The functions `ψ y a` solve the equation for the function of order zero of Hitchin's operators
for the variation of the complex structure of `y` in the direction `a`, and they depend smoothly
on `y`. -/
structure IsPotentialFamily (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ) : Prop where
  contMDiff : letI := Q.charted
    ∀ a, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => ψ q.1 a q.2
  solves : letI := Q.charted
    ∀ y a (c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ))
      (G : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ)), IsHolomorphicChart (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) c →
          IsVariationTensor (curvatureMap Q) c G (coordVariation Q C y a) →
            SolvesPotentialEquation (curvatureMap Q) c G (φ y) (ψ y a)

end FurtherTheory.Faithful

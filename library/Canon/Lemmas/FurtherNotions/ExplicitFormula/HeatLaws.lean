/-
The laws of the operators in the heat equation of Hitchin's connection.
-/
import Canon.QuantumRep.SUn.Representation

/-!
# The heat equation of Hitchin's operators

The covariantly constant sections of Hitchin's connection solve a heat equation, whose operators are
known up to scalars from their properties: they solve Hitchin's equation at the local holomorphic
sections, have a given second order part and are invariant under the torsion points of the Jacobian.

## Main definitions

* `FurtherNotions.ExplicitFormula.HasHeatLaws`: these properties.
-/

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.ExplicitFormula

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The operators `u` of a connection in the Verlinde bundle of level `k` have the laws of the heat
equation: they solve Hitchin's equation at the local holomorphic sections over the irreducible
locus, their second order part is `-Δ_G / 4(k + λ)` for Hitchin's tensor `G` and `λ = gcd(n, d)`,
and they commute with the translations by the torsion points of the Jacobian. -/
structure HasHeatLaws (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) : Prop
    extends Q.IsConnectionForm k u where
  solves_locally : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
    HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt (c t) (hc.1 t) k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p)
        (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
        (Q.complexStructureVariation c hc t (Q.projIrr p))
        (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p)
  symbol : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
    HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
      (fun p X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
        (Q.complexStructureVariation c hc t (Q.projIrr p)) k (Nat.gcd n d.val) X)
      fun s => u (c t) (markingVelocity c t) s
  commutesWithTwists : Q.CommutesWithTwists k u

end FurtherNotions.ExplicitFormula

end

/-
How slowly the largest values of flat sections with two weights move.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameConnection
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Kink
import Canon.Lemmas.QuantumRep.HitchinOperator

/-!
# The largest values of flat sections with two weights

On the moduli space of genus two weigh the squares of the norms of sections with exponentials of
small multiples of the kink and of a Lipschitz continuous function that is smooth at the irreducible
classes and vanishes near the reducible ones.

## Main definition

* `FurtherTheory.Faithful.HasSlowMaxima`: the quotient of the largest values of a flat section with
  and without the smooth function changes along paths at most to second order in the multiples.
-/

open FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn Filter Set Topology
open scoped Manifold ContDiff MatrixGroups

namespace FurtherTheory.Faithful

/-- Along straight paths in coordinates of Teichmüller space the quotient of the largest values of a
flat section of level `k` with two weights changes at most by a bounded factor and by a `k`-th power
that is of second order in the weights.  Here one weight is a small multiple of the kink, and the
other one has besides a small multiple of a Lipschitz continuous function that is smooth at the
irreducible classes and vanishes near the reducible ones. -/
def HasSlowMaxima (Q : QuantumModuli 2 2 0) {N : ℕ} (C : TeichmullerCoordinates 2 N) : Prop :=
  ∀ (y v : EuclideanSpace ℝ (Fin N)) (f : SpecialUnitaryModuli 2 2 0 → ℝ) (L : ℝ),
    (∀ ρ ρ' : Tip.Rep, |f (Quotient.mk'' ρ) - f (Quotient.mk'' ρ')| ≤
      L * ‖Tip.quad ρ - Tip.quad ρ'‖) →
    Q.IsSmoothFunction (fun m : irreducibleModuli 2 2 0 => f m) →
    (∀ m ∉ irreducibleModuli 2 2 0, ∀ᶠ m' in 𝓝 m, f m' = 0) →
    ∃ c, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ Ioo (0 : ℝ) 1, ∃ A : ℝ,
      ∀ (k : ℕ+) (u : _), HasHeatLaws Q k u → ∀ T, Q.IsFlatSection k u T →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim 2 2 + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × IrrTotal Q => T (C.lift (y + q.1 • v)) q.2) →
        ∀ n₀ n₁ : SpecialUnitaryModuli 2 2 0 → ℝ, Continuous n₀ → Continuous n₁ →
          (∀ p : IrrTotal Q, n₀ (Q.proj p.1) = ‖T (C.lift y) p‖ ^ 2) →
          (∀ p : IrrTotal Q, n₁ (Q.proj p.1) = ‖T (C.lift (y + v)) p‖ ^ 2) →
          ∀ M₀ M₀' M₁ M₁',
            IsGreatest (range fun x => n₀ x * Real.exp (k * (ε * f x + ζ * Tip.kink x))) M₀ →
            IsGreatest (range fun x => n₀ x * Real.exp (k * (ζ * Tip.kink x))) M₀' →
            IsGreatest (range fun x => n₁ x * Real.exp (k * (ε * f x + ζ * Tip.kink x))) M₁ →
            IsGreatest (range fun x => n₁ x * Real.exp (k * (ζ * Tip.kink x))) M₁' →
            |(Real.log M₁ - Real.log M₁') - (Real.log M₀ - Real.log M₀')| ≤
              k * (c * (ε ^ 2 + ζ ^ 2)) + A

end FurtherTheory.Faithful

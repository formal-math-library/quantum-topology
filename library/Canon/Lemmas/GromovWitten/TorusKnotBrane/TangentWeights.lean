/-
The circle of a torus-knot brane acts on the resolved conifold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.Lemmas.GromovWitten.ToricSpace.Action

/-!
# The circle action of a torus-knot brane

The circle of the `(P, Q)` brane is a subgroup of the torus that acts on the resolved conifold and
preserves its volume form.  It has two fixed points, the origins of the toric charts.

## Main results

* `GromovWitten.TorusKnotBrane.exists_smul_chartMap_eq`: the circle acts on the toric charts with
  the weights `tangentWeights`.
-/

open Function

namespace GromovWitten.TorusKnotBrane

open ToricTriangulation

/-- **The action of the circle.**  A homomorphism from the circle to the torus that preserves the
volume form of the resolved conifold acts on the toric charts at `p₀` and `p₁` with the weights
`tangentWeights`.  The first coordinate of a chart runs along the base line; the other two are those
of the line bundles, in the chart at `p₁` in the opposite order. -/
theorem exists_smul_chartMap_eq (P Q : ℕ) :
    ∃ (c : Circle →* resolvedConifold.volumeTorus) (m : Fin 2 → Fin 3 → ℤ),
      (∀ α i, (m α i : ℚ) = tangentWeights P Q α i) ∧ ∀ (t : Circle) (x y z : ℂ),
        (c t).1 • resolvedConifold.chartMap ⟨0, Nat.two_pos⟩ ![x, y, z] =
          resolvedConifold.chartMap ⟨0, Nat.two_pos⟩
            ![t ^ m 0 0 * x, t ^ m 0 1 * y, t ^ m 0 2 * z] ∧
        (c t).1 • resolvedConifold.chartMap ⟨1, Nat.one_lt_two⟩ ![x, z, y] =
          resolvedConifold.chartMap ⟨1, Nat.one_lt_two⟩
            ![t ^ m 1 0 * x, t ^ m 1 2 * z, t ^ m 1 1 * y] := by
  let w : ℤ × ℤ → ℤ := extend (resolvedConifold.vertex ⟨0, Nat.two_pos⟩) ![-(P + Q), P, Q] 0
  have hw (t : Circle) (f : ℤ × ℤ → ℤ) : ∏ p : resolvedConifold.Vertex, (t ^ w p.1) ^ f p.1 =
      t ^ (-(P + Q) * f (0, 0) + P * f (1, 0) + Q * f (0, 1)) := by
    rw [prod_triangle (X := resolvedConifold) ⟨0, Nat.two_pos⟩ (fun p => (t ^ w p) ^ f p)
      fun p hp => by simp only [w, extend_apply' _ _ _ hp, Pi.zero_apply, zpow_zero, one_zpow]]
    simp only [w, (resolvedConifold.vertex_injective _).extend_apply, ← zpow_mul,
      Fin.prod_univ_three, ← zpow_add]
    rfl
  refine ⟨.mk' (fun t => ⟨fun p => t ^ w p.1, ?_⟩) fun s t => Subtype.ext (funext fun p =>
    mul_zpow s t _), ![![-(P + Q), P, Q], ![P + Q, -Q, -P]], fun α i => ?_, fun t x y z => ?_⟩
  · have h := hw t 1
    simp only [Pi.one_apply, zpow_one] at h
    rw [mem_volumeTorus, h]
    simp
  · fin_cases α <;> fin_cases i <;> simp [tangentWeights]
  · have h (σ i) (u : ℂ) : (chartCharacter σ i fun p : resolvedConifold.Vertex => t ^ w p.1) * u =
        t ^ (-(P + Q) * resolvedConifold.bary σ i (0, 0) + P * resolvedConifold.bary σ i (1, 0) +
          Q * resolvedConifold.bary σ i (0, 1)) * u := by
      rw [← Circle.coe_zpow, ← hw]
      rfl
    constructor <;>
      refine (smul_chartMap _ _ _).trans (congrArg _ (funext fun i => (h _ i _).trans ?_)) <;>
      fin_cases i <;> simp [bary, planeDet, resolvedConifold, conifoldVertex]

end GromovWitten.TorusKnotBrane

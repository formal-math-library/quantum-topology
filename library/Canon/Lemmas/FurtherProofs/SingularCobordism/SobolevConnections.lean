/-
Instantons of class `L²_k` over a cobordism of links.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.SobolevSections.SobolevConnections

/-!
# Instantons of class `L²_k` over a cobordism of links

The moduli spaces of instantons over a cobordism of links, from a critical connection `β₁` of the
incoming end to a critical connection `β₀` of the outgoing end, are formed in the space of
connections `A₀ + L²_k`, where the smooth connection `A₀` is equal to `β₁` and `β₀` on the ends.

## Main definitions

* `SingularInstanton.CobordismData.smoothForms`: the smooth 1-forms with compact support.
* `SingularInstanton.CobordismData.sobolevSolutions`: **the solutions in `A₀ + L²_k`.**
-/

open scoped Quaternion
open Metric (sphere)

noncomputable section

namespace SingularInstanton.CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])}

/-- The smooth 1-forms of the orbifold, with values in the adjoint bundle, that have compact
support. -/
def smoothForms (c : CobordismData S a₁ a₀) : Set PairPath :=
  {u | IsOrbifoldForm S c.complement c.metric c.model u ∧ IsSmoothSection c.complement u ∧
    ∃ T, ∀ t, T < |t| → u t = 0}

/-- The solutions `A` of the perturbed anti-self-duality equations over the cobordism for which
`A - A₀` is of class `L²_k`, where the smooth connection `A₀` is equal to `β₁` on the incoming end
and to `β₀` on the outgoing end. For tame perturbations, between critical connections and for
`k ≥ 3`, their gauge classes are those of the smooth solutions:
`SingularInstanton.CobordismData.image_sobolevSolutions`.

See more: kronheimer-mrowka-unknot-detector p.37
See more: kronheimer-mrowka-unknot-detector p.38
Convention: the connections and not their gauge classes, which are `sobolevGaugeOrbit`; the left side `F_A⁺ + V(A)` is extended by continuity from the smooth connections. -/
def sobolevSolutions (c : CobordismData S a₁ a₀) (β₁ β₀ : Form) (k : ℕ) : Set PairPath :=
  SingularInstanton.sobolevSolutions c.smoothForms c.complement c.metric c.perturbation
    (reference c.model M₁ M₀ β₁ β₀) k

end SingularInstanton.CobordismData

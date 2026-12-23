/-
The pairing of parabolic cocycles of a surface with punctures.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.WordPairing

/-!
# The pairing of parabolic cocycles

For handles `aᵢ`, `bᵢ` and punctures `cⱼ` with `∏ ⁅aᵢ, bᵢ⁆ · ∏ cⱼ = 1`, a cocycle `U` is parabolic
when `U cⱼ = ξⱼ - cⱼ ξⱼ` for some `ξⱼ`.  The pairing of two parabolic cocycles is their cup product
on the relative fundamental chain with the boundary terms `B (ξⱼ, W cⱼ)`.

## Main definitions

* `QuasiHamiltonian.parabolicPairing`: the pairing.
-/

open scoped commutatorElement

namespace QuasiHamiltonian

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {Γ : Type*} [Group Γ]
  {ρ : Representation k Γ V} {B : LinearMap.BilinForm k V} {U W : Γ → V} {g r : ℕ}
  {a b : Fin g → Γ} {c : Fin r → Γ}

variable (ρ B a b c) in
/-- The cup product on the relative fundamental chain with the boundary terms. -/
def parabolicPairing (U W : Γ → V) (ξ : Fin r → V) : k :=
  Goldman.handleSum a b (fun x y => B (U x) (ρ x (W y))) +
    wordCup ρ B id U W (Goldman.commutatorPrefix a b g :: List.ofFn c) +
    ∑ j, B (ξ j) (W (c j))

end QuasiHamiltonian

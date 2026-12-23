/-
Loops near a subset of a space in the fundamental group of its complement.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Connected.PathConnected

/-!
# Loops near a subset

For a subset `K` of a space, the loops of the complement that run near `K` give subgroups of its
fundamental group, up to conjugation.  An isomorphism between the groups of the complements of two
subsets *matches loops nearby* when it carries the powers of loops near the one into conjugates of
the subgroups that contain the loops near the other one.

## Main definitions

* `FundamentalGroup.loopsIn V c`
* `FundamentalGroup.MatchesLoopsNear θ`
-/

open Set Topology

noncomputable section

namespace FundamentalGroup

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- The classes of the loops in a subset, joined to the base point by a path. -/
def loopsIn (V : Set X) {x m : X} (c : Path x m) : Set (FundamentalGroup X m) :=
  {g | ∃ γ : Path x x, (∀ t, γ t ∈ V) ∧
    g = fundamentalGroupMulEquivOfPath c (fromPath (Path.Homotopic.Quotient.mk γ))}

/-- Let `P` be a subgroup that contains the loops in a connected punctured neighbourhood of `K`.
Then the loops close to `K'` have a common power in a conjugate of `P`. -/
def MatchesLoopsNear {K K' : Set M} {m : ↥Kᶜ} {m' : ↥K'ᶜ}
    (θ : FundamentalGroup ↥Kᶜ m ≃* FundamentalGroup ↥K'ᶜ m') : Prop :=
  ∀ (P : Subgroup (FundamentalGroup ↥Kᶜ m)) (T : Set M) (x : ↥Kᶜ) (c : Path x m), IsOpen T →
    K ⊆ T → IsPathConnected (T \ K) → x.1 ∈ T → loopsIn (Subtype.val ⁻¹' T) c ⊆ P →
    ∃ V : Set M, IsOpen V ∧ K' ⊆ V ∧ ∀ (y : ↥K'ᶜ) (c' : Path y m'), y.1 ∈ V →
      ∃ (h : FundamentalGroup ↥Kᶜ m) (n : ℕ), n ≠ 0 ∧
        ∀ g ∈ loopsIn (Subtype.val ⁻¹' V) c', h * θ.symm g ^ n * h⁻¹ ∈ P

end FundamentalGroup

end

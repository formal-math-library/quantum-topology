import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Garside
import Canon.Other.Proofs.Lemmas.Braid.Garside.Classical

/-!
# The half twist of the positive braid monoid and the Garside element

`Canon.PositiveBraidMonoid.twist n k` is a product of ascending rows of generators of the positive
braid monoid. In the braid group it is the Garside element `Braid.garside`: for `k = n - 1` that of
all `n` strands, for smaller `k` that of the first `k + 1` strands.

## Main results

* `Published2.Links.HalfTwist.toBraidGroup_twist_of_le`: the partial half twist on the first `k + 1`
  strands is the Garside element of `k + 1` strands.
* `Published2.Links.HalfTwist.toBraidGroup_twist`: the half twist is the Garside element.
* `Published2.Links.HalfTwist.toBraidGroup_eq_garside_iff`: no other element of the positive braid
  monoid represents the Garside element.
-/

namespace Published2.Links.HalfTwist

open Canon.PositiveBraidMonoid (gen row twist toBraidGroup)

variable {n : ℕ}

/-- A homomorphism from the braid group on `k + 1` strands that keeps the Artin generators sends the
Garside element to the partial half twist on the first `k + 1` strands. -/
theorem toBraidGroup_twist_of_le {k : ℕ} (hk : k ≤ n - 1)
    (φ : Braid.BraidGroup (k + 1) →* Canon.BraidGroup n)
    (hφ : ∀ i : Fin k, φ (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ ⟨i, by omega⟩) :
    toBraidGroup (twist n k) = φ (Braid.garside (k + 1)) := by
  have hgen : ∀ i < k, φ (Braid.BraidGroup.σNat (k + 1) i) = toBraidGroup (gen n i) := by
    intro i hi
    rw [Braid.BraidGroup.σNat_of_lt (show i < k + 1 - 1 from hi),
      Canon.PositiveBraidMonoid.gen_of_lt (by omega), Canon.PositiveBraidMonoid.toBraidGroup_σ]
    exact hφ ⟨i, hi⟩
  have hrow : ∀ j ≤ k,
      φ (Garside.ascProd (Braid.BraidGroup.σNat (k + 1)) j) = toBraidGroup (row n j) := by
    intro j
    induction j with
    | zero => simp [Garside.ascProd, row]
    | succ j ih =>
      intro hj
      rw [Garside.ascProd, row, map_mul, map_mul, ih (by omega), hgen j hj]
  have htwist : ∀ j ≤ k,
      φ (Garside.halfTwist (Braid.BraidGroup.σNat (k + 1)) j) = toBraidGroup (twist n j) := by
    intro j
    induction j with
    | zero => simp [Garside.halfTwist, twist]
    | succ j ih =>
      intro hj
      rw [Garside.halfTwist, twist, map_mul, map_mul, ih (by omega), hrow _ hj]
  rw [Braid.garside_eq_halfTwist]
  exact (htwist k le_rfl).symm

/-- The half twist of the positive braid monoid is the Garside element of the braid group. -/
theorem toBraidGroup_twist (n : ℕ) :
    toBraidGroup (twist n (n - 1)) = Bridge.Braid.groupEquiv n (Braid.garside n) := by
  cases n with
  | zero => simp [twist, Braid.garside]
  | succ n =>
    exact toBraidGroup_twist_of_le (n := n + 1) le_rfl
      (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom (Bridge.Braid.groupEquiv_σ (n := n + 1))

/-- The half twist is the only element of the positive braid monoid that represents the Garside
element. -/
theorem toBraidGroup_eq_garside_iff {x : Canon.PositiveBraidMonoid n} :
    toBraidGroup x = Bridge.Braid.groupEquiv n (Braid.garside n) ↔ x = twist n (n - 1) := by
  rw [← toBraidGroup_twist, Canon.PositiveBraidMonoid.toBraidGroup_injective.eq_iff]

end Published2.Links.HalfTwist

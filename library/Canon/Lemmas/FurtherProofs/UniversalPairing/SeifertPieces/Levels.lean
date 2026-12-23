/-
Partners in two groups with a common completion, at finite levels.
-/
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Partners at finite levels

Two groups that lie densely in one profinite group have partners at every level: pairs of elements
with the same image in the finite quotient of this level.  A homomorphism of the second group to
another group is seen by the levels when it is trivial on the partners of the identity at some
level.  Then it is carried to the first group.

## Main definitions

* `UniversalPairing.IsLevelGraph`: the pairs of partners.
* `UniversalPairing.IsSeen`: the homomorphisms that are seen.

## Main results

* `UniversalPairing.IsLevelGraph.exists_transfer`: homomorphisms that are seen are carried along.
-/

namespace UniversalPairing

variable {X Y G : Type*} [Group X] [Group Y] [Group G] {R : ℕ → Subgroup (X × Y)}

/-- **Partners at descending levels**: every element of either group has partners. -/
structure IsLevelGraph (R : ℕ → Subgroup (X × Y)) : Prop where
  /-- The levels descend. -/
  antitone : Antitone R
  /-- All elements of the first group have partners. -/
  exists_right (k : ℕ) (x : X) : ∃ y, (x, y) ∈ R k
  /-- All elements of the second group have partners. -/
  exists_left (k : ℕ) (y : Y) : ∃ x, (x, y) ∈ R k

/-- A homomorphism of the second group is seen when it is trivial on the partners of the identity
at some level. -/
def IsSeen (R : ℕ → Subgroup (X × Y)) (f : Y →* G) : Prop :=
  ∃ k, ∀ y, (1, y) ∈ R k → f y = 1

namespace IsLevelGraph

/-- The levels with the two groups exchanged. -/
theorem symm (h : IsLevelGraph R) :
    IsLevelGraph fun k => (R k).comap (MulEquiv.prodComm : Y × X ≃* X × Y).toMonoidHom where
  antitone _ _ hkl _ hx := h.antitone hkl hx
  exists_right := h.exists_left
  exists_left := h.exists_right

/-- **Homomorphisms that are seen are carried along**, and agree on partners from some level on. -/
theorem exists_transfer (h : IsLevelGraph R) {f : Y →* G} (hf : IsSeen R f) :
    ∃ (g : X →* G) (k : ℕ), ∀ l ≥ k, ∀ x y, (x, y) ∈ R l → g x = f y := by
  obtain ⟨k, hk⟩ := hf
  choose y hy using h.exists_right k
  have key : ∀ x z, (x, z) ∈ R k → f (y x) = f z := fun x z hz => by
    have h1 := hk ((y x)⁻¹ * z) (by simpa using mul_mem (inv_mem (hy x)) hz)
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  exact ⟨{ toFun := fun x => f (y x)
           map_one' := (key 1 1 (one_mem _)).trans (map_one f)
           map_mul' := fun x x' => (key _ _ (mul_mem (hy x) (hy x'))).trans (map_mul f _ _) },
    k, fun l hl x z hz => key x z (h.antitone hl hz)⟩

/-- Finitely many homomorphisms are carried along at one level. -/
theorem exists_forall_transfer (h : IsLevelGraph R) [Finite (Y →* G)] {p : (Y →* G) → Prop}
    (hp : ∀ f, p f → IsSeen R f) :
    ∃ k, ∀ f, p f → ∃ g : X →* G, ∀ l ≥ k, ∀ x y, (x, y) ∈ R l → g x = f y := by
  choose g κ hg using fun f : {f // p f} => h.exists_transfer (hp f.1 f.2)
  obtain ⟨k, hk⟩ := (Set.finite_range κ).bddAbove
  exact ⟨k, fun f hf => ⟨g ⟨f, hf⟩, fun l hl => hg _ l ((hk ⟨_, rfl⟩).trans hl)⟩⟩

end IsLevelGraph

end UniversalPairing

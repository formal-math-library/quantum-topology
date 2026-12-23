/-
Infinite families of maps between direct sums whose composites add up to bijections.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.NatInt

/-!
# Sums of composites

Let `m t : A s →+ B r` and `n t' : B r →+ A s'` be maps which belong to the elements of infinite
sets.  Each composite is a finite sum of other maps, up to a common sign, and for each `s` only
finitely many of these others do not vanish on `A s`.

## Main definition

* `FurtherProofs.MonopoleKnot.CompositeSum m n`: the other maps, which add up to a bijection of
  each group `A s`.
-/

open Function

namespace FurtherProofs.MonopoleKnot

/-- The composites of the maps `m t` and `n t'` are finite sums of maps, up to a sign, and all maps
with the domain `A s` which occur add up to a bijection of this group. -/
structure CompositeSum {I K : Type*} {A : I → Type*} {B : K → Type*} [∀ s, AddCommGroup (A s)]
    [∀ r, AddCommGroup (B r)] {P : I → K → Type*} {Q : K → I → Type*}
    (m : ∀ s r, P s r → A s →+ B r) (n : ∀ r s, Q r s → B r →+ A s) where
  /-- The indices of the maps. -/
  Index : I → I → Type 1
  /-- The maps. -/
  map (s s' : I) : Index s s' → A s →+ A s'
  /-- The composite to which a map belongs. -/
  pair (s s' : I) : Index s s' → Σ r, P s r × Q r s'
  exists_comp_eq : ∃ ε : ℤˣ, ∀ s r s' (t : P s r) (t' : Q r s'), ∃ F : Finset (Index s s'),
    (∀ x ∈ F, pair s s' x = ⟨r, t, t'⟩) ∧ (∀ x ∉ F, pair s s' x = ⟨r, t, t'⟩ → map s s' x = 0) ∧
      (n r s' t').comp (m s r t) = (ε : ℤ) • ∑ x ∈ F, map s s' x
  map_eq_zero (s s' : I) : s' ≠ s → ∀ x, map s s' x = 0
  exists_bijective (s : I) : ∃ F : Finset (Index s s), (∀ x ∉ F, map s s x = 0) ∧
    Bijective (∑ x ∈ F, map s s x)

end FurtherProofs.MonopoleKnot

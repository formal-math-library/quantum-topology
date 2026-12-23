import Canon.Combinatorics.NoncrossingPartition
import Canon.Other.Proofs.DiagramAlgebra.PlanarMatching

/-!
# Noncrossing matchings and noncrossing partitions

A matching of the `n` bottom and `m` top points of a strip is given by the involution that takes
every point to its partner. `Canon.PlanarMatching.Noncrossing` says that no two of the pairs
separate each other in the circular order of the boundary. The pairs are the blocks of a partition
of the boundary points, and `Setoid.IsNoncrossing` is the condition that a partition of numbered
points is noncrossing. The two conditions agree.

## Main definitions

* `Published.Links.NoncrossingMatching.boundaryEquiv`: the numbering of the boundary points in
  circular order.
* `Published.Links.NoncrossingMatching.pairs`: the partition of the boundary points, so numbered,
  into the pairs of a matching.

## Main results

* `Published.Links.NoncrossingMatching.noncrossing_iff`: a matching is noncrossing exactly when its
  partition into pairs is.
-/

namespace Published.Links.NoncrossingMatching

open Canon.PlanarMatching Function

variable {n m : ℕ}

/-- The numbering of the boundary points of a strip in the circular order that reads the bottom
points from left to right and then the top points from right to left. -/
def boundaryEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

/-- The number of a boundary point is its place `Canon.PlanarMatching.boundaryPosition`. -/
theorem val_boundaryEquiv (x : Fin n ⊕ Fin m) :
    (boundaryEquiv n m x : ℕ) = boundaryPosition x := by
  rcases x with i | j
  · rfl
  · simp [boundaryEquiv, Nat.sub_sub, add_comm]

/-- The partition of the boundary points, numbered in circular order, into the pairs of a point and
its partner. -/
def pairs {p : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (hp : Involutive p) : Setoid (Fin (n + m)) where
  r a b := b = a ∨ b = boundaryEquiv n m (p ((boundaryEquiv n m).symm a))
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro a b (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by rw [Equiv.symm_apply_apply, hp, Equiv.apply_symm_apply])
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (by rw [Equiv.symm_apply_apply, hp, Equiv.apply_symm_apply]) }

/-- Two boundary points are in one pair when they are equal or partners of each other. -/
theorem pairs_boundaryEquiv {p : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (hp : Involutive p)
    (x y : Fin n ⊕ Fin m) :
    pairs hp (boundaryEquiv n m x) (boundaryEquiv n m y) ↔ y = x ∨ y = p x := by
  change _ ∨ _ ↔ _
  rw [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]

/-- **A matching is noncrossing exactly when its partition into pairs is**: for an involution of the
boundary points of a strip, `Canon.PlanarMatching.Noncrossing` agrees with `Setoid.IsNoncrossing`
for the partition of the points, numbered in circular order, into the pairs. -/
theorem noncrossing_iff {p : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (hp : Involutive p) :
    Noncrossing p ↔ (pairs hp).IsNoncrossing := by
  have hlt : ∀ x y : Fin n ⊕ Fin m, boundaryEquiv n m x < boundaryEquiv n m y ↔
      boundaryPosition x < boundaryPosition y := fun x y => by
    rw [Fin.lt_def, val_boundaryEquiv, val_boundaryEquiv]
  constructor
  · intro h a b c d hab hbc hcd hac hbd
    obtain ⟨x, rfl⟩ := (boundaryEquiv n m).surjective a
    obtain ⟨y, rfl⟩ := (boundaryEquiv n m).surjective b
    obtain ⟨z, rfl⟩ := (boundaryEquiv n m).surjective c
    obtain ⟨w, rfl⟩ := (boundaryEquiv n m).surjective d
    rw [hlt] at hab hbc hcd
    rw [pairs_boundaryEquiv] at hac hbd
    rcases hac with rfl | rfl
    · exact absurd (hab.trans hbc) (lt_irrefl _)
    rcases hbd with rfl | rfl
    · exact absurd (hbc.trans hcd) (lt_irrefl _)
    exact absurd ⟨hab, hbc, hcd⟩ (h x y)
  · rintro h x y ⟨h1, h2, h3⟩
    rw [← hlt] at h1 h2 h3
    have h4 := h _ _ _ _ h1 h2 h3 ((pairs_boundaryEquiv hp _ _).2 (Or.inr rfl))
      ((pairs_boundaryEquiv hp _ _).2 (Or.inr rfl))
    rcases (pairs_boundaryEquiv hp _ _).1 h4 with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2

end Published.Links.NoncrossingMatching

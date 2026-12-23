/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Groups of a filtration with strata concentrated in one parity

A space is filtered by closed skeleta `X 0 ⊆ X 1 ⊆ ⋯`; in each degree `j` the groups `A p j` of
the skeleta and `S p j` of the strata form sequences that are exact to the left, with boundary
maps `δ : A p (j + 1) → S (p + 1) j`.  If the groups of a stratum vanish for `p + j` odd and the
complex of the strata, with differential `δ ∘ i`, is exact below degree `N`, then in positive
degree the group of `X N` is the top cohomology of that complex.

## Main results

* `KTheory.SkeletalTower.eq_zero_of_odd`: the vanishing in the other parity.
* `KTheory.SkeletalTower.surjective_inclusion`, `KTheory.SkeletalTower.inclusion_eq_zero_iff`:
  the top cohomology computes the group.
-/

namespace KTheory

universe u v

/-- The groups of the skeleta and of the strata of a filtration, with the maps between them and
the exactness of their sequences. -/
structure SkeletalTower (A : ℕ → ℕ → Type u) (S : ℕ → ℕ → Type v) [∀ p j, AddCommGroup (A p j)]
    [∀ p j, AddCommGroup (S p j)] where
  /-- From the stratum to the skeleton. -/
  inclusion (p j : ℕ) : S p j →+ A p j
  /-- Restriction to the skeleton below. -/
  restriction (p j : ℕ) : A (p + 1) j →+ A p j
  /-- The boundary map. -/
  boundary (p j : ℕ) : A p (j + 1) →+ S (p + 1) j
  /-- The lowest skeleton is the lowest stratum. -/
  bijective_zero (j : ℕ) : Function.Bijective (inclusion 0 j)
  /-- Exactness at the skeleton. -/
  exact_skeleton (p j : ℕ) : Function.Exact (inclusion (p + 1) j) (restriction p j)
  /-- Exactness at the skeleton below. -/
  exact_below (p j : ℕ) : Function.Exact (restriction p (j + 1)) (boundary p j)
  /-- Exactness at the stratum. -/
  exact_stratum (p j : ℕ) : Function.Exact (boundary p j) (inclusion (p + 1) j)

namespace SkeletalTower

variable {A : ℕ → ℕ → Type u} {S : ℕ → ℕ → Type v} [∀ p j, AddCommGroup (A p j)]
  [∀ p j, AddCommGroup (S p j)] (T : SkeletalTower A S)

/-- The differential of the complex of the strata. -/
def differential (p j : ℕ) : S p (j + 1) →+ S (p + 1) j :=
  (T.boundary p j).comp (T.inclusion p (j + 1))

/-- The complex of the strata is exact below degree `N`, and the strata are concentrated in the
parity of their degree. -/
structure IsExactBelow (N : ℕ) : Prop where
  /-- The strata vanish in the other parity. -/
  eq_zero (p j : ℕ) : p ≤ N → Odd (p + j) → ∀ x : S p j, x = 0
  /-- The first differential is injective. -/
  injective_zero (j : ℕ) : 0 < N → Function.Injective (T.differential 0 j)
  /-- Exactness at the strata in between. -/
  exact (p j : ℕ) : p + 1 < N → ∀ x : S (p + 1) (j + 1), T.differential (p + 1) j x = 0 →
    ∃ y : S p (j + 2), T.differential p (j + 1) y = x

variable {T} {N : ℕ}

/-- In positive degree the stratum surjects onto the skeleton in its parity, and the skeleton
vanishes in the other one. -/
theorem surjective_and_eq_zero (hT : T.IsExactBelow N) :
    ∀ p ≤ N, ∀ j, 0 < j → (Even (p + j) → Function.Surjective (T.inclusion p j)) ∧
      (Odd (p + j) → ∀ a : A p j, a = 0) := by
  intro p
  induction p with
  | zero =>
    refine fun hp j _ => ⟨fun _ => (T.bijective_zero j).2, fun hodd a => ?_⟩
    obtain ⟨x, rfl⟩ := (T.bijective_zero j).2 a
    rw [hT.eq_zero 0 j hp hodd x, map_zero]
  | succ p ih =>
    intro hp j hj
    refine ⟨fun heven a => ?_, fun hodd a => ?_⟩
    · have hpj : Odd (p + j) := by
        rw [Nat.odd_iff]
        rw [Nat.even_iff] at heven
        omega
      exact (T.exact_skeleton p j a).1 ((ih (by omega) j hj).2 hpj _)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hpk : Even (p + (k + 1)) := by
        rw [Nat.even_iff]
        rw [Nat.odd_iff] at hodd
        omega
      have hr : T.restriction p (k + 1) a = 0 := by
        obtain ⟨x, hx⟩ := (ih (by omega) (k + 1) hj).1 hpk (T.restriction p (k + 1) a)
        have hd : T.differential p k x = 0 := by
          show T.boundary p k (T.inclusion p (k + 1) x) = 0
          rw [hx]
          exact (T.exact_below p k _).2 ⟨a, rfl⟩
        rw [← hx]
        rcases p with _ | q
        · have h0 : x = 0 := hT.injective_zero k (by omega) (hd.trans (map_zero _).symm)
          rw [h0, map_zero]
        · obtain ⟨y, rfl⟩ := hT.exact q k (by omega) x hd
          exact (T.exact_stratum q (k + 1) _).2 ⟨T.inclusion q (k + 2) y, rfl⟩
      obtain ⟨y, rfl⟩ := (T.exact_skeleton p (k + 1) a).1 hr
      rw [hT.eq_zero _ _ hp hodd y, map_zero]

/-- **The skeleton vanishes in the parity opposite to its degree.** -/
theorem eq_zero_of_odd (hT : T.IsExactBelow N) {j : ℕ} (hj : 0 < j) (hodd : Odd (N + j))
    (a : A N j) : a = 0 :=
  (surjective_and_eq_zero hT N le_rfl j hj).2 hodd a

/-- **The top stratum surjects onto the skeleton.** -/
theorem surjective_inclusion (hT : T.IsExactBelow N) {j : ℕ} (hj : 0 < j)
    (heven : Even (N + j)) : Function.Surjective (T.inclusion N j) :=
  (surjective_and_eq_zero hT N le_rfl j hj).1 heven

/-- **The kernel of the map from the top stratum is the image of the differential.** -/
theorem inclusion_eq_zero_iff {p : ℕ} (hT : T.IsExactBelow (p + 1)) {j : ℕ}
    (heven : Even (p + 1 + j)) (x : S (p + 1) j) :
    T.inclusion (p + 1) j x = 0 ↔ ∃ y, T.differential p j y = x := by
  rw [T.exact_stratum p j x]
  constructor
  · rintro ⟨a, rfl⟩
    have hpj : Even (p + (j + 1)) := by rwa [← add_assoc, add_right_comm]
    obtain ⟨y, rfl⟩ := (surjective_and_eq_zero hT p p.le_succ (j + 1) j.succ_pos).1 hpj a
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩

end SkeletalTower

end KTheory

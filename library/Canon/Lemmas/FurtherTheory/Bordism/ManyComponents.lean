/-
There are infinitely many closed oriented manifolds in each dimension.
-/
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.SphereLagrangian

/-!
# Closed oriented manifolds with many components

The disjoint unions of spheres of dimension `m` have different numbers of components, so no finite
family of closed oriented manifolds of dimension `m` contains all of them, not even up to
homeomorphism.

## Main definitions

* `FurtherTheory.spheres m n`: the disjoint union of `n` spheres of dimension `m`.

## Main results

* `FurtherTheory.natCard_connectedComponents_spheres`: its number of components.
* `FurtherTheory.exists_isEmpty_homeomorph`: a finite family misses a closed oriented manifold.
* `FurtherTheory.infinite_closedOrientedManifold`: there are infinitely many.
-/

open BordismB Function

noncomputable section

namespace FurtherTheory

variable (m : ℕ)

/-- The disjoint union of `n` spheres of dimension `m`. -/
def spheres : ℕ → ClosedOrientedManifold m
  | 0 => ClosedOrientedManifold.empty m
  | n + 1 => (spheres n).sum (ClosedOrientedManifold.sphere m)

/-- A disjoint union of `n` spheres has `n` times as many components as one sphere. -/
theorem natCard_connectedComponents_spheres (n : ℕ) :
    Nat.card (ConnectedComponents (spheres m n).carrier) =
      n * Nat.card (ConnectedComponents (ClosedOrientedManifold.sphere m).carrier) := by
  induction n with
  | zero =>
    have : IsEmpty (spheres m 0).carrier := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (ConnectedComponents (spheres m 0).carrier) :=
      ⟨fun c => isEmptyElim (ConnectedComponents.surjective_coe c).choose⟩
    rw [Nat.card_of_isEmpty, Nat.zero_mul]
  | succ n ih =>
    rw [Nat.succ_mul, ← ih, ← Nat.card_sum]
    exact Nat.card_congr (ConnectedComponents.equivSum _ _)

variable {m}

/-- A finite family of closed oriented manifolds of dimension `m` does not contain all of them up
to homeomorphism. -/
theorem exists_isEmpty_homeomorph {ι : Type*} [Finite ι] (M : ι → ClosedOrientedManifold m) :
    ∃ N : ClosedOrientedManifold m, ∀ i, IsEmpty (N.carrier ≃ₜ (M i).carrier) := by
  obtain ⟨b, hb⟩ := (Set.finite_range
    fun i => Nat.card (ConnectedComponents (M i).carrier)).bddAbove
  have : Nonempty (ConnectedComponents (ClosedOrientedManifold.sphere m).carrier) :=
    (ClosedOrientedManifold.nonempty_sphere_carrier m).map ConnectedComponents.mk
  refine ⟨spheres m (b + 1), fun i => ⟨fun φ => ?_⟩⟩
  have h := hb (Set.mem_range_self i)
  rw [← Nat.card_congr φ.connectedComponentsEquiv, natCard_connectedComponents_spheres] at h
  exact absurd h (not_le.2 (Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ Nat.card_pos)))

variable (m) in
/-- There are infinitely many closed oriented manifolds of dimension `m`. -/
theorem infinite_closedOrientedManifold : Infinite (ClosedOrientedManifold m) :=
  not_finite_iff_infinite.1 fun _ =>
    have ⟨N, hN⟩ := exists_isEmpty_homeomorph (m := m) id
    (hN N).false (Homeomorph.refl _)

end FurtherTheory

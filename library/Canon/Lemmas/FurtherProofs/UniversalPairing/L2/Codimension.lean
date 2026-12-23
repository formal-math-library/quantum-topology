/-
Projections onto invariant subspaces of small codimension agree on basis vectors.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Projections

/-!
# Invariant subspaces of small codimension

Functions on a finite group are translated by the group.  If an invariant subspace has small
codimension in another one, compared with the order of the group, then the projections onto the
two subspaces are close to each other on every basis vector.

## Main results

* `Canon.ProfiniteBoundary.norm_starProjection_sub_single_le`: the distance of the projections.
-/

open Finset Module
open scoped RealInnerProductSpace

namespace Canon.ProfiniteBoundary

section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : Type*} [Fintype n]

/-- The dimension of a subspace is the sum of the squares of the lengths of the projections of an
orthonormal basis. -/
theorem sum_norm_sq_starProjection (b : OrthonormalBasis n ℝ V) (Z : Submodule ℝ V) :
    ∑ i, ‖Z.starProjection (b i)‖ ^ 2 = finrank ℝ Z := by
  let c := stdOrthonormalBasis ℝ Z
  have h1 : ∀ i, ‖Z.starProjection (b i)‖ ^ 2 = ∑ k, ‖⟪(c k : V), b i⟫‖ ^ 2 := fun i => by
    rw [Submodule.starProjection_apply, ← Submodule.coe_norm, ← c.sum_sq_norm_inner_right]
    refine sum_congr rfl fun k _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm,
    sum_congr rfl fun k _ => b.sum_sq_norm_inner_left (c k : V)]
  have h2 : ∀ k, ‖(c k : V)‖ = 1 := c.norm_eq_one
  simp [h2]

/-- The distance between the projections onto a subspace and onto a smaller one. -/
theorem norm_sq_starProjection_sub {E F : Submodule ℝ V} (h : E ≤ F) (v : V) :
    ‖F.starProjection v - E.starProjection v‖ ^ 2 =
      ‖F.starProjection v‖ ^ 2 - ‖E.starProjection v‖ ^ 2 := by
  have h1 : E.starProjection (F.starProjection v) = E.starProjection v :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) v
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (F.starProjection v) E, h1,
    add_sub_cancel_left, Submodule.starProjection_orthogonal_val, h1]

end Trace

variable {J : Type*} {G : J → Type} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  [∀ j, Fintype (G j)] {ι : Type} [DecidableEq ι] [Fintype ι]

/-- **Projections onto invariant subspaces of small codimension** in each other are close to each
other on every basis vector. -/
theorem norm_starProjection_sub_single_le {j : J} {E F : Submodule ℝ (EuclideanSpace ℝ (ι × G j))}
    (h : E ≤ F) (hE : ∀ g, ∀ v ∈ E, shift g v ∈ E) (hF : ∀ g, ∀ v ∈ F, shift g v ∈ F) {c : ℝ}
    (hc : 0 ≤ c) (hEF : (finrank ℝ F : ℝ) - finrank ℝ E ≤ c ^ 2 * Fintype.card (G j)) (i : ι)
    (g : G j) : ‖F.starProjection (EuclideanSpace.single (i, g) 1) -
      E.starProjection (EuclideanSpace.single (i, g) 1)‖ ≤ c := by
  let A : End ℝ (EuclideanSpace ℝ (ι × G j)) :=
    (F.starProjection : EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] _) -
      (E.starProjection : EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] _)
  have hA : ∀ v, A v = F.starProjection v - E.starProjection v := fun _ => rfl
  rw [← hA]
  refine norm_apply_single_le A (fun g v => ?_) hc ?_ i g
  · rw [hA, hA, starProjection_shift _ hE, starProjection_shift _ hF, map_sub]
  · simp_rw [hA, norm_sq_starProjection_sub h]
    rwa [sum_sub_distrib, sum_norm_sq_starProjection, sum_norm_sq_starProjection]

end Canon.ProfiniteBoundary

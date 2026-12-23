/-
The kernel of a symmetric operator that respects a filtration by finite-dimensional subspaces.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Kernels and filtrations

Let finite-dimensional subspaces `F 0 ≤ F 1 ≤ …` have a dense union in an inner product space, and
let a symmetric operator carry each of them to itself.  If from `N` on it has no kernel in the
part of `F (n + 1)` orthogonal to `F n`, then its kernel lies in `F N`.

## Main results

* `FurtherNotions.PoincareGrade.mem_of_apply_eq_zero`: the kernel.
-/

open scoped RealInnerProductSpace

namespace FurtherNotions.PoincareGrade

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : ℕ → Submodule ℝ E}
  [∀ n, FiniteDimensional ℝ (F n)] {T : E →ₗ[ℝ] E}

/-- The projections of a vector of the kernel are in the kernel. -/
theorem apply_starProjection_eq_zero (hT : T.IsSymmetric) (hTF : ∀ n, ∀ v ∈ F n, T v ∈ F n)
    {u : E} (hu : T u = 0) (n : ℕ) : T ((F n).starProjection u) = 0 := by
  have hm := hTF n _ ((F n).starProjection_apply_mem u)
  have h := (F n).starProjection_inner_eq_zero u _ (hTF n _ hm)
  rw [inner_sub_left, ← hT, hu, inner_zero_left, zero_sub, neg_eq_zero, ← hT] at h
  exact inner_self_eq_zero.1 h

/-- **The kernel lies in the filtration** from where on the graded parts have none. -/
theorem mem_of_apply_eq_zero (hF : Monotone F)
    (hdense : ∀ u, (∀ n, ∀ v ∈ F n, ⟪u, v⟫ = 0) → u = 0) (hT : T.IsSymmetric)
    (hTF : ∀ n, ∀ v ∈ F n, T v ∈ F n) {N : ℕ}
    (hN : ∀ n, N ≤ n → ∀ w ∈ F (n + 1), (∀ v ∈ F n, ⟪w, v⟫ = 0) → T w = 0 → w = 0)
    {u : E} (hu : T u = 0) : u ∈ F N := by
  have hstep : ∀ n, N ≤ n → (F (n + 1)).starProjection u = (F n).starProjection u := fun n hn => by
    refine sub_eq_zero.1 (hN n hn _ (Submodule.sub_mem _ ((F (n + 1)).starProjection_apply_mem u)
      (hF n.le_succ ((F n).starProjection_apply_mem u))) (fun v hv => ?_) ?_)
    · have h1 := (F (n + 1)).starProjection_inner_eq_zero u v (hF n.le_succ hv)
      have h2 := (F n).starProjection_inner_eq_zero u v hv
      rw [inner_sub_left] at h1 h2 ⊢
      linarith
    · rw [map_sub, apply_starProjection_eq_zero hT hTF hu, apply_starProjection_eq_zero hT hTF hu,
        sub_zero]
  have hall : ∀ n, N ≤ n → (F n).starProjection u = (F N).starProjection u := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep n hn, ih]
  have h0 : u - (F N).starProjection u = 0 := hdense _ fun n v hv => by
    rw [← hall (max n N) (le_max_right _ _)]
    exact (F (max n N)).starProjection_inner_eq_zero u v (hF (le_max_left _ _) hv)
  rw [sub_eq_zero.1 h0]
  exact (F N).starProjection_apply_mem u

end FurtherNotions.PoincareGrade

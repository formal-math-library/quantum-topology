/-
Functions defining the faces of a trisection.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls
import Canon.Lemmas.HandleCalculus.Trisection.Basic

/-!
# Face functions

Three functions with sum zero define the faces of a decomposition into three pieces: on the piece
`T c` the function `u c` is non-negative and zero on one face, `u (c + 1)` is non-positive and zero
on the other one, as for linear functions of the plane with the three sectors.

## Main definitions and results

* `HandleCalculus.Trisect.IsFaceFunctions T u`.
* `HandleCalculus.Trisect.IsFaceFunctions.pos_of_interior`, `succ_neg_of_interior`.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The derivative of a function read through a map. -/
theorem fderiv_comp_apply_differential {G : M → ℝ} {φ : EuclideanSpace ℝ (Fin 4) → M}
    {z : EuclideanSpace ℝ (Fin 4)} (hG : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (φ z))
    (hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ z) (w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (G ∘ φ) z w =
      differential (𝓡 4) 𝓘(ℝ, ℝ) G (φ z) (mfderiv (𝓡 4) (𝓡 4) φ z w) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hG hφ]
  rfl

/-- Smooth functions with sum zero, the `c`-th of which defines the face between `T (c + 2)` and
`T c` regularly and grows into `T c`; any two of them are independent on the common surface. -/
structure IsFaceFunctions (T : Fin 3 → Set M) (u : Fin 3 → M → ℝ) : Prop where
  /-- The functions are smooth. -/
  contMDiff : ∀ c, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (u c)
  /-- They add up to zero. -/
  sum_eq_zero : ∀ x, u 0 x + u 1 x + u 2 x = 0
  /-- The function of a piece is not negative on it. -/
  nonneg : ∀ c, ∀ x ∈ T c, 0 ≤ u c x
  /-- It vanishes exactly on the face with the preceding piece. -/
  eq_zero_iff : ∀ c, ∀ x ∈ T c, u c x = 0 ↔ x ∈ T (c + 2)
  /-- The next function is not positive on a piece. -/
  succ_nonpos : ∀ c, ∀ x ∈ T c, u (c + 1) x ≤ 0
  /-- It vanishes exactly on the face with the next piece. -/
  succ_eq_zero_iff : ∀ c, ∀ x ∈ T c, u (c + 1) x = 0 ↔ x ∈ T (c + 1)
  /-- The faces are regular levels. -/
  differential_ne_zero : ∀ c, ∀ x ∈ T (c + 2) ∩ T c, differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) x ≠ 0
  /-- The levels are transverse on the surface. -/
  indep : ∀ x ∈ ⋂ c, T c, LinearIndependent ℝ
    ![differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) x, differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) x]

namespace IsFaceFunctions

variable [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}
  {u : Fin 3 → M → ℝ} (hu : IsFaceFunctions T u) (hT : IsTrisection g k T)
include hu hT

/-- Inside a piece its function is positive. -/
theorem pos_of_interior {c : Fin 3} {x : M} (hx : x ∈ interior (T c)) : 0 < u c x := by
  refine (hu.nonneg c x (interior_subset hx)).lt_of_ne fun h => ?_
  exact disjoint_left.1 (hT.disjoint_interior ((by decide : ∀ c : Fin 3, c ≠ c + 2) c)) hx
    ((hu.eq_zero_iff c x (interior_subset hx)).1 h.symm)

/-- Inside a piece the next function is negative. -/
theorem succ_neg_of_interior {c : Fin 3} {x : M} (hx : x ∈ interior (T c)) : u (c + 1) x < 0 := by
  refine (hu.succ_nonpos c x (interior_subset hx)).lt_of_ne fun h => ?_
  exact disjoint_left.1 (hT.disjoint_interior ((by decide : ∀ c : Fin 3, c ≠ c + 1) c)) hx
    ((hu.succ_eq_zero_iff c x (interior_subset hx)).1 h)

end IsFaceFunctions

end HandleCalculus.Trisect

end

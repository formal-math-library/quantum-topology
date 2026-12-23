import Canon.Lemmas.Braid.SphereMotion.ChainTrack
import Canon.Lemmas.Braid.Torus

/-!
# The chain of letters and the torus braids

The word `Braid.SphereMotion.chain n b` runs once through the letters `0, …, n - 2`, all with the
sign `b`. With positive letters it is a word for the official torus braid with one twist. With
negative letters it is a word for the inverse of the product of the generators in decreasing order,
which is conjugate to the torus braid with one negative twist.

## Main results

* `Published3.Links.SphereMotion.mk_chain_true`, `Published3.Links.SphereMotion.mk_chain_false`: the
  braids of the two words.
-/

namespace Published3.Links.SphereMotion

open Braid BraidGroup Braid.SphereMotion

/-- **The chain of positive letters** is a word for the torus braid with one twist. -/
theorem mk_chain_true (n : ℕ) : mk n (FreeGroup.mk (chain n true)) = torusBraid n 1 := by
  have h : ∀ l : List (Fin (n - 1)),
      mk n (FreeGroup.mk (l.map fun a => (a, true))) = (l.map σ).prod := fun l => by
    induction l with
    | nil => exact map_one _
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, ← List.singleton_append,
        ← FreeGroup.mul_mk, map_mul]
      rfl
  rw [torusBraid_one_right]
  exact h _

/-- **The chain of negative letters** is a word for the inverse of the element `δ`, the product of
the generators in decreasing order. The Garside element conjugates the torus braid with one
negative twist to it. -/
theorem mk_chain_false (n : ℕ) :
    mk n (FreeGroup.mk (chain n false)) = (dualGarside n)⁻¹ ∧
      mk n (FreeGroup.mk (chain n false)) = garside n * torusBraid n (-1) * (garside n)⁻¹ := by
  have h : ∀ l : List (Fin (n - 1)),
      mk n (FreeGroup.mk (l.map fun a => (a, false))) = (l.reverse.map σ).prod⁻¹ := fun l => by
    induction l with
    | nil => exact (map_one (mk n)).trans inv_one.symm
    | cons a l ih =>
      rw [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, mul_inv_rev, ← ih,
        ← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
  have h1 : mk n (FreeGroup.mk (chain n false)) = (dualGarside n)⁻¹ := by
    rw [dualGarside_eq_prod]
    exact h _
  refine ⟨h1, ?_⟩
  rw [garside_mul_torusBraid, mul_inv_cancel_right, zpow_neg_one, h1]

end Published3.Links.SphereMotion

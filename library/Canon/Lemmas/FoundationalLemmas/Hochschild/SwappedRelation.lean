import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# A relation that no relation with the scalars on the other side explains

In a ring that is not commutative the scalars in the equational criterion of flatness stand to the
right of the coefficients: with them on the left a ring fails the criterion over itself.
-/

open scoped Quaternion

namespace FoundationalLemmas.SwappedRelation

/-- Over the algebra on `i` and `j` itself the relation `i j - k = 0` comes from no relation with
the scalars on the other side, `∑ aᵢⱼ fᵢ = 0`: that would be no criterion of flatness. -/
theorem exists_relation_not_swapped :
    ∃ f x : Fin 2 → ℍ[ℤ,0,0,0], ∑ i, f i • x i = 0 ∧
      ¬ ∃ (n : ℕ) (a : Fin 2 → Fin n → ℍ[ℤ,0,0,0]) (y : Fin n → ℍ[ℤ,0,0,0]),
        (∀ i, x i = ∑ t, a i t • y t) ∧ ∀ t, ∑ i, a i t * f i = 0 := by
  refine ⟨![⟨0, 1, 0, 0⟩, ⟨0, 0, 0, -1⟩], ![⟨0, 0, 1, 0⟩, 1], ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    ext <;> simp
  · rintro ⟨n, a, y, hx, ha⟩
    have h0 : ∀ t, (a 0 t).re = 0 ∧ (a 0 t).imJ = -(a 1 t).re := by
      intro t
      have e := ha t
      rw [Fin.sum_univ_two] at e
      have e1 := congrArg QuaternionAlgebra.imI e
      have e2 := congrArg QuaternionAlgebra.imK e
      simp at e1 e2
      exact ⟨e1, by linarith⟩
    let re : ℍ[ℤ,0,0,0] →+ ℤ := ⟨⟨QuaternionAlgebra.re, rfl⟩, fun _ _ => rfl⟩
    let imJ : ℍ[ℤ,0,0,0] →+ ℤ := ⟨⟨QuaternionAlgebra.imJ, rfl⟩, fun _ _ => rfl⟩
    have e1 := congrArg re (hx 1)
    have e0 := congrArg imJ (hx 0)
    rw [map_sum] at e0 e1
    change (1 : ℤ) = ∑ t, (a 1 t * y t).re at e1
    change (1 : ℤ) = ∑ t, (a 0 t * y t).imJ at e0
    have e : ∀ t, (a 0 t * y t).imJ = -(a 1 t * y t).re := fun t => by
      simp [(h0 t).1, (h0 t).2]
    rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_neg_distrib, ← e1] at e0
    norm_num at e0

end FoundationalLemmas.SwappedRelation

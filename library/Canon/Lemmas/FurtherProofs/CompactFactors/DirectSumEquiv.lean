/-
Equivalent direct sums of Lie algebras.
-/
import Mathlib.Algebra.Lie.DirectSum

/-!
# Equivalences of direct sums of Lie algebras

Two direct sums of Lie algebras with isomorphic summands are isomorphic, the index sets being
matched by a bijection.

## Main results

* `DirectSum.nonempty_lieEquiv_of_equiv`
-/

open scoped DirectSum

namespace DirectSum

/-- **A bijection of the index sets and isomorphisms of the summands give an isomorphism of the
direct sums.** -/
theorem nonempty_lieEquiv_of_equiv {R J K : Type*} [CommRing R] (e : K ≃ J) {L : J → Type*}
    {N : K → Type*} [∀ j, LieRing (L j)] [∀ j, LieAlgebra R (L j)] [∀ k, LieRing (N k)]
    [∀ k, LieAlgebra R (N k)] (f : ∀ k, Nonempty (N k ≃ₗ⁅R⁆ L (e k))) :
    Nonempty ((⨁ j, L j) ≃ₗ⁅R⁆ ⨁ k, N k) := by
  let g (k : K) : L (e k) ≃ₗ⁅R⁆ N k := (f k).some.symm
  let F : (⨁ j, L j) ≃ₗ[R] ⨁ k, N k := (lequivCongrLeft R e.symm).trans
    (DFinsupp.mapRange.linearEquiv fun k ↦ (g k).toLinearEquiv)
  have hF (x : ⨁ j, L j) (k : K) : F x k = g k (x (e k)) := rfl
  exact ⟨{ F with
    map_lie' := fun {x y} ↦ DFinsupp.ext fun k ↦ (hF _ k).trans <| by
      rw [bracket_apply, LieEquiv.map_lie, ← hF, ← hF]
      exact (bracket_apply N (F x) (F y) k).symm }⟩

end DirectSum

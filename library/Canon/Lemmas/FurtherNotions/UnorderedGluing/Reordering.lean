/-
Decorated tetrahedra whose vertices are put in another order.
-/
import Canon.Lemmas.FurtherNotions.ReorderedFlattening
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Permutation

/-!
# Decorated tetrahedra with reordered vertices

The flattening of a decorated tetrahedron with permuted vertices is that of the tetrahedron, with
its vertices reordered.

## Main results

* `FurtherNotions.UnorderedGluing.isReordering_permute`
-/

noncomputable section

open FurtherTheory.FlattenedBlochGroup DecoratedSimplex

namespace FurtherNotions.UnorderedGluing

open FlattenedBloch

/-- An exchange of two neighbours. -/
theorem isReordering_swap (j : Fin 3) (σ : Simplex 4) :
    IsReordering (Equiv.swap j.castSucc j.succ) (flattening σ)
      (flattening (permute (Equiv.swap j.castSucc j.succ) σ)) := by
  have h0 := logParam_flattening σ
  have h2 : ∀ σ : Simplex 4, (flattening σ).logParam 2 = -σ.w0 - σ.w1 := fun σ => by
    rw [← (logParam_flattening σ).1, ← (logParam_flattening σ).2]
    rfl
  have key : ∀ σ' : Simplex 4,
      (σ'.w0 = -σ.w0 → σ'.w1 = σ.w0 + σ.w1 → ∀ i,
        (flattening σ').logParam (Equiv.swap 1 2 i) = (-1 : ℤ) • (flattening σ).logParam i) ∧
      (σ'.w0 = σ.w0 + σ.w1 → σ'.w1 = -σ.w1 → ∀ i,
        (flattening σ').logParam (Equiv.swap 0 2 i) = (-1 : ℤ) • (flattening σ).logParam i) := by
    intro σ'
    obtain ⟨h0', h1'⟩ := logParam_flattening σ'
    have h2' := h2 σ'
    refine ⟨fun e₀ e₁ i => ?_, fun e₀ e₁ i => ?_⟩ <;> rw [neg_one_zsmul] <;> fin_cases i
    · show (flattening σ').logParam 0 = -(flattening σ).logParam 0
      rw [h0', h0.1, e₀]
    · show (flattening σ').logParam 2 = -(flattening σ).logParam 1
      rw [h2', h0.2, e₀, e₁]
      ring
    · show (flattening σ').logParam 1 = -(flattening σ).logParam 2
      rw [h1', h2, e₁]
      ring
    · show (flattening σ').logParam 2 = -(flattening σ).logParam 0
      rw [h2', h0.1, e₀, e₁]
      ring
    · show (flattening σ').logParam 1 = -(flattening σ).logParam 1
      rw [h1', h0.2, e₁]
    · show (flattening σ').logParam 0 = -(flattening σ).logParam 2
      rw [h0', h2, e₀]
      ring
  fin_cases j
  · refine (isReordering_iff (τ := Equiv.swap 1 2) (by decide +kernel)).2 ((key _).1 ?_ ?_)
    · show σ.len 1 3 + σ.len 0 2 - σ.len 1 2 - σ.len 0 3 = _
      rw [Simplex.w0]
      ring
    · show σ.len 1 2 + σ.len 0 3 - σ.len 1 0 - σ.len 2 3 = _
      rw [Simplex.w0, Simplex.w1, σ.len_comm 1 0]
      ring
  · refine (isReordering_iff (τ := Equiv.swap 0 2) (by decide +kernel)).2 ((key _).2 ?_ ?_)
    · show σ.len 0 3 + σ.len 2 1 - σ.len 0 1 - σ.len 2 3 = _
      rw [Simplex.w0, Simplex.w1, σ.len_comm 2 1]
      ring
    · show σ.len 0 1 + σ.len 2 3 - σ.len 0 2 - σ.len 1 3 = _
      rw [Simplex.w1]
      ring
  · refine (isReordering_iff (τ := Equiv.swap 1 2) (by decide +kernel)).2 ((key _).1 ?_ ?_)
    · show σ.len 0 2 + σ.len 1 3 - σ.len 0 3 - σ.len 1 2 = _
      rw [Simplex.w0]
      ring
    · show σ.len 0 3 + σ.len 1 2 - σ.len 0 1 - σ.len 3 2 = _
      rw [Simplex.w0, Simplex.w1, σ.len_comm 3 2]
      ring

/-- **The flattening of a decorated tetrahedron with permuted vertices.** -/
theorem isReordering_permute (f : Equiv.Perm (Fin 4)) (σ : Simplex 4) :
    IsReordering f.symm (flattening σ) (flattening (permute f σ)) := by
  have hf : f ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hf using Submonoid.closure_induction generalizing σ with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact isReordering_swap j σ
  | one => exact isReordering_one
  | mul x y _ _ hx hy => exact isReordering_trans (hx σ) (hy (permute x σ))

end FurtherNotions.UnorderedGluing

end

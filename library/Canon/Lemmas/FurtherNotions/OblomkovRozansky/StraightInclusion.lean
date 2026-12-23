/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Induction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandValue

/-!
# The inclusion of straight strands

The inclusion functor takes the straight strands of some consecutive strands to the straight strands
of all strands.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_knorrer_inclusion_strands`
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization OblomkovRozansky FurtherTheory FurtherNotions.KnorrerMatrix

namespace FurtherNotions.OblomkovRozansky

variable {a r n : ℕ}

/-- The point `X = 0`, `g = 1 + E`, `Y = 0`, for the matrix unit `E` opposite to `k`. -/
def transvectionPoint (k : Root n 1) : ReducedPoint n :=
  .mk 0 (GeneralLinearGroup.mkOfDetNeZero (transvection k.col k.row 1)
    (by simp [det_transvection_of_ne _ _ k.row_lt_col.ne'])) 0 (by simp) (by simp)

theorem lowerG_transvectionPoint (k l : Root n 1) :
    lowerG l (transvectionPoint k) = if l = k then 1 else 0 := by
  show transvection k.col k.row (1 : ℂ) l.col l.row = _
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne l.row_lt_col.ne', zero_add]
  split_ifs with h
  · rw [h, single_apply_same]
  · exact single_apply_of_ne _ _ _ _ _ fun e =>
      h (Root.ext (Subsingleton.elim _ _) e.2.symm e.1.symm)

/-- The entries of `g` below the diagonal, in a block, are independent on the points where `g` is
upper triangular but for the block. -/
theorem linearIndependent_lowerG_block (h : a + r ≤ n) :
    LinearIndependent ℂ fun (k : Root r 1) (z : (blockSpace a r n).Point) =>
      lowerG (blockRoot h k) z.1 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hk : transvectionPoint (blockRoot h k) ∈ blockLocus a r n :=
    (lowerLocus_outerRoots (monotone_blockLabel a r)).le fun l hl =>
      (lowerG_transvectionPoint _ l).trans (if_neg fun e =>
        mem_outerRoots_blockLabel.1 hl ((mem_range_blockRoot h).1 ⟨k, e.symm⟩))
  simpa [lowerG_transvectionPoint] using congrFun hc ⟨_, hk⟩

/-- **The inclusion functor takes straight strands to straight strands.** -/
theorem nonempty_knorrer_inclusion_strands (h : a + r ≤ n) :
    Nonempty ((knorrerFunctor n).obj ((inclusionFunctor h).obj
        ((Quotient.functor _).obj (reducedStrands r))) ≅ (homotopyClass n).obj
      ((unitMatrixFactorization n).twist (scalingCharacter _ n 2 (n * (n - 1)) 0))) := by
  obtain ⟨K, A₀, β, w, ⟨e₀⟩, ⟨P⟩, h₀, -⟩ := exists_inclusion_value (n := r) (a := 0) (Nat.zero_le _)
    noStrandsPresentation (κ := Empty) isEmptyElim isEmptyElim linearIndependent_empty_type
  obtain ⟨e₁⟩ := nonempty_inclusion_noStrands r
  obtain ⟨K', A, B, w', ⟨e⟩, ⟨P'⟩, h₁, h₂, -⟩ := exists_inclusion_value h P
    (fun k : Root r 1 => ⟨lowerG (blockRoot h k), g_mem_reducedRing _ _⟩)
    (fun _ => ⟨_, hasWeight_lowerG _⟩) (linearIndependent_lowerG_block h)
  obtain rfl : A = fun k z => z.g.val k.col k.row := funext fun k => by
    by_cases hk : k ∈ Set.range (blockRoot h)
    · obtain ⟨b, rfl⟩ := hk
      exact h₂ b b fun z => congrFun (h₀ b fun ⟨k, _⟩ => isEmptyElim k) _
    · exact h₁ k hk
  obtain ⟨f⟩ := nonempty_unit_value_iso P'
  rw [characterTwist_eq (ξ := scalingCharacter _ n 2 (n * (n - 1)) 0) _ _ fun g => by
    rw [scalingCharacter_char, zpow_zero, mul_one, ← cast_mul_pred, zpow_natCast]
    rfl] at f
  exact ⟨(knorrerFunctor n).mapIso ((inclusionFunctor h).mapIso (e₁.symm ≪≫ e₀) ≪≫ e) ≪≫ f⟩

end FurtherNotions.OblomkovRozansky

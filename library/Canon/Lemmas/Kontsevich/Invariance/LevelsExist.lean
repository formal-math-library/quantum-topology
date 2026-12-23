/-
A regular family of pictures whose end levels keep their order has levels.
-/
import Canon.Lemmas.Kontsevich.Invariance.Levels
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Existence of levels

When the ends of the intervals of heights of the edges of a regular family of pictures keep
their order over a set of parameters, sorting them at one parameter numbers them from the top
at all parameters: the family has levels.

## Main definitions

* `PictureFamily.endLevel`: the upper and the lower ends of all edges in one list.

## Main results

* `PictureFamily.IsRegularOn.exists_hasLevelsOn`: a regular family whose end levels keep their
  order has levels.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable (Q : PictureFamily)

/-- The end levels of the edges of a family in one list: first the upper ends of all edges, then
their lower ends. -/
def endLevel : Fin (Q.c + Q.c) → ℝ → ℝ :=
  Fin.addCases (fun e => Q.hi e) fun e => Q.lo e

/-- The first half of the list of end levels consists of the upper ends. -/
theorem endLevel_castAdd (e : Fin Q.c) : Q.endLevel (Fin.castAdd Q.c e) = Q.hi e :=
  Fin.addCases_left e

/-- The second half of the list of end levels consists of the lower ends. -/
theorem endLevel_natAdd (e : Fin Q.c) : Q.endLevel (Fin.natAdd Q.c e) = Q.lo e :=
  Fin.addCases_right e

variable {Q} {U : Set ℝ}

/-- The end levels of a regular family move smoothly. -/
theorem IsRegularOn.contDiffOn_endLevel (h : Q.IsRegularOn U) (k : Fin (Q.c + Q.c)) :
    ContDiffOn ℝ ∞ (Q.endLevel k) U := by
  induction k using Fin.addCases with
  | left e => rw [endLevel_castAdd]; exact h.smooth_hi e
  | right e => rw [endLevel_natAdd]; exact h.smooth_lo e

/-- Any two end levels of a family whose end levels keep their order are equal at all
parameters, or strictly ordered in the same way at all parameters. -/
theorem HasConstantOrderOn.endLevel_eq_or_lt (ho : Q.HasConstantOrderOn U)
    (k l : Fin (Q.c + Q.c)) :
    (∀ ξ ∈ U, Q.endLevel k ξ = Q.endLevel l ξ) ∨ (∀ ξ ∈ U, Q.endLevel k ξ < Q.endLevel l ξ) ∨
      ∀ ξ ∈ U, Q.endLevel l ξ < Q.endLevel k ξ := by
  induction k using Fin.addCases with
  | left e =>
    induction l using Fin.addCases with
    | left f =>
      simp only [endLevel_castAdd]
      exact (ho e f).1
    | right f =>
      simp only [endLevel_castAdd, endLevel_natAdd]
      rcases (ho f e).2.2 with h | h | h
      · exact Or.inl fun ξ hξ => (h ξ hξ).symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  | right e =>
    induction l using Fin.addCases with
    | left f =>
      simp only [endLevel_castAdd, endLevel_natAdd]
      exact (ho e f).2.2
    | right f =>
      simp only [endLevel_natAdd]
      exact (ho e f).2.1

/-- A regular family whose end levels keep their order has levels. -/
theorem IsRegularOn.exists_hasLevelsOn (h : Q.IsRegularOn U) (ho : Q.HasConstantOrderOn U) :
    ∃ (n : ℕ) (lev : Fin n → ℝ → ℝ) (top bot : Fin Q.c → Fin n), Q.HasLevelsOn U lev top bot := by
  rcases U.eq_empty_or_nonempty with hU | ⟨ξ₀, hξ₀⟩
  · subst hU
    exact ⟨2, fun _ _ => 0, fun _ => 0, fun _ => 1,
      ⟨fun _ => contDiffOn_const, fun ξ hξ => absurd hξ (Set.notMem_empty ξ),
        fun _ => Fin.zero_lt_one, fun ξ hξ => absurd hξ (Set.notMem_empty ξ),
        fun ξ hξ => absurd hξ (Set.notMem_empty ξ)⟩⟩
  · -- sort the end levels at one parameter, from the top
    set f : Fin (Q.c + Q.c) → ℝ := fun k => -Q.endLevel k ξ₀ with hf
    set σ : Equiv.Perm (Fin (Q.c + Q.c)) := Tuple.sort f with hσ
    have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
    have hle : ∀ {i j : Fin (Q.c + Q.c)}, i ≤ j →
        Q.endLevel (σ j) ξ₀ ≤ Q.endLevel (σ i) ξ₀ := fun {i j} hij =>
      neg_le_neg_iff.1 (hmono hij)
    refine ⟨Q.c + Q.c, fun i => Q.endLevel (σ i), fun e => σ.symm (Fin.castAdd Q.c e),
      fun e => σ.symm (Fin.natAdd Q.c e), ?_, ?_, ?_, ?_, ?_⟩
    · exact fun i => h.contDiffOn_endLevel (σ i)
    · intro ξ hξ i j hij
      rcases ho.endLevel_eq_or_lt (σ j) (σ i) with h1 | h1 | h1
      · exact (h1 ξ hξ).le
      · exact (h1 ξ hξ).le
      · exact absurd (hle hij) (not_le.2 (h1 ξ₀ hξ₀))
    · intro e
      by_contra hcon
      have h1 := hle (not_lt.1 hcon)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, endLevel_castAdd, endLevel_natAdd]
        at h1
      exact absurd h1 (not_le.2 (h.lo_lt_hi ξ₀ hξ₀ e))
    · intro ξ _ e
      show Q.hi e ξ = Q.endLevel (σ (σ.symm (Fin.castAdd Q.c e))) ξ
      rw [Equiv.apply_symm_apply, endLevel_castAdd]
    · intro ξ _ e
      show Q.lo e ξ = Q.endLevel (σ (σ.symm (Fin.natAdd Q.c e))) ξ
      rw [Equiv.apply_symm_apply, endLevel_natAdd]

end PictureFamily

end Invariance

end Kontsevich

end

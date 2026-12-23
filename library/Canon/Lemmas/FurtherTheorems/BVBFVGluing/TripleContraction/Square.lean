/-
A boundary operator in dimension one that does not square to zero.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointOperator
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.TripleContraction.Collapse
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# The condition on two vertices is needed for the square

On the field of the word `3, 4` at the right end the boundary operator of the interaction with a
triple contraction gives the field of `0, 1, 2`, and on this one that of `1, 2, 5, 6`.  So its
square does not vanish on a functional that is antisymmetric in the letters and sees the last word.

## Main definitions

* `FurtherTheorems.BVBFVGluing.TripleContraction.wordFunctional`: the functional.

## Main results

* `FurtherTheorems.BVBFVGluing.TripleContraction.not_boundaryOperatorSquaresToZero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.TwoVertexNeeded

section Order

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {V : Interaction n M ι}
  {G : GaugeData n M N} {oN : Manifold.Orientation (𝓡 n) N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The first order of the boundary operator** of a boundary of points is the collapse of one
vertex. -/
theorem exists_boundaryOperator_eq_X_smul (hn : n = 0)
    {f : List (G.variables ι).Point → StateRing} (hf : KillsZeros f) :
    ∃ g, boundaryOperator V G oN f = (PowerSeries.X : StateRing) • g ∧
      ∀ l, PowerSeries.coeff 0 (g l) = PowerSeries.coeff 0 (collapseTerm V G oN 0 f l) := by
  have h0 : boundaryOperator V G oN f = perturbativeBoundaryOperator V G oN f := by
    rw [boundaryOperator, boundaryDeRhamOperator_of_dim_zero hn hf, zero_add]
  have h1 : ∀ l, (PowerSeries.X : StateRing) ∣ boundaryOperator V G oN f l := fun l => by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
      perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.range_zero, Finset.sum_empty]
  choose g hg using h1
  refine ⟨g, funext hg, fun l => ?_⟩
  rw [← PowerSeries.coeff_succ_X_mul, ← hg, h0, perturbativeBoundaryOperator, PowerSeries.coeff_mk,
    Finset.sum_range_one]

end Order

namespace TripleContraction

open Manifold IntervalPropagator

/-- The sign of a permutation of the letters `1, 2, 5, 6`, zero on all other words. -/
def wordSign (J : List (Fin 7)) : ℤ :=
  if J.Perm (word 2).1 then (sortingSign (J.map fun i => ((1 : ℤ), i)) : ℤˣ) else 0

/-- It is antisymmetric. -/
theorem wordSign_swap (u v : List (Fin 7)) (a b : Fin 7) :
    wordSign (u ++ a :: b :: v) = -wordSign (u ++ b :: a :: v) := by
  have hiff : (u ++ a :: b :: v).Perm (word 2).1 ↔ (u ++ b :: a :: v).Perm (word 2).1 :=
    ((List.Perm.swap a b v).append_left u).congr_left _ |>.symm
  unfold wordSign
  by_cases h : (u ++ a :: b :: v).Perm (word 2).1
  · have hne : a ≠ b := by
      have hn : (u ++ a :: b :: v).Nodup := h.nodup_iff.2 (by decide)
      simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn
      exact hn.2.1.1.1
    rw [if_pos h, if_pos (hiff.1 h), List.map_append, List.map_cons, List.map_cons,
      sortingSign_swap_adjacent _ _ hne]
    simp
  · rw [if_neg h, if_neg fun h' => h (hiff.2 h'), neg_zero]

/-- The functional of one field at the right end that sees the sign of its word. -/
def wordFunctional : List (ruleData.variables (Fin 7)).Point → StateRing
  | [⟨Sum.inr (false, w, 0), α⟩] => wordSign w.1 * algebraMap ℝ StateRing (α.1 rightPoint ![])
  | _ => 0

theorem wordFunctional_mem :
    wordFunctional ∈ formalFunctionals (ruleData.variables (Fin 7)) StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), w, (_ | q)⟩) := i <;> simp [wordFunctional]
      rw [← mul_add]
      exact congrArg _ (map_add (algebraMap ℝ StateRing) _ _)
    all_goals simp [wordFunctional]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), w, (_ | q)⟩) := i <;> simp [wordFunctional, Algebra.smul_def]
      rw [mul_left_comm (algebraMap ℝ StateRing c)]
      exact congrArg _ (map_mul (algebraMap ℝ StateRing) _ _)
    all_goals simp [wordFunctional]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> simp [wordFunctional]

theorem isWordSymmetric_wordFunctional : IsWordSymmetric ruleData wordFunctional := by
  intro pre post inA u v a b q α
  rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩
  · cases inA <;> cases q <;> simp [wordFunctional, koszulSign]
    show (wordSign (u ++ a :: b :: v) : StateRing) * _ =
      -((wordSign (u ++ b :: a :: v) : StateRing) * _)
    rw [wordSign_swap u v a b, Int.cast_neg, neg_mul]
  all_goals simp [wordFunctional]

/-- **The boundary operator does not square to zero.** -/
theorem not_boundaryOperatorSquaresToZero :
    ¬ BoundaryOperatorSquaresToZero interaction coordinates := by
  intro h
  have : Fintype space.N := @Fintype.ofFinite _ (inferInstanceAs (Finite IntervalModel.Ends))
  have hF := killsZeros_of_mem_formalFunctionals wordFunctional_mem
  obtain ⟨g, hg, hg0⟩ := exists_boundaryOperator_eq_X_smul (V := interaction)
    (oN := space.boundaryOrientation) rfl hF
  have hgz : KillsZeros g := fun l hl => by
    have h0 := KillsZeros.boundaryOperator interaction space.boundaryOrientation rfl hF l hl
    rw [hg] at h0
    exact (mul_eq_zero.1 h0).resolve_left PowerSeries.X_ne_zero
  obtain ⟨g', hg', hg0'⟩ := exists_boundaryOperator_eq_X_smul (V := interaction)
    (oN := space.boundaryOrientation) rfl hgz
  have h0 := congrFun (h wordFunctional wordFunctional_mem isWordSymmetric_wordFunctional)
    [endField (word 0) true]
  rw [hg, StateScaling.boundaryOperator_smul, hg'] at h0
  have h1 : g' [endField (word 0) true] = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left PowerSeries.X_ne_zero)).resolve_left
      PowerSeries.X_ne_zero
  obtain ⟨z, e, s, hz, hcollapse⟩ := exists_collapseTerm_eq 0 true
  obtain ⟨z', e', s', hz', hcollapse'⟩ := exists_collapseTerm_eq 1 s
  have hmonomial : ∀ {z : ℂ}, z ≠ 0 → ∀ e, hbarMonomial z e ≠ 0 := fun hz e =>
    (((isUnit_iff_ne_zero.2 hz).map _).mul (LaurentPolynomial.isUnit_T e)).ne_zero
  have hvalue : PowerSeries.coeff 0 (wordFunctional [endField (word 2) s']) ≠ 0 := by
    have hs : signOf s' ≠ 0 := by cases s' <;> simp [signOf]
    have hw : wordSign (word 2).1 ≠ 0 := by
      rw [wordSign, if_pos (List.Perm.refl _)]
      exact Units.ne_zero _
    have he : wordFunctional [endField (word 2) s'] =
        algebraMap ℝ StateRing (wordSign (word 2).1 * signOf s') := by
      rw [map_mul, map_intCast]
      rfl
    rw [he, PowerSeries.algebraMap_apply, PowerSeries.coeff_zero_C]
    exact (map_ne_zero (algebraMap ℝ (LaurentPolynomial ℂ))).2
      (mul_ne_zero (Int.cast_ne_zero.2 hw) hs)
  refine mul_ne_zero (hmonomial hz e) (mul_ne_zero (hmonomial hz' e') hvalue) ?_
  calc _ = hbarMonomial z e * PowerSeries.coeff 0 (g [endField (word 1) s]) := by
        rw [hg0, ← PowerSeries.coeff_C_mul]
        exact congrArg _ (congrArg _ (hcollapse' wordFunctional)).symm
    _ = PowerSeries.coeff 0 (g' [endField (word 0) true]) := by
        rw [hg0', ← PowerSeries.coeff_C_mul]
        exact congrArg _ (hcollapse g).symm
    _ = 0 := by rw [h1, map_zero]

end TripleContraction

end FurtherTheorems.BVBFVGluing

end

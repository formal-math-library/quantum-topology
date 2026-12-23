/-
The complex of all empty rectangles, which sees no marks.
-/
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.WeightedChainOp
import Mathlib.Data.ZMod.Basic

/-!
# The grid complex with all variables equal to one

Setting every variable to one makes the grid complex the vector space on the grid states with the
sum of all empty rectangles as differential, whatever the marks are.

## Main definitions

* `Grid.rectSum`: this differential, and `Grid.rectSumOn`: the sum of some of the rectangles.
* `Grid.Diagram.forgetExponent`: setting the variables to one in the basis of the monomials.

## Main results

* `Grid.Diagram.forgetExponent_weightedChainOp`: the reduction of a count of rectangles.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The sum of all empty rectangles, on the vector space on the grid states. -/
noncomputable def rectSum (n : ℕ) :
    (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x), Finsupp.single r.tgt 1

/-- The differential on a state. -/
theorem rectSum_single (x : Equiv.Perm (Fin n)) :
    rectSum n (Finsupp.single x 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x), Finsupp.single r.tgt 1 := by
  rw [rectSum, Finsupp.linearCombination_single, one_smul]

/-- The sum of the empty rectangles of a kind. -/
noncomputable def rectSumOn (cond : RectB n → Prop) [DecidablePred cond] :
    Module.End (ZMod 2) (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      if cond r.rect then Finsupp.single r.tgt 1 else 0

/-- A sum of rectangles of a kind on a state. -/
theorem rectSumOn_single (cond : RectB n → Prop) [DecidablePred cond] (x : Equiv.Perm (Fin n)) :
    rectSumOn cond (Finsupp.single x 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if cond r.rect then Finsupp.single r.tgt 1 else 0 := by
  rw [rectSumOn, Finsupp.linearCombination_single, one_smul]

/-- All rectangles. -/
theorem rectSumOn_true : rectSumOn (fun _ : RectB n => True) = rectSum n := by
  refine Finsupp.lhom_ext fun x a => ?_
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, rectSumOn_single,
    rectSum_single]
  simp

namespace Diagram

/-- A combination of monomials with the exponents forgotten. -/
noncomputable def forgetExponent (n : ℕ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst

/-- Forgetting the exponent of a monomial. -/
theorem forgetExponent_single (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (a : ZMod 2) :
    forgetExponent n (Finsupp.single g a) = Finsupp.single g.1 a := by
  rw [forgetExponent, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- A chain of states is the image of one of monomials. -/
theorem forgetExponent_surjective : Function.Surjective (forgetExponent n) := by
  intro v
  refine ⟨v.mapDomain fun x => (x, 0), ?_⟩
  rw [forgetExponent, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_id

/-- Forgetting exponents turns a count of rectangles into a sum of rectangles. -/
theorem forgetExponent_weightedChainOp (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (cond cond' : RectB n → Prop) [DecidablePred cond] [DecidablePred cond']
    (h : ∀ r, cond r ↔ cond' r) (ch : RectB n → Fin n × Fin n → ℤ)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    forgetExponent n (G.weightedChainOp (ZMod 2) ∅ (fun r => (((S r : ℤˣ) : ℤ) : ZMod 2))
        cond ch z) = rectSumOn cond' (forgetExponent n z) := by
  refine LinearMap.congr_fun (f := forgetExponent n ∘ₗ G.weightedChainOp (ZMod 2) ∅ _ cond ch)
    (g := rectSumOn cond' ∘ₗ forgetExponent n) (Finsupp.lhom_ext fun g a => ?_) z
  obtain ⟨x, m⟩ := g
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, forgetExponent_single,
    weightedChainOp_single, rectSumOn_single, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hu : (((S r : ℤˣ) : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (S r) with e | e <;> simp [e]
  rw [hu, one_smul, apply_ite (forgetExponent n), map_zero]
  exact if_congr (h r.rect) (by simp [chainTermOn, forgetExponent_single]) rfl

end Diagram

end Grid

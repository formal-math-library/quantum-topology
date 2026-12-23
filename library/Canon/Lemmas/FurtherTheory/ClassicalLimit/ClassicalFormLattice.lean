/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalForm
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# `U_A` is a flat form of the quantum group

Let `A` be the ring of the rational functions regular at `q = 1`.  The form `U_A` spans `U_q(𝔤)`
over `ℂ(q)`: every element becomes an element of `U_A` after multiplication by a non-zero element
of `A`.  As `A` is a valuation ring and `U_A` has no torsion, `U_A` is flat over `A`.

## Main statements

* `FurtherTheory.ClassicalLimit.Uq.exists_smul_mem_classicalForm`.
* `FurtherTheory.ClassicalLimit.Uq.flat_classicalForm`.
-/

noncomputable section

namespace FurtherTheory.ClassicalLimit

open QuantumGroup

open RootDatum (rootLattice)

/-- The ring of the functions regular at `1` is a valuation ring. -/
theorem valuationRing_classicalRing : ValuationRing classicalRing := by
  refine { cond' := fun a b => ?_ }
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, Or.inr (mul_zero b)⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, Or.inl (mul_zero a)⟩
  have ha' : (a : RatFunc ℂ) ≠ 0 := fun h => ha (Subtype.ext h)
  have hb' : (b : RatFunc ℂ) ≠ 0 := fun h => hb (Subtype.ext h)
  rcases mem_classicalRing_or_inv_mem ((b : RatFunc ℂ) / a) with h | h
  · exact ⟨⟨_, h⟩, Or.inl (Subtype.ext (mul_div_cancel₀ _ ha'))⟩
  · rw [inv_div] at h
    exact ⟨⟨_, h⟩, Or.inr (Subtype.ext (mul_div_cancel₀ _ hb'))⟩

namespace Uq

open QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I}

/-- Every element of `U_q(𝔤)` has a non-zero multiple by an element of `A` in `U_A`. -/
theorem exists_smul_mem_classicalForm
    (x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) :
    ∃ a : classicalRing, a ≠ 0 ∧ (a : RatFunc ℂ) • x ∈ classicalForm C := by
  induction x using Uq.induction_on with
  | algebraMap r =>
    obtain ⟨a, ha, har⟩ : ∃ a : classicalRing, a ≠ 0 ∧
        (a : RatFunc ℂ) * r ∈ classicalRing := by
      rcases mem_classicalRing_or_inv_mem r with h | h
      · exact ⟨1, one_ne_zero, by simpa using h⟩
      · rcases eq_or_ne r 0 with rfl | hr
        · exact ⟨1, one_ne_zero, by simp⟩
        · exact ⟨⟨_, h⟩, fun h0 => inv_ne_zero hr (congrArg Subtype.val h0), by
            simp [inv_mul_cancel₀ hr]⟩
    refine ⟨a, ha, ?_⟩
    rw [Algebra.smul_def, ← map_mul, Algebra.algebraMap_eq_smul_one]
    exact smul_mem_of_regular _ har (one_mem _)
  | E i => exact ⟨1, one_ne_zero, by simpa using E_mem_classicalForm i⟩
  | F i => exact ⟨1, one_ne_zero, by simpa using F_mem_classicalForm i⟩
  | K μ => exact ⟨1, one_ne_zero, by simpa using K_mem_classicalForm μ⟩
  | add x y hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [MulMemClass.coe_mul, smul_add, mul_comm, mul_smul, mul_comm (b : RatFunc ℂ), mul_smul]
    exact add_mem (smul_mem_of_regular _ b.2 hax) (smul_mem_of_regular _ a.2 hby)
  | mul x y hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [MulMemClass.coe_mul, ← smul_mul_smul_comm]
    exact mul_mem hax hby

/-- `U_A` has no torsion over `A`. -/
theorem torsion_classicalForm :
    Submodule.torsion classicalRing (classicalForm C) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨a, ha⟩
  have h := congrArg (fun y : classicalForm C =>
    (y : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C))) ha
  change ((a : classicalRing) : RatFunc ℂ) •
    (x : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) = 0 at h
  exact (Submodule.mem_bot _).2 (Subtype.ext ((smul_eq_zero.1 h).resolve_left fun h0 =>
    nonZeroDivisors.coe_ne_zero a (Subtype.ext h0)))

/-- `U_A` is flat over `A`. -/
theorem flat_classicalForm : Module.Flat classicalRing (classicalForm C) := by
  have := valuationRing_classicalRing
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 torsion_classicalForm

end Uq

end FurtherTheory.ClassicalLimit

end

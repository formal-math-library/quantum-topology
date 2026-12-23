/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.LieGenerators
import Canon.Lemmas.KashiwaraVergne.Tder
import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# Tangential derivations and their tuples

A derivation `u` of the completed free Lie algebra on finitely many letters is tangential when each
`u(x_k)` is a bracket `[x_k, a_k]`.  These derivations are those of the tuples in `KV.tder`.

## Main definitions

* `KV.lieTupleDer`: the derivation of a tuple.

## Main results

* `KV.lieDerivation_ext_gen`: a derivation is determined by its values on the letters.
* `KV.bijective_lieTupleDer`: the tuples correspond to the tangential derivations.
-/

open GradedCompletion (degreeGE)
open FreeAlgebra (gradedPart)

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- The derivation of the Lie series of a tuple in `KV.tder`. -/
noncomputable def lieTupleDer (a : tder K n) : LieDerivation K (lie K (Fin n)) (lie K (Fin n)) :=
  ⟨(tupleDer a.1).restrict fun f hf =>
      tupleDer_mem_lie (fun k => (mem_tder_iff.mp a.2 k).1) hf, fun f g => Subtype.ext (by
    change tupleDer a.1 (f.1 * g.1 - g.1 * f.1) =
      (f.1 * tupleDer a.1 g.1 - tupleDer a.1 g.1 * f.1) -
        (g.1 * tupleDer a.1 f.1 - tupleDer a.1 f.1 * g.1)
    rw [map_sub, tupleDer_mul, tupleDer_mul]
    abel)⟩

/-- The value of the derivation of a tuple at a letter. -/
theorem coe_lieTupleDer_gen (a : tder K n) (k : Fin n) :
    (lieTupleDer a ⟨gen k, gen_mem_lie k⟩ : Ass K (Fin n)) = gen k * a.1 k - a.1 k * gen k :=
  tupleDer_gen a.1 k

/-- Derivations of the Lie series that agree on the letters are equal. -/
theorem lieDerivation_ext_gen [CharZero K]
    {D D' : LieDerivation K (lie K (Fin n)) (lie K (Fin n))}
    (h : ∀ k, D ⟨gen k, gen_mem_lie k⟩ = D' ⟨gen k, gen_mem_lie k⟩) : D = D' := by
  have key : ∀ (N : ℕ) (f : lie K (Fin n)),
      (D f : Ass K (Fin n)) - D' f ∈ degreeGE (gradedPart K (Fin n)) N := by
    intro N
    induction N with
    | zero => exact fun f => mem_degreeGE_iff.2 fun d hd => absurd hd (Nat.not_lt_zero d)
    | succ N ih =>
      intro f
      obtain ⟨l, hl, hf⟩ := exists_eq_sum_bracket_gen f.2
      have e : f = ∑ x, (coeff [x] (f : Ass K (Fin n)) • (⟨gen x, gen_mem_lie x⟩ : lie K (Fin n)) +
          ⁅(⟨l x, hl x⟩ : lie K (Fin n)), (⟨gen x, gen_mem_lie x⟩ : lie K (Fin n))⁆) := by
        refine Subtype.ext (hf.trans ?_)
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      have e' : ∀ E : LieDerivation K (lie K (Fin n)) (lie K (Fin n)), (E f : Ass K (Fin n)) =
          ∑ x, (coeff [x] (f : Ass K (Fin n)) • (E ⟨gen x, gen_mem_lie x⟩ : Ass K (Fin n)) +
            ((l x * (E ⟨gen x, gen_mem_lie x⟩ : Ass K (Fin n)) -
                (E ⟨gen x, gen_mem_lie x⟩ : Ass K (Fin n)) * l x) -
              (gen x * (E ⟨l x, hl x⟩ : Ass K (Fin n)) -
                (E ⟨l x, hl x⟩ : Ass K (Fin n)) * gen x))) := fun E => by
        conv_lhs => rw [e]
        rw [map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_add, map_smul, LieDerivation.apply_lie_eq_sub]
        rfl
      rw [e' D, e' D', ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun x _ => ?_
      have hx := gen_mem_degreeGE_one (K := K) x
      have h1 := mul_mem_degreeGE hx (ih ⟨l x, hl x⟩)
      rw [add_comm 1 N] at h1
      have h2 := Submodule.sub_mem _ (mul_mem_degreeGE (ih ⟨l x, hl x⟩) hx) h1
      rw [h]
      convert h2 using 1
      rw [mul_sub, sub_mul]
      abel
  exact LieDerivation.ext fun f => Subtype.ext (eq_of_forall_sub_mem_degreeGE fun N => key N f)

/-- **Tangential derivations are their normalised tuples**: the tuples in `KV.tder K n` correspond
to the derivations `u` of the completed free Lie algebra on the letters `x_1, …, x_n` for which
there are Lie series `a_k` with `u(x_k) = [x_k, a_k]`, the tuple `(a_1, …, a_n)` to the one with
these values. No continuity is asked of a derivation. -/
theorem bijective_lieTupleDer [CharZero K] (n : ℕ) :
    (∀ (a : tder K n) k, (lieTupleDer a ⟨gen k, gen_mem_lie k⟩ : Ass K (Fin n)) =
        gen k * a.1 k - a.1 k * gen k) ∧
      Function.Injective (@lieTupleDer K _ n) ∧
      Set.range (@lieTupleDer K _ n) = {u | ∃ a : Fin n → lie K (Fin n), ∀ k,
        u ⟨gen k, gen_mem_lie k⟩ = ⁅(⟨gen k, gen_mem_lie k⟩ : lie K (Fin n)), a k⁆} := by
  refine ⟨coe_lieTupleDer_gen, fun a b h => Subtype.ext (tupleDer_injOn_tder a.2 b.2
    (congrArg Ass.der (funext fun k => ?_))), Set.ext fun u => ⟨?_, fun ⟨a, ha⟩ => ?_⟩⟩
  · rw [← coe_lieTupleDer_gen, ← coe_lieTupleDer_gen]
    exact congrArg (fun D : LieDerivation K (lie K (Fin n)) (lie K (Fin n)) =>
      (D ⟨gen k, gen_mem_lie k⟩ : Ass K (Fin n))) h
  · rintro ⟨a, rfl⟩
    exact ⟨fun k => ⟨a.1 k, (mem_tder_iff.mp a.2 k).1⟩,
      fun k => Subtype.ext (coe_lieTupleDer_gen a k)⟩
  · obtain ⟨b, hb, h⟩ := exists_mem_tder_tupleDer_eq fun k => (a k).2
    refine ⟨⟨b, hb⟩, lieDerivation_ext_gen fun k => (Subtype.ext ?_ : _ = _).trans (ha k).symm⟩
    change tupleDer b (gen k) = _
    rw [h, tupleDer_gen]
    rfl

end KV

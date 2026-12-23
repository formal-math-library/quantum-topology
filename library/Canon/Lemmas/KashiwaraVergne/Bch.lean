import Canon.Lemmas.KashiwaraVergne.TupleDegree
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.Lemmas.KashiwaraVergne.LieEval

/-!
# The Campbell–Hausdorff series of tuples of series

The Campbell–Hausdorff series `KV.bch a b` of two tuples of noncommutative formal series is the
value of the Lie series `ch(x, y)` at the two tuples, computed in the Lie algebra of tuples.
This file proves its first properties:

* `KV.bch_mem_tder`: it preserves the space `KV.tder K n` of tangential derivations;
* `KV.tanExp_bch`: the group law `exp (ch(a, b)) = exp a ∘ exp b` of the tangential
  automorphisms;
* `KV.ins_bch`: it commutes with the coface maps;
* `KV.bch_sub_mem_tupleDegGE`: the expansion `ch(a, b) = a + b + [a, b] / 2 + ⋯`;
* `KV.bch_sub_bch_mem_tupleDegGE`: if `a`, `b` are changed by terms of degree at least `d`,
  then `ch(a, b)` changes by the sum of these terms, up to terms of degree at least `d + 1`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

section Bch

variable {m n : ℕ} [CharZero K]

omit [CharZero K] in
/-- Both members of a pair of tuples lie in a submodule of tuples. -/
private theorem pair_mem {S : Submodule K (Fin n → Ass K (Fin n))} {a b : Fin n → Ass K (Fin n)}
    (ha : a ∈ S) (hb : b ∈ S) (y : Fin 2) : ![a, b] y ∈ S := by
  fin_cases y
  · exact ha
  · exact hb

omit [CharZero K] in
/-- The difference of two products in a ring, less first-order terms `U`, `V`, written with the
differences of the factors less those terms. -/
private theorem mul_sub_mul_sub_add {R : Type*} [Ring R] (A A' B B' U V : R) :
    A * B - A' * B' - (U + V) =
      (A - A' - U) * B + U * (B - 1) + (A' - 1) * V + A' * (B - B' - V) := by
  noncomm_ring

/-- The Campbell–Hausdorff series of two tuples in `KV.tder K n` lies in `KV.tder K n`. -/
theorem bch_mem_tder {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n) (hb : b ∈ tder K n) :
    bch a b ∈ tder K n :=
  lieEval_mem_tder _ (pair_mem ha hb)

/-- The group law: `exp (ch(a, b)) = exp a ∘ exp b`. -/
theorem tanExp_bch {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tupleDegGE K n 1)
    (hb : b ∈ tupleDegGE K n 1) : tanExp (bch a b) = tanExp a * tanExp b := by
  have hN : ∀ y : Fin 2, RaisesDegree (tupleDer (![a, b] y)) := fun y => raisesDegree_tupleDer _
  rw [bch, tanExp_lieEval (ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)) (pair_mem ha hb), exp_ch,
    opEval_mul hN, opEval_exp_gen, opEval_exp_gen]
  rfl

/-- The coface maps commute with the Campbell–Hausdorff series of tuples. -/
theorem ins_bch (s : Fin n → Option (Fin m)) (a b : Fin m → Ass K (Fin m)) :
    ins s (bch a b) = bch (ins s a) (ins s b) := by
  rw [bch, bch, ins_lieEval]
  congr 1
  funext y
  fin_cases y <;> rfl

/-- `ch(a, b) = a + b + [a, b] / 2 + ⋯`. -/
theorem bch_sub_mem_tupleDegGE {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tupleDegGE K n 1)
    (hb : b ∈ tupleDegGE K n 1) :
    bch a b - (a + b + (2 : K)⁻¹ • tbr a b) ∈ tupleDegGE K n 3 := by
  have hc : ∀ y : Fin 2, ![a, b] y ∈ tupleDegGE K n 1 := pair_mem ha hb
  have hx : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hy : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have h := lieEval_sub_mem_tupleDegGE _ _ (ch_sub_mem_degreeGE_three hx hy) hc
  rw [lieEval_add, lieEval_add, lieEval_smul, lieEval_gen 0 hc, lieEval_gen 1 hc,
    lieEval_gen_mul_sub 0 1 hc] at h
  exact h

/-- Perturbation of the Campbell–Hausdorff series in its two arguments. -/
theorem bch_sub_bch_mem_tupleDegGE {a a' b b' : Fin n → Ass K (Fin n)}
    (ha : a ∈ tder K n) (ha' : a' ∈ tder K n) (hb : b ∈ tder K n) (hb' : b' ∈ tder K n) {d : ℕ}
    (hd : 1 ≤ d) (h1 : a - a' ∈ tupleDegGE K n d) (h2 : b - b' ∈ tupleDegGE K n d) :
    bch a b - bch a' b' - ((a - a') + (b - b')) ∈ tupleDegGE K n (d + 1) := by
  have ha1 := tder_le_tupleDegGE_one (K := K) n ha
  have ha1' := tder_le_tupleDegGE_one (K := K) n ha'
  have hb1 := tder_le_tupleDegGE_one (K := K) n hb
  have hb1' := tder_le_tupleDegGE_one (K := K) n hb'
  have hc := bch_mem_tder ha hb
  have hc' := bch_mem_tder ha' hb'
  have hc1 := tder_le_tupleDegGE_one (K := K) n hc
  have hc1' := tder_le_tupleDegGE_one (K := K) n hc'
  -- the operators at hand
  have hA := raisesDegreeBy_tanExp_sub ha1 ha1' hd h1
  have hB := raisesDegreeBy_tanExp_sub hb1 hb1' hd h2
  have hDa := raisesDegreeBy_tupleDer h1
  have hDb := raisesDegreeBy_tupleDer h2
  have hEb : RaisesDegreeBy 1 (tanExp b - 1) := raisesDegreeBy_tanExp_sub_one le_rfl hb1
  have hEa' : RaisesDegreeBy 1 (tanExp a' - 1) := raisesDegreeBy_tanExp_sub_one le_rfl ha1'
  have hEb0 : RaisesDegreeBy 0 (tanExp b) := by
    have e : tanExp b - 1 + 1 = tanExp b := by abel
    rw [← e]
    exact (hEb.mono (Nat.zero_le 1)).add raisesDegreeBy_one
  have hEa0' : RaisesDegreeBy 0 (tanExp a') := by
    have e : tanExp a' - 1 + 1 = tanExp a' := by abel
    rw [← e]
    exact (hEa'.mono (Nat.zero_le 1)).add raisesDegreeBy_one
  -- `exp c - exp c' - (u + v)` raises degrees by `d + 1`
  have hkey : RaisesDegreeBy (d + 1)
      (tanExp (bch a b) - tanExp (bch a' b') - tupleDer ((a - a') + (b - b'))) := by
    have e : tanExp (bch a b) - tanExp (bch a' b') - tupleDer ((a - a') + (b - b')) =
        (tanExp a - tanExp a' - tupleDer (a - a')) * tanExp b +
          tupleDer (a - a') * (tanExp b - 1) +
          (tanExp a' - 1) * tupleDer (b - b') +
          tanExp a' * (tanExp b - tanExp b' - tupleDer (b - b')) := by
      rw [tanExp_bch ha1 hb1, tanExp_bch ha1' hb1', tupleDer_add]
      exact mul_sub_mul_sub_add (R := Module.End K (Ass K (Fin n))) _ _ _ _ _ _
    rw [e]
    have t1 := hA.mul hEb0
    have t2 := hDa.mul hEb
    have t3 := hEa'.mul hDb
    have t4 := hEa0'.mul hB
    rw [show 1 + d = d + 1 by omega] at t3
    rw [show 0 + (d + 1) = d + 1 by omega] at t4
    exact ((t1.add t2).add t3).add t4
  -- hence `c - c'` starts in degree `d`
  have hw : (a - a') + (b - b') ∈ tupleDegGE K n d := Submodule.add_mem _ h1 h2
  have hcc : bch a b - bch a' b' ∈ tupleDegGE K n d := by
    refine sub_mem_tupleDegGE_of_raisesDegreeBy hc hc' ?_
    have e : tanExp (bch a b) - tanExp (bch a' b') - tupleDer ((a - a') + (b - b')) +
        tupleDer ((a - a') + (b - b')) = tanExp (bch a b) - tanExp (bch a' b') := by abel
    rw [← e]
    exact (hkey.mono (Nat.le_succ d)).add (raisesDegreeBy_tupleDer hw)
  -- and the tangential derivation of the difference raises degrees by `d + 1`
  have hC := raisesDegreeBy_tanExp_sub hc1 hc1' hd hcc
  set v : Fin n → Ass K (Fin n) := bch a b - bch a' b' - ((a - a') + (b - b')) with hv
  have hvd : v ∈ tupleDegGE K n d := Submodule.sub_mem _ hcc hw
  have hvt : v ∈ tder K n :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hc hc')
      (Submodule.add_mem _ (Submodule.sub_mem _ ha ha') (Submodule.sub_mem _ hb hb'))
  have hDv : RaisesDegreeBy (d + 1) (tupleDer v) := by
    have e : tupleDer v = (tanExp (bch a b) - tanExp (bch a' b') - tupleDer ((a - a') + (b - b'))) -
        (tanExp (bch a b) - tanExp (bch a' b') - tupleDer (bch a b - bch a' b')) := by
      rw [hv, sub_eq_add_neg (bch a b - bch a' b'), tupleDer_add, tupleDer_neg]
      abel
    rw [e]
    exact hkey.sub hC
  have hh0 : homTuple d v = 0 := by
    refine eq_zero_of_raisesDegreeBy_tupleDer (homTuple_mem_tder hvt d)
      (homTuple_mem_tupleHom d v) ?_
    have e : tupleDer (homTuple d v) = tupleDer v - tupleDer (v - homTuple d v) := by
      rw [sub_eq_add_neg v, tupleDer_add, tupleDer_neg]
      abel
    rw [e]
    exact hDv.sub (raisesDegreeBy_tupleDer (sub_homTuple_mem_tupleDegGE hvd))
  have h := sub_homTuple_mem_tupleDegGE hvd
  rwa [hh0, sub_zero] at h

end Bch

end KV

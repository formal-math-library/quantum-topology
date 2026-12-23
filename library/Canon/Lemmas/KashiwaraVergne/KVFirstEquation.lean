import Canon.Lemmas.KashiwaraVergne.AssociativeSeries
import Canon.Lemmas.KashiwaraVergne.Cosimplicial
import Canon.Lemmas.KashiwaraVergne.StrandSum
import Canon.Lemmas.KashiwaraVergne.Subst

/-!
# The first Kashiwara–Vergne equation from the pentagon equation

Proposition 7.4 of Alekseev and Torossian, first equation: if the solution `Φ_F` of the pentagon
equation attached to a tangential automorphism `F = exp u` of the free Lie algebra on `x`, `y`
fixes `x + y + z`, and `u = r / 2 + ⋯`, then `F (x + y)` is the Campbell–Hausdorff series
`ch(x, y)`.

## Main results

* `KV.subst_tanExp_add_assoc`: the series `χ(x, y) = F (x + y)` is associative,
  `χ(x, χ(y, z)) = χ(χ(x, y), z)`.
* `KV.tanExp_apply_add_eq_ch`: `F (x + y) = ch(x, y)`, as an associative Lie series
  `x + y + [x, y] / 2 + ⋯` is the Campbell–Hausdorff series.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

variable [CharZero K]

/-- If the pentagon solution of `F = exp u` fixes `x + y + z`, then `χ(x, y) = F (x + y)` is
associative: `χ(x, χ(y, z)) = χ(χ(x, y), z)`. -/
theorem subst_tanExp_add_assoc (u : Fin 2 → Ass K (Fin 2))
    (hsp : pentagonSolution u (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2) :
    subst ![gen 0, subst ![gen 1, gen 2] (tanExp u (gen 0 + gen 1))] (tanExp u (gen 0 + gen 1)) =
      (subst ![subst ![gen 0, gen 1] (tanExp u (gen 0 + gen 1)), gen 2]
        (tanExp u (gen 0 + gen 1)) : Ass K (Fin 3)) := by
  have e : ∀ (a : Fin 3 → Ass K (Fin 3)) (f : Ass K (Fin 3)), tanExp a (tanExp (-a) f) = f :=
    fun a f => by rw [← Module.End.mul_apply, tanExp_mul_tanExp_neg, Module.End.one_apply]
  -- `F^{2,3} F^{1,23} (x + y + z) = F^{1,2} F^{12,3} (x + y + z)`
  have h1 : tanExp (ins ![none, some 0, some 1] u)
      (tanExp (ins ![some 0, some 1, some 1] u) (gen 0 + gen 1 + gen 2)) =
      tanExp (ins ![some 0, some 1, none] u)
        (tanExp (ins ![some 0, some 0, some 1] u) (gen 0 + gen 1 + gen 2)) := by
    have h := congrArg (fun f => tanExp (ins ![some 0, some 1, none] u)
      (tanExp (ins ![some 0, some 0, some 1] u) f)) hsp
    simp only [pentagonSolution, Module.End.mul_apply] at h
    rwa [e, e] at h
  -- the left-hand side
  have h2 : tanExp (ins ![none, some 0, some 1] u)
      (tanExp (ins ![some 0, some 1, some 1] u) (gen 0 + gen 1 + gen 2)) =
      subst ![gen 0, subst ![gen 1, gen 2] (tanExp u (gen 0 + gen 1))]
        (tanExp u (gen 0 + gen 1)) := by
    have h := tanExp_ins_apply_strandSum_add ![some 0, some 1, some 1] u
    have h' := tanExp_ins_apply_strandSum_add ![none, some 0, some 1] u
    rw [strandSum_zero_one_one] at h
    rw [strandSum_none_zero_one] at h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h h'
    have hfam : (fun i => tanExp (ins ![none, some 0, some 1] u) (![gen 0, gen 1 + gen 2] i)) =
        ![gen 0, subst ![gen 1, gen 2] (tanExp u (gen 0 + gen 1))] := by
      funext i
      fin_cases i
      · exact tanExp_ins_gen_of_eq_none u rfl
      · exact h'
    rw [add_assoc, h, IsFilteredAlgHom.map_subst (isFilteredAlgHom_tanExp _) _ (fun i => by
      rw [← strandSum_zero_one_one]; exact coeff_nil_strandSum _ i), hfam]
  -- the right-hand side
  have h3 : tanExp (ins ![some 0, some 1, none] u)
      (tanExp (ins ![some 0, some 0, some 1] u) (gen 0 + gen 1 + gen 2)) =
      subst ![subst ![gen 0, gen 1] (tanExp u (gen 0 + gen 1)), gen 2]
        (tanExp u (gen 0 + gen 1)) := by
    have h := tanExp_ins_apply_strandSum_add ![some 0, some 0, some 1] u
    have h' := tanExp_ins_apply_strandSum_add ![some 0, some 1, none] u
    rw [strandSum_zero_zero_one] at h
    rw [strandSum_zero_one_none] at h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h h'
    have hfam : (fun i => tanExp (ins ![some 0, some 1, none] u) (![gen 0 + gen 1, gen 2] i)) =
        ![subst ![gen 0, gen 1] (tanExp u (gen 0 + gen 1)), gen 2] := by
      funext i
      fin_cases i
      · exact h'
      · exact tanExp_ins_gen_of_eq_none u rfl
    rw [h, IsFilteredAlgHom.map_subst (isFilteredAlgHom_tanExp _) _ (fun i => by
      rw [← strandSum_zero_zero_one]; exact coeff_nil_strandSum _ i), hfam]
  rw [← h2, ← h3, h1]

/-- Proposition 7.4, first equation. -/
theorem tanExp_apply_add_eq_ch {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2)
    (hsp : pentagonSolution u (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2) :
    tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
  refine eq_ch_of_assoc ?_ ?_ (subst_tanExp_add_assoc u hsp)
  · exact tanExp_mem_lie (fun k => (mem_tder_iff.mp hu k).1)
      ((lie K (Fin 2)).add_mem (gen_mem_lie 0) (gen_mem_lie 1))
  · have hxy : (gen 0 + gen 1 : Ass K (Fin 2)) ∈ degreeGE (gradedPart K (Fin 2)) 1 :=
      Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1)
    have h0 : u 0 - (2 : K)⁻¹ • gen 1 ∈ degreeGE (gradedPart K (Fin 2)) 2 := by
      simpa [rTuple] using mem_tupleDegGE_iff.mp h1 0
    have h1' : u 1 ∈ degreeGE (gradedPart K (Fin 2)) 2 := by
      simpa [rTuple] using mem_tupleDegGE_iff.mp h1 1
    have e2 : tupleDer u (gen 0 + gen 1) - (2 : K)⁻¹ • (gen 0 * gen 1 - gen 1 * gen 0) =
        gen 0 * (u 0 - (2 : K)⁻¹ • gen 1) - (u 0 - (2 : K)⁻¹ • gen 1) * gen 0 +
          (gen 1 * u 1 - u 1 * gen 1) := by
      rw [map_add, tupleDer_gen, tupleDer_gen]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    have e3 : tanExp u (gen 0 + gen 1) -
        (gen 0 + gen 1 + (2 : K)⁻¹ • (gen 0 * gen 1 - gen 1 * gen 0)) =
        (tanExp u (gen 0 + gen 1) - (gen 0 + gen 1 + tupleDer u (gen 0 + gen 1))) +
          (tupleDer u (gen 0 + gen 1) - (2 : K)⁻¹ • (gen 0 * gen 1 - gen 1 * gen 0)) := by
      abel
    have t1 : ∀ (k : Fin 2) {f : Ass K (Fin 2)}, f ∈ degreeGE (gradedPart K (Fin 2)) 2 →
        gen k * f - f * gen k ∈ degreeGE (gradedPart K (Fin 2)) 3 := fun k f hf =>
      Submodule.sub_mem _ (Ass.mul_mem_degreeGE (m := 1) (n := 2) (gen_mem_degreeGE_one k) hf)
        (Ass.mul_mem_degreeGE (m := 2) (n := 1) hf (gen_mem_degreeGE_one k))
    rw [e3, e2]
    exact Submodule.add_mem _ (tanExp_sub_add_mem_degreeGE (m := 1) u hxy)
      (Submodule.add_mem _ (t1 0 h0) (t1 1 h1'))

end KV

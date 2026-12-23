/-
Forgetting the extra letter in derivations and their conjugates.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceInsert
import Canon.Lemmas.GoldmanTuraev.Algebra.TupleActionBasic
import Canon.Lemmas.GoldmanTuraev.Algebra.AdSeries

/-!
# Forgetting the extra letter

On series linear in `T`, forgetting `T` commutes with the tangential derivations free of `T`, with
their conjugations and with power series of commutators.

## Main results

* `GoldmanTuraev.forgetExtra_tupleDer_extend`: derivations linear in `T` on series free of `T`.
* `GoldmanTuraev.forgetExtra_adTuple`: conjugations.
* `GoldmanTuraev.forgetExtra_adSeries`: power series of commutators.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {n : ℕ}

theorem forgetExtra_split (a b : Ass K (Fin n)) :
    forgetExtra (extend a * extra * extend b : Ass K (Fin (n + 1))) = a * b := by
  rw [forgetExtra_mul_extend, forgetExtra_extend_mul, forgetExtra_extra, mul_one]

/-- Forgetting `T` commutes with derivations free of it. -/
theorem forgetExtra_tupleDer (u : Fin n → Ass K (Fin n)) {f : Ass K (Fin (n + 1))}
    (hf : IsLinearExtra f) :
    forgetExtra (tupleDer (extendTuple u) f) = tupleDer u (forgetExtra f) := by
  refine Ass.ext fun w => ?_
  refine hf.apply_eq_of_words
    (φ := Ass.coeff w ∘ₗ forgetExtra ∘ₗ tupleDer (extendTuple u))
    (ψ := Ass.coeff w ∘ₗ tupleDer u ∘ₗ forgetExtra) (w.length + 2) (fun g hg => ?_)
    (fun g hg => ?_) fun p q => ?_
  · exact Ass.mem_degreeGE_iff_coeff.1 (forgetExtra_mem_degreeGE (m := w.length + 1)
      (tupleDer_mem_degreeGE _ hg)) w (Nat.lt_succ_self _)
  · exact Ass.mem_degreeGE_iff_coeff.1 (tupleDer_mem_degreeGE _
      (forgetExtra_mem_degreeGE (m := w.length + 1) hg)) w (Nat.lt_succ_self _)
  simp only [LinearMap.comp_apply]
  rw [tupleDer_extendTuple_split, map_add, forgetExtra_split, forgetExtra_split, forgetExtra_split,
    tupleDer_mul]

/-- Forgetting `T` in a derivation linear in `T`, on series free of `T`. -/
theorem forgetExtra_tupleDer_extend (E : Fin (n + 1) → Ass K (Fin (n + 1))) (f : Ass K (Fin n)) :
    forgetExtra (tupleDer E (extend f)) =
      tupleDer (fun i : Fin n => forgetExtra (E i.castSucc)) f := by
  refine Ass.ext fun w => ?_
  refine apply_eq_of_words (φ := Ass.coeff w ∘ₗ forgetExtra ∘ₗ tupleDer E ∘ₗ extend)
    (ψ := Ass.coeff w ∘ₗ tupleDer fun i : Fin n => forgetExtra (E i.castSucc)) (w.length + 2)
    (fun g hg => ?_) (fun g hg => ?_) (fun v => ?_) f
  · exact Ass.mem_degreeGE_iff_coeff.1 (forgetExtra_mem_degreeGE (m := w.length + 1)
      (tupleDer_mem_degreeGE E (Ass.subst_mem_degreeGE _ hg))) w (Nat.lt_succ_self _)
  · exact Ass.mem_degreeGE_iff_coeff.1 (tupleDer_mem_degreeGE _ hg) w (by omega)
  simp only [LinearMap.comp_apply]
  congr 1
  induction v with
  | nil => simp [word, extend_one, tupleDer_one]
  | cons i v ih =>
    rw [word, List.map_cons, List.prod_cons, extend_mul, tupleDer_mul, map_add,
      forgetExtra_extend_mul, ih, forgetExtra_mul_extend, extend_gen, tupleDer_gen, map_sub,
      ← extend_gen, forgetExtra_extend_mul, forgetExtra_mul_extend, tupleDer_mul, tupleDer_gen]

/-- Forgetting `T` commutes with the brackets with tuples free of it. -/
theorem forgetExtra_bracketTuple (u : Fin n → Ass K (Fin n))
    {E : Fin (n + 1) → Ass K (Fin (n + 1))} (hE : ∀ i, IsLinearExtra (E i)) (k : Fin n) :
    forgetExtra (bracketTuple (extendTuple u) E k.castSucc) =
      bracketTuple u (fun i : Fin n => forgetExtra (E i.castSucc)) k := by
  rw [bracketTuple_apply, bracketTuple_apply, tbr, tbr, extendTuple_castSucc, map_add, map_sub,
    map_sub, forgetExtra_tupleDer u (hE _), forgetExtra_tupleDer_extend, forgetExtra_extend_mul,
    forgetExtra_mul_extend]

/-- Forgetting `T` commutes with the conjugations by tuples free of it. -/
theorem forgetExtra_adTuple {u : Fin n → Ass K (Fin n)} (hu : ∀ k, Ass.coeff [] (u k) = 0)
    {E : Fin (n + 1) → Ass K (Fin (n + 1))} (hE : ∀ i, IsLinearExtra (E i)) (k : Fin n) :
    forgetExtra (adTuple (extendTuple u) E k.castSucc) =
      adTuple u (fun i : Fin n => forgetExtra (E i.castSucc)) k := by
  set g := fun i : Fin n => forgetExtra (E i.castSucc)
  have hpow : ∀ (m : ℕ), (∀ i, IsLinearExtra ((bracketTuple (extendTuple u) ^ m) E i)) ∧
      (fun i : Fin n => forgetExtra ((bracketTuple (extendTuple u) ^ m) E i.castSucc)) =
        (bracketTuple u ^ m) g := by
    intro m
    induction m with
    | zero => exact ⟨hE, rfl⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      refine ⟨fun i => ((HasExtraDegree.bracketTuple (hasExtraDegree_extendTuple u)
        (fun j => (ih.1 j).hasExtraDegree)) i).isLinearExtra, funext fun i => ?_⟩
      rw [forgetExtra_bracketTuple u ih.1, ih.2]
  refine Ass.ext fun w => ?_
  have hlast : Ass.coeff w ((bracketTuple u ^ (w.length + 1)) g k) = 0 :=
    Ass.mem_degreeGE_iff_coeff.1 (mem_tupleDegGE_iff.1 (bracketTuple_pow_mem hu g _) k) w
      (Nat.lt_succ_self _)
  have e : ∀ i ∈ range (w.length + 1),
      Ass.coeff ((w.map Fin.castSucc).insertIdx i (Fin.last n))
          (adTuple (extendTuple u) E k.castSucc) =
        ∑ m ∈ range (w.length + 2), (m.factorial : K)⁻¹ *
          Ass.coeff ((w.map Fin.castSucc).insertIdx i (Fin.last n))
            ((bracketTuple (extendTuple u) ^ m) E k.castSucc) := by
    intro i hi
    rw [adTuple, Ass.coeff_sum, List.length_insertIdx_of_le_length (by simp at hi ⊢; omega),
      List.length_map]
    simp only [map_smul, smul_eq_mul]
  rw [coeff_forgetExtra, sum_congr rfl e, sum_comm, adTuple, Ass.coeff_sum, sum_range_succ]
  simp only [← mul_sum, ← coeff_forgetExtra, congrFun (hpow _).2 k, hlast, mul_zero, add_zero,
    map_smul, smul_eq_mul]

/-- Forgetting `T` commutes with power series of commutators with series free of it. -/
theorem forgetExtra_adSeries (p : PowerSeries K) {x : Ass K (Fin n)} (hx : Ass.coeff [] x = 0)
    (f : Ass K (Fin (n + 1))) :
    forgetExtra (adSeries p (extend x) f) = adSeries p x (forgetExtra f) := by
  refine Ass.ext fun w => ?_
  have hpow : ∀ m, forgetExtra ((adLeft (extend x) ^ m) f) = (adLeft x ^ m) (forgetExtra f) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, adLeft_apply, map_sub, forgetExtra_extend_mul,
        forgetExtra_mul_extend, ih, pow_succ', Module.End.mul_apply, adLeft_apply]
  have hlast : Ass.coeff w ((adLeft x ^ (w.length + 1)) (forgetExtra f)) = 0 :=
    Ass.mem_degreeGE_iff_coeff.1 (adLeft_pow_mem hx _ _) w (Nat.lt_succ_self _)
  have e : ∀ i ∈ range (w.length + 1),
      Ass.coeff ((w.map Fin.castSucc).insertIdx i (Fin.last n)) (adSeries p (extend x) f) =
        ∑ m ∈ range (w.length + 2), PowerSeries.coeff m p *
          Ass.coeff ((w.map Fin.castSucc).insertIdx i (Fin.last n))
            ((adLeft (extend x) ^ m) f) := by
    intro i hi
    rw [coeff_adSeries, List.length_insertIdx_of_le_length (by simp at hi ⊢; omega),
      List.length_map]
  rw [coeff_forgetExtra, sum_congr rfl e, sum_comm, coeff_adSeries, sum_range_succ]
  simp only [← mul_sum, ← coeff_forgetExtra, hpow, hlast, mul_zero, add_zero]

end GoldmanTuraev

end

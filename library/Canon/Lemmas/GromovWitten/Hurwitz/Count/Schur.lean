/-
Products of transpositions counted by the Schur functions.
-/
import Canon.Combinatorics.Young.ContentSum
import Canon.Combinatorics.Young.Kappa
import Canon.Lemmas.Checks.SymmetricCharacter.Parts
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Words
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Hecke.Seminormal.SchurTrace
import Canon.Lemmas.Hecke.Seminormal.TorusPlethysmSym
import Canon.Lemmas.LMOV.Congruence.Shape
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.PowerSumSpecialization

/-!
# Products of transpositions and Schur functions

The sum of all transpositions is the sum of the Jucys–Murphy elements at `t = 1`, which acts on the
tableaux of one shape by the sum of the contents.  So the power sums of the products of a
permutation with the words of `r` transpositions add up to a combination of Schur functions whose
coefficients are multiples of the `r`-th powers of these numbers.

## Main definitions

* `GromovWitten.transpositions`: the transpositions of a finite set.
* `GromovWitten.factorizationCount`: the number of words of `r` transpositions with a given product.

## Main results

* `GromovWitten.exists_sum_cycleWeight_eq`: the sum over the words as a combination of Schur
  functions.
* `GromovWitten.factorizationCount_eq`: the number of words, by the values of the Schur functions
  at `p_1 = 1` and `p_k = 0` for `k ≥ 2`.
-/

open Equiv Finset HeckeAlgebraB HeckeAlgebraB.ContentRep SymmetricFunction

namespace GromovWitten

/-- Twice the sum of the contents of a diagram is its framing number. -/
theorem two_mul_contentSum (μ : YoungDiagram) : 2 * μ.contentSum = μ.kappa := by
  have h : μ.contentSum = ∑ i ∈ range (μ.colLen 0), ∑ j ∈ range (μ.rowLen i), ((j : ℤ) - i) :=
    sum_finset_product _ _ _ fun p => by
      rw [mem_range, mem_range, ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_cells]
      exact ⟨fun h => ⟨μ.up_left_mem le_rfl (Nat.zero_le _) h, h⟩, And.right⟩
  rw [h, YoungDiagram.kappa, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
  have h2 : (2 : ℤ) * ∑ j ∈ range (μ.rowLen i), (j : ℤ) =
      (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1) := by
    induction μ.rowLen i with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [h2]
  ring

variable {d : ℕ}

/-- The transpositions of a finite set. -/
def transpositions (α : Type*) [Fintype α] [DecidableEq α] : Finset (Perm α) :=
  univ.offDiag.image fun p => swap p.1 p.2

/-- The members of the finite set are the transpositions. -/
theorem mem_transpositions {α : Type*} [Fintype α] [DecidableEq α] {τ : Perm α} :
    τ ∈ transpositions α ↔ τ.IsSwap := by
  simp [transpositions, Perm.IsSwap, eq_comm]

/-- The Jucys–Murphy elements at `t = 1` are sums of transpositions. -/
theorem permAlgHom_jm {j : ℕ} (hj : j < d) :
    permAlgHom ℚ d (jm (1 : ℚˣ) d j) =
      ∑ i : Fin d with i.val < j, MonoidAlgebra.of ℚ (Perm (Fin d)) (swap i ⟨j, hj⟩) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < d - 1 := by omega
    have hs : permAlgHom ℚ d (genN (((1 : ℚˣ) : ℚ) - 1) ((1 : ℚˣ) : ℚ) d j) =
        MonoidAlgebra.of ℚ (Perm (Fin d)) (swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) := by
      rw [genN_of_lt _ _ hj', permAlgHom_T]
      rfl
    rw [jm_succ, map_smul, map_add, map_mul, map_mul, ih (by omega), hs]
    simp only [inv_one, Units.val_one, one_smul, mul_sum, sum_mul, ← map_mul]
    have hsplit : (univ.filter fun i : Fin d => i.val < j + 1) =
        insert ⟨j, by omega⟩ (univ.filter fun i : Fin d => i.val < j) := by
      ext i
      simp [Fin.ext_iff]
      omega
    rw [hsplit, sum_insert (by simp), add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := (mem_filter.1 hi).2
    have h1 : i ≠ ⟨j, by omega⟩ := fun h => by simp [h] at hi
    have h2 : i ≠ ⟨j + 1, hj⟩ := fun h => by simp [h] at hi
    rw [swap_mul_swap_mul_swap h1 h2, swap_comm]

/-- The sum of all transpositions is the sum of the Jucys–Murphy elements at `t = 1`. -/
theorem sum_transpositions :
    ∑ τ ∈ transpositions (Fin d), MonoidAlgebra.of ℚ (Perm (Fin d)) τ =
      permAlgHom ℚ d (∑ j : Fin d, jm (1 : ℚˣ) d j) := by
  rw [map_sum, sum_congr rfl fun (j : Fin d) _ => permAlgHom_jm j.isLt]
  simp only [Fin.eta]
  rw [sum_sigma']
  refine (sum_bij (fun p _ => swap p.2 p.1) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun τ hτ => ?_) fun _ _ => rfl).symm
  · have hp := (mem_filter.1 (mem_sigma.1 hp).2).2
    exact mem_transpositions.2 ⟨p.2, p.1, (Fin.lt_def.2 hp).ne, rfl⟩
  · have hp := Fin.lt_def.2 (mem_filter.1 (mem_sigma.1 hp).2).2
    have hq := Fin.lt_def.2 (mem_filter.1 (mem_sigma.1 hq).2).2
    obtain ⟨a, b⟩ := p
    obtain ⟨c, e⟩ := q
    have h1 := congrArg (fun τ : Perm (Fin d) => τ b) h
    simp only [swap_apply_left] at h1
    rw [swap_apply_def] at h1
    split_ifs at h1 with h2 h3
    · rw [h1, h2]
    · subst h1 h3
      exact absurd hp hq.asymm
    · exact absurd h1 hp.ne'
  · obtain ⟨x, y, hxy, rfl⟩ := mem_transpositions.1 hτ
    rcases hxy.lt_or_gt with h | h
    · exact ⟨⟨y, x⟩, by simpa using h, rfl⟩
    · exact ⟨⟨x, y⟩, by simpa using h, swap_comm _ _⟩

/-- At `t = 1` a quantum integer is the integer. -/
theorem qnum_unit_one (c : ℤ) : qnum (1 : ℚˣ) c = c := by
  rcases le_or_gt 0 c with h | h
  · lift c to ℕ using h
    simp [qnum_natCast]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = -k := ⟨(-c).toNat, by omega⟩
    simp [qnum_neg_natCast, zp]

/-- The sum of the Jucys–Murphy elements at `t = 1` acts on the tableaux of one shape by half the
framing number. -/
theorem seminormalRep_sum_jm :
    seminormalRep (admissible_one (k := ℚ)) d (∑ j : Fin d, jm (1 : ℚˣ) d j) =
      Matrix.diagonal fun U : YoungDiagram.Std d => (U.shape.kappa : ℚ) / 2 := by
  rw [map_sum, sum_congr rfl fun (j : Fin d) _ => seminormalRep_jm admissible_one j]
  ext U V
  rw [Matrix.sum_apply]
  rcases eq_or_ne U V with rfl | h
  · simp only [Matrix.diagonal_apply_eq, qnum_unit_one]
    rw [← two_mul_contentSum, Int.cast_mul, Int.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
      ← Int.cast_sum]
    exact congrArg _ (sum_image (f := fun c : ℕ × ℕ => ((c.2 : ℤ) - c.1))
      fun _ _ _ _ h => U.isStdSeq.1 h).symm
  · simp [Matrix.diagonal_apply_ne _ h]

/-- For a permutation `σ` there are numbers `χ Y` such that the power sums of the products of `σ`
with all words of `r` transpositions add up to `∑ χ Y (κ_Y / 2) ^ r s_Y`. -/
theorem exists_sum_cycleWeight_eq_aux (σ : Perm (Fin d)) :
    ∃ χ : YoungDiagram → ℚ, ∀ r, ∑ v ∈ words (transpositions (Fin d)) r,
        (σ * v.prod).cycleWeight (powerSum ℚ) =
      ∑ Y ∈ LMOV.diagramsOfSize d, (χ Y * ((Y.kappa : ℚ) / 2) ^ r) • schur ℚ Y := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w, (List.map (finSwap d) w).prod = σ := by
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure
      (show σ ∈ Submonoid.closure (Set.range (finSwap d)) by
        rw [closure_range_finSwap]; trivial)
    obtain ⟨w, rfl⟩ := (Set.range_list_map (finSwap d)).ge hl
    exact ⟨w, rfl⟩
  refine ⟨Matrix.blockTrace (seminormalRep (admissible_one (k := ℚ)) d (w.map (T _ _)).prod)
    YoungDiagram.Std.shape, fun r => ?_⟩
  have hrow : rowValue (cycleTraceFamily (K := ℚ) (powerSum ℚ)) admissible_one =
      fun j : ℕ => complete ℚ (j : ℤ) :=
    rowValue_cycleTraceFamily_eq_of_newton _ _ (complete_zero ℚ) (succ_mul_complete ℚ)
  have h := (isTraceFamily_cycleTraceFamily (K := ℚ) (powerSum ℚ)).apply_eq_sum_blockTrace
    admissible_one ((w.map (T _ _)).prod * (∑ j : Fin d, jm (1 : ℚˣ) d j) ^ r)
  rw [LMOV.Congruence.image_shape_eq_diagramsOfSize, hrow] at h
  refine Eq.trans ?_ (h.trans (sum_congr rfl fun Y _ => ?_))
  · set L := Finsupp.linearCombination ℚ (fun σ : Perm (Fin d) => σ.cycleWeight (powerSum ℚ)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap with hL
    have hof : ∀ π : Perm (Fin d), L (MonoidAlgebra.of ℚ _ π) = π.cycleWeight (powerSum ℚ) :=
      fun π => by simp [hL, MonoidAlgebra.coeff_single]
    show _ = L (permAlgHom ℚ d _)
    rw [map_mul, map_pow, ← sum_transpositions, sum_pow_eq_sum_words,
      map_list_prod, List.map_map,
      show permAlgHom ℚ d ∘ T _ _ = MonoidAlgebra.of ℚ _ ∘ finSwap d from
        funext (permAlgHom_T ℚ), ← List.map_map, ← map_list_prod, mul_sum, map_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← hof, map_mul, map_list_prod, map_list_prod]
  · rw [map_mul, map_pow, seminormalRep_sum_jm, Matrix.diagonal_pow]
    congr 1
    · rw [Matrix.blockTrace, Matrix.blockTrace, sum_mul]
      refine sum_congr rfl fun U hU => ?_
      rw [Matrix.mul_diagonal, ← (mem_filter.1 hU).2]
      rfl
    · exact (JacobiTrudi.map_schur (RingHom.id _) (complete_zero ℚ)
        (fun j => (complete_succ ℚ j).symm) Y le_rfl).symm

section General

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Renaming the points carries transpositions to transpositions. -/
theorem transpositions_map {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) :
    (transpositions α).map e.permCongr.toEmbedding = transpositions β := by
  ext τ
  simp only [mem_map_equiv, mem_transpositions]
  constructor
  · rintro ⟨x, y, h, hτ⟩
    refine ⟨e x, e y, e.injective.ne h, ?_⟩
    rw [← e.permCongr.apply_symm_apply τ, hτ]
    exact symm_trans_swap_trans x y e
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨e.symm x, e.symm y, e.symm.injective.ne h, symm_trans_swap_trans x y e.symm⟩

/-- **Products with transpositions and Schur functions**, for the permutations of any finite
set. -/
theorem exists_sum_cycleWeight_eq (σ : Perm α) :
    ∃ χ : YoungDiagram → ℚ, ∀ r, ∑ v ∈ words (transpositions α) r,
        (σ * v.prod).cycleWeight (powerSum ℚ) =
      ∑ Y ∈ LMOV.diagramsOfSize (Fintype.card α),
        (χ Y * ((Y.kappa : ℚ) / 2) ^ r) • schur ℚ Y := by
  let e := Fintype.equivFin α
  obtain ⟨χ, hχ⟩ := exists_sum_cycleWeight_eq_aux (e.permCongr σ)
  refine ⟨χ, fun r => ?_⟩
  rw [← hχ, ← transpositions_map e, sum_words_map]
  refine sum_congr rfl fun v _ => ?_
  have h : (v.map e.permCongr.toEmbedding).prod = e.permCongr v.prod :=
    (map_list_prod e.permCongrHom v).symm
  rw [h, ← Perm.cycleWeight_permCongr _ e]
  exact congrArg _ (map_mul e.permCongrHom σ v.prod)

/-- The number of words of `r` transpositions with product `σ`. -/
def factorizationCount (r : ℕ) (σ : Perm α) : ℕ :=
  #{v ∈ words (transpositions α) r | v.prod = σ}

omit [Fintype α] in
/-- A word of transpositions read backwards has the inverse product. -/
theorem prod_reverse_of_transpositions {v : List (Perm α)} (hv : ∀ τ ∈ v, τ.IsSwap) :
    v.reverse.prod = v.prod⁻¹ := by
  rw [List.prod_inv_reverse, List.map_congr_left (g := id) fun τ hτ => ?_, List.map_id]
  obtain ⟨x, y, -, rfl⟩ := hv τ hτ
  exact swap_inv x y

/-- There are as many words with the inverse product. -/
theorem factorizationCount_inv (r : ℕ) (σ : Perm α) :
    factorizationCount r σ⁻¹ = factorizationCount r σ := by
  refine card_bij (fun v _ => v.reverse) (fun v hv => ?_)
    (fun v _ w _ h => List.reverse_injective h)
    fun v hv => ⟨v.reverse, ?_, v.reverse_reverse⟩ <;>
  · rw [mem_filter, mem_words] at hv ⊢
    rw [prod_reverse_of_transpositions fun τ hτ => mem_transpositions.1 (hv.1.2 τ hτ), hv.2]
    simpa using hv.1

/-- **The formula of Frobenius for transpositions.** -/
theorem factorizationCount_eq {σ : Perm α} {χ : YoungDiagram → ℚ} {r : ℕ}
    (h : ∑ v ∈ words (transpositions α) r, (σ * v.prod).cycleWeight (powerSum ℚ) =
      ∑ Y ∈ LMOV.diagramsOfSize (Fintype.card α),
        (χ Y * ((Y.kappa : ℚ) / 2) ^ r) • schur ℚ Y) :
    (factorizationCount r σ : ℚ) = ∑ Y ∈ LMOV.diagramsOfSize (Fintype.card α),
      χ Y * ((Y.kappa : ℚ) / 2) ^ r *
      specializePowerSum (fun k => if k = 1 then (1 : ℚ) else 0) (schur ℚ Y) := by
  have h := congrArg (specializePowerSum fun k => if k = 1 then (1 : ℚ) else 0) h
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [← h, ← factorizationCount_inv, factorizationCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Checks.SymmetricCharacter.cycleWeight_eq_prod_parts, map_multiset_prod, Multiset.map_map]
  have hp : ∀ k, 0 < k → (specializePowerSum (fun k => if k = 1 then (1 : ℚ) else 0) ∘ powerSum ℚ)
      k = if k = 1 then 1 else 0 := fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact specializePowerSum_apply_powerSum _ k
  rw [Multiset.map_congr rfl fun k hk => hp k ((σ * v.prod).partition.parts_pos hk)]
  split_ifs with hv
  · rw [hv, mul_inv_cancel, Perm.parts_partition]
    simp
  · have hne : σ * v.prod ≠ 1 := fun h => hv (eq_inv_of_mul_eq_one_right h)
    obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero (mt Perm.cycleType_eq_zero.1 hne)
    rw [Nat.cast_zero, eq_comm]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨k, ?_, if_neg ?_⟩)
    · exact Perm.parts_partition (σ := σ * v.prod) ▸ Multiset.mem_add.2 (Or.inl hk)
    · exact (lt_of_lt_of_le one_lt_two (Perm.two_le_of_mem_cycleType hk)).ne'

end General

end GromovWitten

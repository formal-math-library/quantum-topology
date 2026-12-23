/-
The sequences of a Khovanov–Lauda–Rouquier algebra as words of a weight.
-/
import Canon.Lemmas.KLR.Independence
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Places
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Words

/-!
# Sequences as words

A sequence of `ν` is a word of the weight `i ↦ ν.count i`, and the variables of that weight are
placed at the strands, the levels of a vertex in increasing order.  An exchange of neighbouring
strands of different colours only exchanges two places.  The roots of a word and the degree of its
entry product are read off the pairs of variables standing against the orientation.

* `KLRAlgebra.seqWord`: the word of a sequence.
* `KLRAlgebra.seqPlace`: the strand of a variable.
* `KLRAlgebra.seqPlace_swap`: the strands after an exchange of different colours.
* `KLRAlgebra.entryRoots_seqWord`, `KLRAlgebra.natDegree_entryProduct_seqWord`.
-/

open QuantumGroup QuantumGroup.PositivityRoute

noncomputable section

namespace KLRAlgebra

variable {I : Type} [Fintype I] [LinearOrder I] {ν : Multiset I}

/-- The weight of a multiset. -/
abbrev seqWeight (ν : Multiset I) : I → ℕ := fun x => ν.count x

/-- The word of a sequence. -/
def seqWord (i : Seq ν) : Word (seqWeight ν) :=
  ⟨List.ofFn i.1, fun x => by
    rw [← Multiset.coe_count, ← Fin.univ_val_map, i.2]⟩

omit [Fintype I] [LinearOrder I] in
/-- A sequence is determined by its entries. -/
theorem seq_ext' {i j : Seq ν} (h : ∀ a, i a = j a) : i = j := Subtype.ext (funext h)

omit [LinearOrder I] in
/-- The levels of all vertices together are the strands. -/
theorem sum_seqWeight [DecidableEq I] (ν : Multiset I) :
    ∑ x : I, ν.count x = Multiset.card ν := by
  rw [← Multiset.toFinset_sum_count_eq]
  exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
    Multiset.count_eq_zero.2 fun h => hx (Multiset.mem_toFinset.2 h)).symm

/-- The strands of the variables in a sequence. -/
def seqPlace (i : Seq ν) : Var (seqWeight ν) ≃ Fin (Multiset.card ν) :=
  (Equiv.ofBijective _ (place_bijective (seqWord i))).trans (finCongr (sum_seqWeight ν))

/-- The strand of a variable has its colour. -/
theorem seq_seqPlace (i : Seq ν) (x : Var (seqWeight ν)) : i (seqPlace i x) = x.1 := by
  have h := letter_place (seqWord i) x
  rw [letter] at h
  exact (List.getElem_ofFn _).symm.trans h

/-- The strands of the levels of a vertex increase. -/
theorem seqPlace_lt_seqPlace (i : Seq ν) {c : I} {r r' : Fin (seqWeight ν c)} (h : r < r') :
    seqPlace i ⟨c, r⟩ < seqPlace i ⟨c, r'⟩ :=
  place_lt_place (seqWord i) h

/-- The order of strands is the order of the places. -/
theorem seqPlace_lt_iff (i : Seq ν) (x y : Var (seqWeight ν)) :
    seqPlace i x < seqPlace i y ↔ place (seqWord i) x < place (seqWord i) y :=
  Iff.rfl

/-- Strands of the right colours, increasing on every vertex, are the strands of the variables. -/
theorem eq_seqPlace (i : Seq ν) (f : Var (seqWeight ν) → Fin (Multiset.card ν))
    (hcol : ∀ x, i (f x) = x.1)
    (hmono : ∀ (c : I) (r r' : Fin (seqWeight ν c)), r < r' → f ⟨c, r⟩ < f ⟨c, r'⟩) :
    f = seqPlace i := by
  funext ⟨c, r⟩
  have h : ((Finset.univ.filter fun a => i a = c) : Finset _).card = seqWeight ν c :=
    Seq.card_filter_eq_count i c
  have hf := Finset.orderEmbOfFin_unique h (f := fun r => f ⟨c, r⟩)
    (fun r => by simp [hcol]) (fun r r' => hmono c r r')
  have hp := Finset.orderEmbOfFin_unique h (f := fun r => seqPlace i ⟨c, r⟩)
    (fun r => by simp [seq_seqPlace]) (fun r r' h => seqPlace_lt_seqPlace i h)
  exact congrFun (hf.trans hp.symm) r

/-- The variable at the left strand of a pair of neighbours. -/
def loVar (a : Fin (Multiset.card ν - 1)) (i : Seq ν) : Var (seqWeight ν) :=
  (seqPlace i).symm (lo a)

/-- The variable at the right strand of a pair of neighbours. -/
def hiVar (a : Fin (Multiset.card ν - 1)) (i : Seq ν) : Var (seqWeight ν) :=
  (seqPlace i).symm (hi a)

/-- The colours of the variables at two neighbouring strands. -/
theorem loVar_fst (a : Fin (Multiset.card ν - 1)) (i : Seq ν) : (loVar a i).1 = i (lo a) := by
  rw [← seq_seqPlace i, loVar, Equiv.apply_symm_apply]

/-- The colours of the variables at two neighbouring strands. -/
theorem hiVar_fst (a : Fin (Multiset.card ν - 1)) (i : Seq ν) : (hiVar a i).1 = i (hi a) := by
  rw [← seq_seqPlace i, hiVar, Equiv.apply_symm_apply]

/-- An exchange of neighbours of different colours exchanges two strands. -/
theorem seqPlace_swap {a : Fin (Multiset.card ν - 1)} {i : Seq ν} (h : i (lo a) ≠ i (hi a)) :
    seqPlace (i.swap a) = (seqPlace i).trans (Equiv.swap (lo a) (hi a)) := by
  refine DFunLike.coe_injective (eq_seqPlace _ _ (fun x => ?_) fun c r r' hr => ?_).symm
  · rw [Seq.swap_eq_comp]
    change i ((Equiv.swap (lo a) (hi a)) (Equiv.swap (lo a) (hi a) (seqPlace i x))) = x.1
    rw [Equiv.swap_apply_self, seq_seqPlace]
  · have hlt := seqPlace_lt_seqPlace i hr
    have hc := seq_seqPlace i ⟨c, r⟩
    have hc' := seq_seqPlace i ⟨c, r'⟩
    have hne : ¬(seqPlace i ⟨c, r⟩ = lo a ∧ seqPlace i ⟨c, r'⟩ = hi a) := fun e =>
      h (by rw [← e.1, ← e.2]; exact hc.trans hc'.symm)
    simp only [Equiv.trans_apply, Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, lo_val, hi_val] at * <;> omega

/-- The pairs of variables standing against the orientation in a sequence. -/
def crossedPairs (i : Seq ν) : Finset (Var (seqWeight ν) × Var (seqWeight ν)) :=
  Finset.univ.filter fun z => seqPlace i z.2 < seqPlace i z.1

variable (C : CartanDatum I)

/-- The entry product of a sequence over its crossed pairs. -/
theorem entryProduct_seqWord (i : Seq ν) (t : Polynomial (Pol (seqWeight ν))) :
    entryProduct C (seqWeight ν) (seqWord i) t = ∏ z ∈ crossedPairs i,
      (t + Polynomial.C (MvPolynomial.X z.2 - MvPolynomial.X z.1)) ^ arrows C z.1.1 z.2.1 := by
  rw [crossedPairs, Finset.prod_filter, entryProduct, ← Finset.univ_product_univ,
    Finset.prod_product, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [← Finset.prod_pow, Fintype.prod_sigma]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun y _ =>
    Finset.prod_congr rfl fun s _ => ?_
  by_cases h : (s : ℕ) < stair (seqWord i).1 x y r
  · rw [if_pos h, if_pos ((seqPlace_lt_iff i _ _).2 ((lt_stair_iff (seqWord i) x y r s).1 h))]
  · rw [if_neg h, one_pow,
      if_neg fun h' => h ((lt_stair_iff (seqWord i) x y r s).2 ((seqPlace_lt_iff i _ _).1 h'))]

/-- The roots of a sequence over its crossed pairs. -/
theorem entryRoots_seqWord (i : Seq ν) :
    entryRoots C (seqWeight ν) (seqWord i) = ∏ z ∈ crossedPairs i,
      (MvPolynomial.X z.2 - MvPolynomial.X z.1) ^ arrows C z.1.1 z.2.1 := by
  rw [entryRoots, entryProduct_seqWord, ← Polynomial.constantCoeff_apply, map_prod]
  simp [Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero]

/-- The degree of the entry product of a sequence counts its crossed pairs. -/
theorem natDegree_entryProduct_seqWord (i : Seq ν) :
    (entryProduct C (seqWeight ν) (seqWord i) Polynomial.X).natDegree =
      ∑ z ∈ crossedPairs i, arrows C z.1.1 z.2.1 := by
  rw [entryProduct_seqWord, Polynomial.natDegree_prod_of_monic]
  · exact Finset.sum_congr rfl fun z _ => by
      rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  · exact fun z _ => (Polynomial.monic_X_add_C _).pow _

/-- The crossed pairs after an exchange of different colours: only the pair at the exchanged
strands changes. -/
theorem crossedPairs_swap {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) :
    ∃ S, (hiVar a i, loVar a i) ∉ S ∧ (loVar a i, hiVar a i) ∉ S ∧
      crossedPairs i = insert (hiVar a i, loVar a i) S ∧
      crossedPairs (i.swap a) = insert (loVar a i, hiVar a i) S := by
  refine ⟨(crossedPairs i).erase (hiVar a i, loVar a i), Finset.notMem_erase _ _, ?_, ?_, ?_⟩
  · refine fun hm => (?_ : ¬seqPlace i (hiVar a i) < seqPlace i (loVar a i))
      (Finset.mem_filter.1 (Finset.mem_of_mem_erase hm)).2
    rw [loVar, hiVar, Equiv.apply_symm_apply, Equiv.apply_symm_apply, not_lt, Fin.le_def,
      lo_val, hi_val]
    omega
  · refine (Finset.insert_erase (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)).symm
    rw [loVar, hiVar, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.lt_def, lo_val,
      hi_val]
    omega
  · ext ⟨x, y⟩
    simp only [crossedPairs, seqPlace_swap h, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.trans_apply, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, loVar, hiVar,
      Equiv.eq_symm_apply, ne_eq, Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, lo_val, hi_val] at * <;> omega

end KLRAlgebra

end

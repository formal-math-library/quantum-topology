/-
The coefficients of the Knizhnik–Zamolodchikov associator in the two parts of the library.
-/
import Canon.Lemmas.KZ.WordCoeff
import Canon.Other.Proofs.FiniteType.Associator.KZ
import Canon.Published2.KZAssociator

/-!
# The formula of Le and Murakami for the associator

The proofs write words in `A` and `B` as lists and spell out the regularisation of a word as a sum
over the sets of letters that are moved to its ends; the official notions use the free monoid and
the substitution of `A - α` and `B - β`.  The convergent words, the exponents of their multiple zeta
values, the coefficients of the regularisation and those of the associator agree.

## Main results

* `Published2.Links.KZAssociator.isConvergent_iff`, `Published2.Links.KZAssociator.zetaArgs_eq`,
  `Published2.Links.KZAssociator.regularisedCoeff_eq` and `Published2.Links.KZAssociator.coeff_eq`:
  the four notions agree for all words.
* `Published2.Links.KZAssociator.multipleZeta_eq`: so do the multiple zeta values.
-/

namespace Published2.Links.KZAssociator

open Published2.KZAssociator FreeAlgebra TensorProduct

/-- **The convergent words agree**: a word does not begin with `B` and does not end in `A` exactly
when it is empty or begins with `A` and ends in `B`. -/
theorem isConvergent_iff (w : List (Fin 2)) :
    Canon.FiniteType.KZ.IsConvergent w ↔ IsConvergent (FreeMonoid.ofList w) := by
  have key : IsConvergent (FreeMonoid.ofList w) ↔ w = [] ∨ ∃ u, w = 0 :: (u ++ [1]) := Iff.rfl
  have hc : ∀ c : Fin 2, (¬c = 1 ↔ c = 0) ∧ (¬c = 0 ↔ c = 1) := by decide
  rw [key, Canon.FiniteType.KZ.IsConvergent]
  rcases w with _ | ⟨c, t⟩
  · simp
  rcases List.eq_nil_or_concat t with rfl | ⟨s, d, rfl⟩
  · fin_cases c <;> simp
  · rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat]
    simp [hc]

/-- The exponents read off from a word behind `k` letters `A` are those of the blocks between the
letters `B`. -/
theorem zetaArgsAux_eq (k : ℕ) (w : List (Fin 2)) :
    Canon.FiniteType.KZ.zetaArgsAux k w =
      ((List.replicate k (0 : Fin 2) ++ w).splitOn 1).dropLast.map fun u => u.length + 1 := by
  have hk : ∀ k, (1 : Fin 2) ∉ List.replicate k (0 : Fin 2) := by simp
  induction w generalizing k with
  | nil =>
    rw [List.append_nil, List.splitOn_eq_singleton (hk k)]
    rfl
  | cons c w ih =>
    rw [Canon.FiniteType.KZ.zetaArgsAux]
    split_ifs with h
    · subst h
      rw [ih, List.replicate_succ', List.append_assoc]
      rfl
    · obtain rfl : c = 1 := by omega
      rw [ih, List.splitOn_append_cons_self_of_not_mem (hk k),
        List.dropLast_cons_of_ne_nil (List.splitOn_ne_nil _ _), List.map_cons,
        List.length_replicate]
      rfl

/-- **The exponents of the multiple zeta value of a word agree.** -/
theorem zetaArgs_eq (w : List (Fin 2)) :
    Canon.FiniteType.KZ.zetaArgs w = zetaIndex (FreeMonoid.ofList w) :=
  congrArg List.reverse (zetaArgsAux_eq 0 w)

/-- **The multiple zeta values agree.** -/
theorem multipleZeta_eq (a : List ℕ) : Canon.FiniteType.multipleZeta a = _root_.multipleZeta a := by
  let e : (Fin a.length ↪o ℕ+) ≃ Canon.FiniteType.IncreasingTuple a.length :=
    { toFun := fun f => ⟨f, f.strictMono⟩
      invFun := fun f => OrderEmbedding.ofStrictMono f.1 f.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.tsum_eq _).symm

/-- A word as a basis element of the free algebra is the product of its letters. -/
theorem basis_ofList (w : List (Fin 2)) :
    basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList w) = (w.map (ι ℂ)).prod := by
  rw [basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]

/-- The substitution in a letter: minus its variable plus the letter. -/
theorem substitute_ι (c : Fin 2) :
    substitute (ι ℂ c) = 1 ⊗ₜ (-MvPolynomial.X c) + ι ℂ c ⊗ₜ 1 := by
  rw [substitute, lift_ι_apply, tmul_neg, neg_add_eq_sub]

/-- The number of singles at `c` in a list of indices is the number of the letters `c`. -/
theorem sum_map_single (w : List (Fin 2)) (c : Fin 2) (l : List (Fin w.length)) :
    (l.map fun i => Finsupp.single w[i.1] 1).sum c = (l.filter (w[·.1] = c)).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases h : w[i.1] = c
    · rw [if_pos h, List.filter_cons_of_pos (by simpa using h), List.length_cons, add_comm]
    · rw [if_neg h, List.filter_cons_of_neg (by simpa using h), zero_add]

/-- The product along a list of positions of a word in which the letters at the positions in `S` are
replaced by minus their variables. -/
theorem prod_map_ite (w : List (Fin 2)) (S : Finset (Fin w.length)) (l : List (Fin w.length)) :
    (l.map fun i => if i ∈ S then (1 : FreeAlgebra ℂ (Fin 2)) ⊗ₜ[ℂ] (-MvPolynomial.X w[i.1]) else
      ι ℂ w[i.1] ⊗ₜ[ℂ] (1 : MvPolynomial (Fin 2) ℂ)).prod =
      ((-1 : ℂ) ^ (l.filter (· ∈ S)).length • ((l.filter (· ∉ S)).map fun i => ι ℂ w[i.1]).prod) ⊗ₜ
        MvPolynomial.monomial ((l.filter (· ∈ S)).map fun i => Finsupp.single w[i.1] 1).sum 1 := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : i ∈ S
    · rw [if_pos h, List.filter_cons_of_pos (by simpa using h),
        List.filter_cons_of_neg (by simpa using h), Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        neg_mul, tmul_neg, ← neg_tmul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        List.map_cons, List.sum_cons, List.length_cons, pow_succ, mul_neg_one, neg_smul]
    · rw [if_neg h, List.filter_cons_of_neg (by simpa using h),
        List.filter_cons_of_pos (by simpa using h), Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        List.map_cons, List.prod_cons, mul_smul_comm]

/-- The regularisation of a word is the sum over all sets of positions of the words in which the
letters at these positions are moved to the ends, with signs. -/
theorem collect_substitute_word (w : List (Fin 2)) :
    collect (substitute (w.map (ι ℂ)).prod) =
      ∑ S : Finset (Fin w.length), (-1 : ℂ) ^ S.card •
        basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList (Canon.FiniteType.KZ.moveOut w S)) := by
  classical
  let m : Fin w.length → FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ :=
    fun i => 1 ⊗ₜ (-MvPolynomial.X w[i.1])
  let m' : Fin w.length → FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ :=
    fun i => ι ℂ w[i.1] ⊗ₜ 1
  have h1 : substitute (w.map (ι ℂ)).prod = (List.ofFn (m + m')).prod := by
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.ext_getElem (by simp) fun i h _ => ?_)
    rw [List.getElem_map, List.getElem_ofFn]
    exact substitute_ι _
  have h2 := MultilinearMap.map_add_univ (MultilinearMap.mkPiAlgebraFin ℂ w.length
    (FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ)) m m'
  rw [MultilinearMap.mkPiAlgebraFin_apply] at h2
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hc : ∀ p : Fin w.length → Prop, [DecidablePred p] →
      ((List.finRange w.length).filter p).length = (Finset.univ.filter p).card := fun p _ => rfl
  have hS : ∀ c : Fin 2, (((List.finRange w.length).filter (· ∈ S)).map fun i =>
      Finsupp.single w[i.1] 1).sum c = {i ∈ S | w[i.1] = c}.card := fun c => by
    rw [sum_map_single, List.filter_filter]
    simp only [← Bool.decide_and, hc]
    exact congrArg Finset.card (Finset.ext fun i => by simp [and_comm])
  rw [MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map]
  refine (congrArg collect (prod_map_ite w S (List.finRange w.length))).trans ?_
  rw [collect_tmul_monomial, basis_ofList, Canon.FiniteType.KZ.moveOut, hS, hS, List.map_append,
    List.map_append, List.prod_append, List.prod_append, List.map_replicate, List.map_replicate,
    List.prod_replicate, List.prod_replicate, List.map_map, smul_mul_assoc, mul_smul_comm,
    mul_assoc, hc, Finset.filter_univ_mem]
  rfl

/-- A word as a formal power series has one term, in the degree of its length. -/
theorem component_prod_gen (w : List (Fin 2)) (d : ℕ) :
    GradedCompletion.component (gradedPart ℂ (Fin 2)) d (w.map _root_.KZ.gen).prod =
      if w.length = d then (w.map (ι ℂ)).prod else 0 := by
  induction w generalizing d with
  | nil => exact (GradedCompletion.component_one _).trans (if_congr eq_comm rfl rfl)
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, _root_.KZ.gen]
    cases d with
    | zero =>
      rw [GradedCompletion.component_zero_mul, GradedCompletion.component_ofHomogeneous,
        if_neg zero_ne_one, zero_mul, if_neg (by simp)]
    | succ d =>
      rw [_root_.KZAssociator.component_ofHomogeneous_one_mul, ih, mul_ite, mul_zero]
      exact if_congr Nat.succ_inj.symm rfl rfl

/-- **The coefficients of the regularisation of a word agree.** -/
theorem regularisedCoeff_eq (w v : List (Fin 2)) :
    (Canon.FiniteType.KZ.regularisedCoeff w v : ℂ) =
      regularisedCoeff (FreeMonoid.ofList w) (FreeMonoid.ofList v) := by
  classical
  have hw : (w.map (ι ℂ)).prod ∈ gradedPart ℂ (Fin 2) w.length :=
    basis_ofList w ▸ basisFreeMonoid_mem_gradedPart (K := ℂ) (FreeMonoid.ofList w)
  have hv : GradedCompletion.component (gradedPart ℂ (Fin 2)) v.length
      (regularise (FreeMonoid.lift _root_.KZ.gen (FreeMonoid.ofList w))) =
      if w.length = v.length then collect (substitute (w.map (ι ℂ)).prod) else 0 := by
    refine (GradedCompletion.component_mapL _ _ _ _).trans ?_
    rw [FreeMonoid.lift_apply, FreeMonoid.toList_ofList, component_prod_gen]
    split_ifs
    · rfl
    · exact map_zero _
  have h : regularisedCoeff (FreeMonoid.ofList w) (FreeMonoid.ofList v) =
      (basisFreeMonoid ℂ (Fin 2)).repr (collect (substitute (w.map (ι ℂ)).prod))
        (FreeMonoid.ofList v) := by
    refine (congrArg (fun a => (basisFreeMonoid ℂ (Fin 2)).repr a _) hv).trans ?_
    split_ifs with hl
    · rfl
    · rw [map_zero]
      exact (repr_eq_zero_of_mem_gradedPart (collect_substitute_mem _ _ hw) (Ne.symm hl)).symm
  rw [h, collect_substitute_word, map_sum, Finsupp.finsetSum_apply,
    Canon.FiniteType.KZ.regularisedCoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  push_cast
  exact if_congr FreeMonoid.ofList.apply_eq_iff_eq.symm rfl rfl

/-- **The coefficients of the Knizhnik–Zamolodchikov associator agree.** -/
theorem coeff_eq (v : List (Fin 2)) :
    Canon.FiniteType.KZ.coeff v = coeff (FreeMonoid.ofList v) := by
  classical
  rw [coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [regularisedCoeff_eq, zetaArgs_eq, multipleZeta_eq]
  exact if_congr (isConvergent_iff _) rfl rfl

end Published2.Links.KZAssociator

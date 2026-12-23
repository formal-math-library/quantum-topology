import Canon.Lemmas.Crystal.LowestMonomials
import Canon.Lemmas.FloerLinks.Webster.DividedDecomposition
import Canon.Lemmas.FloerLinks.Webster.ExtremalNorm
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.QuantumGroup.StandardVector
import Canon.Lemmas.QuantumGroup.TensorLatticeForm

/-!
# The standard vectors of the box of a cap

For two red strands a triple with every black strand between them has the standard vector
`F v ⊗ v'` of a monomial, and a triple with one black strand `i` more on the right applies `F_i`
to it. In the block of the box every monomial of the first kind is a multiple of the lowest
weight vector, and the monomials of the second kind with the same last letter are proportional
to one of them, for which the twisted Shapovalov form with the first kind is computed.

## Main definitions

* `FloerLinks.Webster.monomialVector`, `FloerLinks.Webster.tensorVector`
* `FloerLinks.Webster.divFactorial`, `FloerLinks.Webster.dividedShift`

## Main results

* `FloerLinks.Webster.monomialVector_extremalSequence`
* `FloerLinks.Webster.monomialVector_mem_span_opE`
* `FloerLinks.Webster.quasiRBar_tensorVector`
-/

noncomputable section

open scoped TensorProduct RatFunc
open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm
open KLR KLR.CupCap

namespace FloerLinks.Webster

variable {I : Type*} (C : CartanDatum I)

/-- The unit `q_i = X ^ d_i`. -/
abbrev qVar (i : I) : (RatFunc ℚ)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i

/-- The product of the quantum factorials of the exponents of a divided-power sequence. -/
def divFactorial (L : List (I × ℕ)) : RatFunc ℚ :=
  (L.map fun p => qFactorial (qVar C p.1) p.2).prod

/-- The sum of the `d_i a (a - 1) / 2` over the entries `i^(a)`. -/
def dividedShift (L : List (I × ℕ)) : ℕ :=
  (L.map fun p => C.d p.1 * p.2.choose 2).sum

/-- The product of the quantum factorials is not zero. -/
theorem divFactorial_ne_zero (L : List (I × ℕ)) : divFactorial C L ≠ 0 :=
  List.prod_ne_zero fun h => by
    obtain ⟨p, -, hp⟩ := List.mem_map.1 h
    exact qFactorial_X_pow_ne_zero (C.d_pos p.1) p.2 hp

/-- The product of the quantum factorials is fixed by the bar involution. -/
theorem ratFuncBar_divFactorial (L : List (I × ℕ)) :
    ratFuncBar (divFactorial C L) = divFactorial C L := by
  induction L with
  | nil => exact map_one _
  | cons p L ih =>
    simp only [divFactorial, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, ih, LusztigAlgebraB.ratFuncBar_qFactorial]

variable (n : I → ℕ)

/-- The vector got from `v_λ` by applying the `F` of the letters of a list, the first one first. -/
def monomialVector (L : List I) : IntegrableModule.RootForm C n :=
  L.foldl (fun x i => opF C n i x) (vector C n)

/-- The monomial vector is the product of the operators of the reversed list. -/
theorem monomialVector_eq_prod (L : List I) :
    monomialVector C n L = (L.reverse.map (opF C n)).prod (vector C n) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L i ih =>
    rw [monomialVector, List.foldl_append]
    show opF C n i (monomialVector C n L) = _
    rw [ih]
    simp [Module.End.mul_apply]

/-- The last letter acts last. -/
theorem monomialVector_concat (L : List I) (i : I) :
    monomialVector C n (L ++ [i]) = opF C n i (monomialVector C n L) :=
  List.foldl_append ..

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- Lists with the same letters have the same weight. -/
theorem weight_eq_of_perm {L L' : List I} (h : L.Perm L') :
    LusztigFree.weight L = LusztigFree.weight L' :=
  (h.map _).sum_eq

omit [Fintype I] [DecidableEq I] in
/-- The letters of a juxtaposition. -/
theorem letters_append (L L' : List (I × ℕ)) : letters (L ++ L') = letters L ++ letters L' :=
  List.flatMap_append ..

omit [Fintype I] [DecidableEq I] in
/-- The letters of a divided-power sequence are its content. -/
theorem coe_letters (L : List (I × ℕ)) :
    ((letters L : List I) : Multiset I) = KLRAlgebra.divContent L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show ((List.replicate p.2 p.1 ++ letters L : List I) : Multiset I) =
      p.2 • ({p.1} : Multiset I) + KLRAlgebra.divContent L
    rw [← ih, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.nsmul_singleton]

omit [Fintype I] [DecidableEq I] in
/-- The weight of a longer word, read from a shorter one. -/
theorem extremalWeight_append (u v : List I) :
    extremalWeight C n (v ++ u) = v.foldr C.simpleReflection (extremalWeight C n u) := by
  rw [extremalWeight_eq_foldr, List.foldr_append, ← extremalWeight_eq_foldr]

omit [Fintype I] [DecidableEq I] in
/-- The monomial of an extremal sequence is the product of the factorials times the extremal
vector. -/
theorem monomialVector_extremalSequence (u v : List I) :
    (letters (extremalSequence C v (extremalWeight C n u))).foldl (fun x i => opF C n i x)
        (extremalVector C n u) =
      divFactorial C (extremalSequence C v (extremalWeight C n u)) •
        extremalVector C n (v.reverse ++ u) := by
  induction v generalizing u with
  | nil => simp [extremalSequence, letters, divFactorial]
  | cons i v ih =>
    have hstep : (List.replicate (extremalWeight C n u i).toNat i).foldl (fun x j => opF C n j x)
        (extremalVector C n u) =
        qFactorial (qVar C i) (extremalWeight C n u i).toNat • extremalVector C n (i :: u) := by
      have hfold : ∀ (a : ℕ) (x : IntegrableModule.RootForm C n),
          (List.replicate a i).foldl (fun x j => opF C n j x) x = (opF C n i ^ a) x := by
        intro a
        induction a with
        | zero => intro x; rfl
        | succ a ih => intro x; rw [List.replicate_succ, List.foldl_cons, ih, pow_succ,
            Module.End.mul_apply]
      rw [hfold]
      conv_rhs => rw [show extremalVector C n (i :: u) =
        dividedPowerB (qVar C i) (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ)
          RatFunc.X_ne_zero) (RootDatum.rootLattice C) i) (extremalWeight C n u i).toNat •
            extremalVector C n u from rfl, dividedPower_F_smul, dividedPower_eq_inv_smul,
        LinearMap.smul_apply, smul_inv_smul₀ (qFactorial_X_pow_ne_zero (C.d_pos i) _)]
    have hlin : ∀ (L : List I) (a : RatFunc ℚ) (x : IntegrableModule.RootForm C n),
        L.foldl (fun x j => opF C n j x) (a • x) = a • L.foldl (fun x j => opF C n j x) x := by
      intro L a
      induction L with
      | nil => intro x; rfl
      | cons j L ih => intro x; rw [List.foldl_cons, List.foldl_cons, map_smul, ih]
    have hw : C.simpleReflection i (extremalWeight C n u) = extremalWeight C n (i :: u) :=
      (extremalWeight_append C n u [i]).symm
    show (List.replicate (extremalWeight C n u i).toNat i ++
      letters (extremalSequence C v (C.simpleReflection i (extremalWeight C n u)))).foldl _ _ = _
    rw [List.foldl_append, hstep, hlin, hw, ih, smul_smul, List.reverse_cons, List.append_assoc]
    show _ = divFactorial C ((i, (extremalWeight C n u i).toNat) ::
      extremalSequence C v (C.simpleReflection i (extremalWeight C n u))) • _
    rw [hw]
    rfl

omit [Fintype I] [DecidableEq I] in
/-- The monomial of the extremal sequence of a word. -/
theorem monomialVector_letters_extremalSequence (w : List I) :
    monomialVector C n (letters (extremalSequence C w fun j => (n j : ℤ))) =
      divFactorial C (extremalSequence C w fun j => (n j : ℤ)) •
        extremalVector C n w.reverse := by
  have h := monomialVector_extremalSequence C n [] w
  rw [List.append_nil] at h
  exact h

omit [Fintype I] [DecidableEq I] in
/-- The extremal vector has the weight of the letters of the extremal sequence. -/
theorem extremalVector_mem_weightSpace (w : List I) :
    extremalVector C n w.reverse ∈ weightSpace C n
      (LusztigFree.weight (letters (extremalSequence C w fun j => (n j : ℤ)))) := by
  have h := prod_map_opF_vector_mem_weightSpace C n
    (letters (extremalSequence C w fun j => (n j : ℤ))).reverse
  rw [← monomialVector_eq_prod, monomialVector_letters_extremalSequence,
    weight_eq_of_perm (List.reverse_perm _)] at h
  have := Submodule.smul_mem _ (divFactorial C (extremalSequence C w fun j => (n j : ℤ)))⁻¹ h
  rwa [inv_smul_smul₀ (divFactorial_ne_zero C _)] at this

/-- In the block of the box every monomial is a multiple of the lowest weight vector. -/
theorem exists_monomialVector_eq_smul (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {L : List I}
    (hL : (L : Multiset I) = content C w n) :
    ∃ r : RatFunc ℚ, monomialVector C n L = r • extremalVector C n w.reverse := by
  rw [FoamCat.Webster.content_eq_divContent, ← coe_letters] at hL
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (prod_map_opF_vector_mem_span C n hC (CartanDatum.IsLongestWord.reverse C hw)
      (extremalVector_mem_weightSpace C n w) (u := L.reverse)
      (weight_eq_of_perm ((List.reverse_perm L).trans (Multiset.coe_eq_coe.1 hL))))
  exact ⟨r, by rw [monomialVector_eq_prod, hr]⟩

/-- A monomial with one letter `i` less than the block is a multiple of `E_i` of the lowest
weight vector. -/
theorem monomialVector_mem_span_opE (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {L : List I} {i : I}
    (hL : ((L ++ [i] : List I) : Multiset I) = content C w n) :
    monomialVector C n L ∈
      Submodule.span (RatFunc ℚ) {opE C n i (extremalVector C n w.reverse)} := by
  classical
  rw [FoamCat.Webster.content_eq_divContent, ← coe_letters] at hL
  set ν := LusztigFree.weight (letters (extremalSequence C w fun j => (n j : ℤ))) with hν
  have hμν : LusztigFree.weight L.reverse + Finsupp.single i 1 = ν := by
    rw [hν, ← weight_eq_of_perm (Multiset.coe_eq_coe.1 hL),
      weight_eq_of_perm (List.reverse_perm L)]
    simp [LusztigFree.weight]
  set μ := LusztigFree.weight L.reverse
  let c : (I →₀ ℕ) → RatFunc ℚ := fun μ' => if μ' = μ then 1 else 0
  have h0 : diag C n c (monomialVector C n L) = monomialVector C n L := by
    rw [monomialVector_eq_prod, diag_of_mem C n c (prod_map_opF_vector_mem_weightSpace C n _)]
    simp [c, μ]
  rw [← h0, monomialVector_eq_prod]
  refine (Submodule.span_le.2 ?_ : _ ≤
      (Submodule.span (RatFunc ℚ) {opE C n i (extremalVector C n w.reverse)}).comap (diag C n c))
    (prod_map_opF_vector_mem_span_prod_map_opE C n hC (CartanDatum.IsLongestWord.reverse C hw) _)
  rintro _ ⟨l', rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap]
  rcases prod_map_opE_mem_weightSpace C n (extremalVector_mem_weightSpace C n w) l' with
    h | ⟨μ', hμ', h⟩
  · rw [h, map_zero]
    exact zero_mem _
  · rw [diag_of_mem C n c h]
    by_cases hc : μ' = μ
    · have h2 : LusztigFree.weight l' = Finsupp.single i 1 := by
        rw [hc, ← hν, ← hμν] at hμ'
        exact add_left_cancel hμ'
      obtain rfl : l' = [i] := by
        rcases l' with _ | ⟨a, l⟩
        · have := DFunLike.congr_fun h2 i
          simp [LusztigFree.weight] at this
        · rcases l with _ | ⟨b, l⟩
          · simp only [LusztigFree.weight, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero] at h2
            rw [Finsupp.single_left_inj one_ne_zero] at h2
            rw [h2]
          · have := congrArg (fun f : I →₀ ℕ => f.sum fun _ e => e) h2
            simp [LusztigFree.weight, Finsupp.sum_add_index', Finsupp.sum_single_index] at this
      simp only [c, if_pos hc, one_smul, List.map_singleton, List.prod_singleton]
      exact Submodule.mem_span_singleton_self _
    · simp [c, hc]

section Tensor

variable (lam : Fin 2 → I → ℕ)

/-- The vector `x ⊗ v'`. -/
def tensorVector : IntegrableModule.RootForm C (lam 0) →ₗ[RatFunc ℚ]
    ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m) :=
  (PiTensorProduct.tprod (RatFunc ℚ)).toLinearMap (fun m => vector C (lam m)) 0

omit [Fintype I] [DecidableEq I] in
/-- The vector `x ⊗ v'` as a pure tensor. -/
theorem tensorVector_apply (x : IntegrableModule.RootForm C (lam 0)) :
    tensorVector C lam x =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0 x) :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Lowering the first factor alone. -/
theorem lowerGen_one_tensorVector (i : I) (x : IntegrableModule.RootForm C (lam 0)) :
    lowerGen C lam 1 i (tensorVector C lam x) = tensorVector C lam (opF C (lam 0) i x) := by
  rw [tensorVector_apply, lowerGen_tprod, Finset.sum_filter, Fin.sum_univ_two, tensorVector_apply]
  simp only [Fin.val_zero, Fin.val_one, zero_lt_one, if_true, lt_irrefl, if_false, add_zero]
  congr 1
  funext m
  fin_cases m <;> simp

omit [Fintype I] [DecidableEq I] in
/-- Lowering both factors. -/
theorem lowerGen_two_tensorVector (i : I) (x : IntegrableModule.RootForm C (lam 0)) :
    lowerGen C lam 2 i (tensorVector C lam x) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
          tensorVector C lam (opF C (lam 0) i x) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update
          (Function.update (fun m => vector C (lam m)) 0 x) 1
            (opF C (lam 1) i (vector C (lam 1)))) := by
  rw [tensorVector_apply, lowerGen_tprod, Finset.sum_filter, Fin.sum_univ_two, tensorVector_apply]
  simp only [Fin.val_zero, Fin.val_one, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true]
  congr 1
  · have : (fun m' : Fin 2 => if m' < 0 then Function.update (fun m => vector C (lam m)) 0 x m'
        else if m' = 0 then opF C (lam m') i (Function.update (fun m => vector C (lam m)) 0 x m')
        else if m'.val < 2 then opKInv C (lam m') i
          (Function.update (fun m => vector C (lam m)) 0 x m')
        else Function.update (fun m => vector C (lam m)) 0 x m') =
      Function.update (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i x)) 1
        (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ • vector C (lam 1)) := by
      funext m
      fin_cases m <;> simp [opKInv_vector]
    rw [this, MultilinearMap.map_update_smul]
    congr 2
    funext m
    fin_cases m <;> simp
  · congr 1
    funext m
    fin_cases m <;> simp

omit [Fintype I] [DecidableEq I] in
/-- The fold of black strands that all lie between the red strands. -/
theorem standardFold_between (m : ℕ) (i : Fin m → I) (κ : Fin 2 → ℕ) (h0 : κ 0 = 0)
    (h1 : m ≤ κ 1) :
    standardFold C lam m i κ = tensorVector C lam (monomialVector C (lam 0) (List.ofFn i)) := by
  induction m with
  | zero =>
    rw [standardFold_zero, List.ofFn_zero, tensorVector_apply]
    congr 1
    exact (Function.update_eq_self _ _).symm
  | succ m ih =>
    have hc : Finset.card {a : Fin 2 | κ a ≤ m} = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_two, h0, if_pos (Nat.zero_le _),
        if_neg (by omega : ¬ κ 1 ≤ m)]
    rw [standardFold_succ, ih _ (by omega), hc, lowerGen_one_tensorVector, List.ofFn_succ',
      List.concat_eq_append, monomialVector_concat]

omit [Fintype I] [DecidableEq I] in
/-- The standard vector of a triple with every black strand between the red strands. -/
theorem standardVector_between {ν : Multiset I} (s : StendhalTriple lam ν)
    (h0 : (s.kappa 0 : ℕ) = 0) (h1 : (s.kappa 1 : ℕ) = Multiset.card ν) :
    Carrier.standardVector C lam s =
      tensorVector C lam (monomialVector C (lam 0) (List.ofFn s.seq.1)) := by
  rw [standardVector_eq_standardFold,
    standardFold_between C lam _ _ _ h0 h1.ge]

omit [Fintype I] [DecidableEq I] in
/-- The standard vector of a triple with one black strand on the right of the red strands. -/
theorem standardVector_one_right {ν : Multiset I} (s : StendhalTriple lam ν) {L : List I} {i : I}
    (h0 : (s.kappa 0 : ℕ) = 0) (h1 : (s.kappa 1 : ℕ) + 1 = Multiset.card ν)
    (hs : List.ofFn s.seq.1 = L ++ [i]) :
    Carrier.standardVector C lam s =
      lowerGen C lam 2 i (tensorVector C lam (monomialVector C (lam 0) L)) := by
  rw [standardVector_eq_standardFold, standardFold_cast C lam h1, standardFold_succ]
  have hc : Finset.card {a : Fin 2 | (s.kappa a : ℕ) ≤ s.kappa 1} = 2 := by
    rw [Finset.card_filter, Fin.sum_univ_two, h0, if_pos (Nat.zero_le _), if_pos le_rfl]
  have e := (List.ofFn_congr h1.symm s.seq.1).symm.trans hs
  rw [List.ofFn_succ', List.concat_eq_append] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e rfl
  rw [standardFold_between C lam _ _ (fun m => (s.kappa m).val) h0 le_rfl, hc, ← e1,
    ← List.singleton_inj.1 e2]

omit [Fintype I] [DecidableEq I] in
/-- `Θ` fixes `x ⊗ v'`. -/
theorem quasiRBar_tensorVector (x : IntegrableModule.RootForm C (lam 0)) :
    Carrier.quasiRBar C lam (tensorVector C lam x) = tensorVector C lam x := by
  rw [tensorVector_apply, Carrier.quasiRBar]
  refine list_prod_apply_eq_self _ _ fun f hf => ?_
  obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hf
  by_cases hm : (m : ℕ) = 0
  · rw [canonicalSum_of_val_eq_zero C lam m _ hm, quasiRBarCoeff_zero, one_smul,
      Module.End.one_apply]
  · have hm' : m ≠ 0 := fun e => hm (e ▸ rfl)
    rw [canonicalSum_tprod_of_mem_zero C lam m _ _
      (by rw [Function.update_of_ne hm']; exact vector_mem_weightSpace C (lam m)),
      quasiRBarCoeff_zero, one_smul]

omit [Fintype I] [DecidableEq I] in
/-- The form of two vectors `x ⊗ v'`. -/
theorem piTensorShapovalov_tensorVector (x y : IntegrableModule.RootForm C (lam 0)) :
    Carrier.piTensorShapovalov C lam (tensorVector C lam x) (tensorVector C lam y) =
      Carrier.shapovalov C (lam 0) x y := by
  rw [tensorVector_apply, tensorVector_apply, piTensorShapovalov_tprod, Fin.prod_univ_two]
  simp [shapovalov_vector]

omit [Fintype I] [DecidableEq I] in
/-- The form of `F_i (y ⊗ v')` with `x ⊗ v'`. -/
theorem piTensorShapovalov_lowerGen_tensorVector (i : I)
    (x y : IntegrableModule.RootForm C (lam 0)) :
    Carrier.piTensorShapovalov C lam (lowerGen C lam 2 i (tensorVector C lam y))
        (tensorVector C lam x) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) *
        Carrier.shapovalov C (lam 0) (opF C (lam 0) i y) x := by
  rw [lowerGen_two_tensorVector, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ,
    LinearMap.smul_apply, piTensorShapovalov_tensorVector, smul_eq_mul, tensorVector_apply,
    piTensorShapovalov_tprod, Fin.prod_univ_two, map_inv₀, map_pow, ratFuncBar_X, inv_pow, inv_inv]
  have h : Carrier.shapovalov C (lam 1) (opF C (lam 1) i (vector C (lam 1))) (vector C (lam 1)) =
      0 :=
    shapovalov_eq_zero_of_mem_weightSpace C (lam 1)
      (opF_mem_weightSpace C (lam 1) i (vector_mem_weightSpace C (lam 1)))
      (vector_mem_weightSpace C (lam 1)) (by simp)
  simp [h]

end Tensor

end FloerLinks.Webster

/-
The partial moments of the gradient of the value of a word.
-/
import Canon.Lemmas.GoldmanTuraev.Bridge.Exponential

/-!
# Cuts of a word

The sum `S_m` of the commutators `[xⱼ, gradⱼ]`, `j < m`, of the gradient is the derivation
`xⱼ ↦ [T, xⱼ]`, `j < m`, followed by the exchange of the sides of `T`.  On the value of a word it is
a sum over the letters of the differences of the cuts before and after the letter.

## Main results

* `GoldmanTuraev.partialMoment_extraGradient`: the moments as a derivation.
* `GoldmanTuraev.forgetExtra_partialMoment_thetaExp`: their value on a word, forgetting `T`.
* `GoldmanTuraev.tupleDer_expField_thetaExp`: the field on a letter.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra

variable {K : Type*} [Field K] {n : ℕ}

theorem swapSides_mem_degreeGE {f : Ass K (Fin (n + 1))} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin (n + 1))) m) :
    swapSides f ∈ degreeGE (gradedPart K (Fin (n + 1))) m := by
  refine Ass.mem_degreeGE_iff_coeff.2 fun v hv => ?_
  simp only [swapSides, LinearMap.comp_apply, coeff_ofCoeff, LinearMap.pi_apply]
  split_ifs with h
  · refine Ass.mem_degreeGE_iff_coeff.1 hf _ ?_
    obtain ⟨p, q, rfl⟩ := exists_split_of_count h
    rw [List.idxOf_append_of_notMem (last_notMem_map_castSucc p)]
    simp [List.drop_append] at hv ⊢
    omega
  · simp

/-- The exchange of the sides of a word with the extra letter once. -/
theorem swapSides_word (p q : List (Fin n)) :
    swapSides (word (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) :
      Ass K (Fin (n + 1))) = word (q.map Fin.castSucc ++ Fin.last n :: p.map Fin.castSucc) := by
  refine IsLinearExtra.ext (isLinearExtra_swapSides _) (fun v hv => ?_) fun a b => ?_
  · simp only [word, Ass.coeff_prod_map_gen, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hv
    simp [hv, List.count_append, List.count_eq_zero.2 (last_notMem_map_castSucc _)]
  · rw [coeff_swapSides, word, Ass.coeff_prod_map_gen, word, Ass.coeff_prod_map_gen]
    refine if_congr ?_ rfl rfl
    constructor <;> intro h <;>
      have := List.append_cons_inj_of_notMem (last_notMem_map_castSucc _)
        (last_notMem_map_castSucc _) |>.1 h <;>
      simp [this]

/-- **The exchange of the sides** of `a T b` is `b T a`. -/
theorem swapSides_extend_extra_extend (a b : Ass K (Fin n)) :
    swapSides (extend a * extra * extend b : Ass K (Fin (n + 1))) =
      extend b * extra * extend a := by
  refine Ass.ext fun v => ?_
  refine apply_eq_of_words
    (φ := Ass.coeff v ∘ₗ swapSides ∘ₗ LinearMap.mulRight K (extra * extend b) ∘ₗ extend)
    (ψ := Ass.coeff v ∘ₗ LinearMap.mulLeft K (extend b * extra) ∘ₗ extend) (v.length + 1)
    (fun g hg => ?_) (fun g hg => ?_) (fun p => ?_) a |> fun h => by
      simpa [mul_assoc] using h
  · exact Ass.mem_degreeGE_iff_coeff.1 (swapSides_mem_degreeGE
      (Ass.mul_mem_degreeGE_left (Ass.subst_mem_degreeGE _ hg) _)) v (by simp)
  · exact Ass.mem_degreeGE_iff_coeff.1
      (Ass.mul_mem_degreeGE_right _ (Ass.subst_mem_degreeGE _ hg)) v (by simp)
  refine apply_eq_of_words
    (φ := Ass.coeff v ∘ₗ swapSides ∘ₗ LinearMap.mulLeft K (extend (word p) * extra) ∘ₗ extend)
    (ψ := Ass.coeff v ∘ₗ LinearMap.mulRight K (extra * extend (word p)) ∘ₗ extend) (v.length + 1)
    (fun g hg => ?_) (fun g hg => ?_) (fun q => ?_) b |> fun h => by
      simpa [mul_assoc] using h
  · exact Ass.mem_degreeGE_iff_coeff.1 (swapSides_mem_degreeGE
      (Ass.mul_mem_degreeGE_right _ (Ass.subst_mem_degreeGE _ hg))) v (by simp)
  · exact Ass.mem_degreeGE_iff_coeff.1
      (Ass.mul_mem_degreeGE_left (Ass.subst_mem_degreeGE _ hg) _) v (by simp)
  have h := congrArg (Ass.coeff v) (swapSides_word (K := K) p q)
  simpa [word, extra, extend_word, mul_assoc] using h

theorem commutator_neg (a b : Ass K (Fin n)) : a * -b - -b * a = b * a - a * b := by
  refine Subtype.ext ?_
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_neg]
  noncomm_ring

/-- The derivation `xⱼ ↦ [T, xⱼ]` for `j < m`, on series without `T`. -/
def cutDer (m : ℕ) : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
  tupleDer (Fin.snoc (fun j : Fin n => if (j : ℕ) < m then -extra else 0) 0) ∘ₗ extend

theorem cutDer_mul (m : ℕ) (f g : Ass K (Fin n)) :
    cutDer m (f * g) = cutDer m f * extend g + extend f * cutDer m g := by
  rw [cutDer, LinearMap.comp_apply, extend_mul, tupleDer_mul]
  exact add_comm _ _

theorem cutDer_gen (m : ℕ) (j : Fin n) :
    cutDer m (Ass.gen j : Ass K (Fin n)) = if (j : ℕ) < m then
      extra * Ass.gen j.castSucc - Ass.gen j.castSucc * extra else 0 := by
  simp only [cutDer, LinearMap.comp_apply, extend_gen, tupleDer_gen, Fin.snoc_castSucc]
  split_ifs
  · exact commutator_neg _ _
  · simp

theorem doubleDeriv_word (k : Fin n) (w : List (Fin n)) :
    doubleDeriv k (word w : Ass K (Fin n)) = ∑ i : Fin w.length, if w[i.val] = k then
      extend (word (w.take i)) * extra * extend (word (w.drop (i + 1))) else 0 := by
  induction w with
  | nil => simp [word, doubleDeriv_one]
  | cons x w ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    rw [word, List.map_cons, List.prod_cons, doubleDeriv_mul, doubleDeriv_gen, ih, mul_sum]
    refine (add_comm _ _).trans ?_
    congr 1
    · simp [word, extend_one]
    · refine sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        mul_ite, mul_zero]
      simp [word, extend_mul, mul_assoc]

theorem cutDer_word (m : ℕ) (w : List (Fin n)) :
    cutDer m (word w : Ass K (Fin n)) = ∑ i : Fin w.length, if (w[i.val] : ℕ) < m then
      extend (word (w.take i)) * extra * extend (word (w.drop i)) -
        extend (word (w.take (i + 1))) * extra * extend (word (w.drop (i + 1))) else 0 := by
  induction w with
  | nil => simp [word, cutDer, extend_one, tupleDer_one]
  | cons x w ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    rw [word, List.map_cons, List.prod_cons, cutDer_mul, cutDer_gen, ih, mul_sum]
    congr 1
    · simp [word, extend_one, extend_mul, extend_gen, sub_mul, mul_assoc]
    · refine sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        mul_ite, mul_zero]
      simp [word, extend_mul, mul_sub, mul_assoc]

/-- **The partial moments of a gradient** are the derivation `xⱼ ↦ [T, xⱼ]`, `j < m`, followed by
the exchange of the sides. -/
theorem partialMoment_extraGradient (m : ℕ) (b : Ass K (Fin n)) :
    partialMoment (fun k => extraGradient k b) m = swapSides (cutDer m b) := by
  refine Ass.ext fun v => ?_
  refine apply_eq_of_words
    (φ := Ass.coeff v ∘ₗ ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m),
      (LinearMap.mulLeft K (Ass.gen j.castSucc : Ass K (Fin (n + 1))) ∘ₗ extraGradient j -
        LinearMap.mulRight K (Ass.gen j.castSucc : Ass K (Fin (n + 1))) ∘ₗ extraGradient j))
    (ψ := Ass.coeff v ∘ₗ swapSides ∘ₗ cutDer m) (v.length + 1)
    (fun g hg => ?_) (fun g hg => ?_) (fun w => ?_) b |> fun h => by
      simpa [partialMoment] using h
  · have h : ∀ j : Fin n,
        extraGradient j g ∈ degreeGE (gradedPart K (Fin (n + 1))) (v.length + 1) := fun j =>
      swapSides_mem_degreeGE (doubleDeriv_mem_degreeGE j hg)
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sub_apply, map_sum,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_sub]
    refine sum_eq_zero fun j _ => ?_
    rw [Ass.mem_degreeGE_iff_coeff.1 (Ass.mul_mem_degreeGE_right _ (h j)) v (by simp),
      Ass.mem_degreeGE_iff_coeff.1 (Ass.mul_mem_degreeGE_left (h j) _) v (by simp), sub_zero]
  · exact Ass.mem_degreeGE_iff_coeff.1 (swapSides_mem_degreeGE
      (tupleDer_mem_degreeGE _ (Ass.subst_mem_degreeGE _ hg))) v (by simp)
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, extraGradient, doubleDeriv_word,
    cutDer_word]
  congr 1
  simp only [map_sum, mul_sum, sum_mul, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have e1 : ∀ (j : Fin n) (X : Ass K (Fin (n + 1))),
      Ass.gen j.castSucc * swapSides (if w[i.val] = j then X else 0) -
        swapSides (if w[i.val] = j then X else 0) * Ass.gen j.castSucc =
      if w[i.val] = j then
        Ass.gen j.castSucc * swapSides X - swapSides X * Ass.gen j.castSucc else 0 := by
    intro j X
    split_ifs <;> simp
  simp only [e1, sum_ite_eq, mem_filter, mem_univ, true_and]
  split_ifs with h
  · rw [map_sub, swapSides_extend_extra_extend, swapSides_extend_extra_extend,
      swapSides_extend_extra_extend, List.drop_eq_getElem_cons i.isLt,
      List.take_succ_eq_append_getElem i.isLt]
    simp only [word, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, extend_mul, extend_gen, mul_assoc]
  · simp

variable [CharZero K]

omit [CharZero K] in
/-- The derivation of an inverse. -/
theorem eq_neg_mul_mul_of_mul_eq_one {d : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1))}
    (hd : ∀ f g, d (f * g) = d f * extend g + extend f * d g) {f g : Ass K (Fin n)}
    (hfg : f * g = 1) (hgf : g * f = 1) : d g = -(extend g * d f * extend g) := by
  have h1 : d (1 : Ass K (Fin n)) = 0 := by
    have h := hd 1 1
    simpa [extend_one] using h
  have h := congrArg (extend g * ·) (hd f g)
  simp only [hfg, h1, mul_zero, mul_add, ← mul_assoc, ← extend_mul, hgf, extend_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem exp_gen_mul_exp_neg_gen (i : Fin n) :
    exp (Ass.gen i : Ass K (Fin n)) * exp (-Ass.gen i) = 1 :=
  Ass.exp_mul_exp_neg (by simp [Ass.coeff_gen])

theorem exp_neg_gen_mul_exp_gen (i : Fin n) :
    exp (-Ass.gen i : Ass K (Fin n)) * exp (Ass.gen i) = 1 :=
  Ass.exp_neg_mul_exp (by simp [Ass.coeff_gen])

/-- The value of a letter under the derivation of the cuts. -/
theorem cutDer_letterElt (m : ℕ) (l : Gap.Letter n) :
    cutDer m (thetaExp (K := K) (letterElt l)) = if (l.1 : ℕ) < m then
      extra * extend (thetaExp (letterElt l)) - extend (thetaExp (letterElt l)) * extra else 0 := by
  have hp : cutDer m (exp (Ass.gen l.1) : Ass K (Fin n)) = if (l.1 : ℕ) < m then
      extra * extend (exp (Ass.gen l.1)) - extend (exp (Ass.gen l.1)) * extra else 0 := by
    rw [cutDer, LinearMap.comp_apply, extend_exp_gen, tupleDer_exp_gen, Fin.snoc_castSucc]
    split_ifs
    · exact commutator_neg _ _
    · simp
  rw [thetaExp_letterElt]
  rcases l with ⟨i, _ | _⟩
  · rw [if_neg Bool.false_ne_true, eq_neg_mul_mul_of_mul_eq_one (cutDer_mul m)
      (exp_gen_mul_exp_neg_gen i) (exp_neg_gen_mul_exp_gen i), hp]
    split_ifs
    · simp only [mul_sub, sub_mul, ← mul_assoc, ← extend_mul, exp_neg_gen_mul_exp_gen, extend_one,
        one_mul]
      simp [mul_assoc, ← extend_mul, exp_gen_mul_exp_neg_gen, extend_one]
    · simp
  · simpa using hp

/-- The class of the value of `g` turned at a letter. -/
theorem thetaExp_rotate (w : List (Gap.Letter n)) {i : ℕ} (h : i ≤ w.length) :
    thetaExp (K := K) (FreeGroup.mk (w.drop i)) * thetaExp (FreeGroup.mk (w.take i)) =
      thetaExp (FreeGroup.mk (w.rotate i)) := by
  rw [← map_mul, FreeGroup.mul_mk, List.rotate_eq_drop_append_take h]

/-- **The moments on the value of a word**, forgetting `T`. -/
theorem forgetExtra_partialMoment_thetaExp (m : ℕ) (w : List (Gap.Letter n)) :
    forgetExtra (partialMoment (fun k => extraGradient k (thetaExp (K := K) (FreeGroup.mk w))) m) =
      ∑ P : Fin w.length, if (w[P.val].1 : ℕ) < m then
        thetaExp (FreeGroup.mk (w.rotate P)) - thetaExp (FreeGroup.mk (w.rotate (P + 1)))
        else 0 := by
  rw [partialMoment_extraGradient, leibniz_thetaExp (cutDer_mul m), map_sum, map_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [cutDer_letterElt]
  split_ifs with h
  · have e : ∀ a b c : Ass K (Fin (n + 1)), a * (extra * b - b * extra) * c =
        a * extra * (b * c) - a * b * extra * c := fun a b c => by
      simp only [mul_sub, sub_mul, mul_assoc]
    rw [e, ← extend_mul, ← extend_mul, map_sub, swapSides_extend_extra_extend,
      swapSides_extend_extra_extend, map_sub, forgetExtra_mul_extend, forgetExtra_mul_extend,
      forgetExtra_extend_mul, forgetExtra_extend_mul, forgetExtra_extra, mul_one, mul_one,
      ← map_mul, ← mk_cons, ← List.drop_eq_getElem_cons P.isLt, thetaExp_rotate w P.isLt.le,
      ← map_mul (thetaExp (K := K)) (FreeGroup.mk _) (letterElt _), letterElt, FreeGroup.mul_mk,
      ← List.take_succ_eq_append_getElem P.isLt, thetaExp_rotate w P.isLt]
  · simp

/-- **The field on a letter**: it sends it to `S L - L S'`, where the sums stop at the sides at
which the crossing starts and ends. -/
theorem tupleDer_expField_thetaExp (v : Fin n → Ass K (Fin (n + 1))) (l : Gap.Letter n) :
    tupleDer (expField v) (extend (thetaExp (letterElt l))) =
      partialMoment v (if l.2 then (l.1 : ℕ) else l.1 + 1) * extend (thetaExp (letterElt l)) -
        extend (thetaExp (letterElt l)) *
          partialMoment v (if l.2 then (l.1 : ℕ) + 1 else l.1) := by
  have hp := tupleDer_expField_exp_gen v l.1
  rw [← extend_exp_gen] at hp
  rw [thetaExp_letterElt]
  rcases l with ⟨i, _ | _⟩
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    have h := eq_neg_mul_mul_of_mul_eq_one (d := tupleDer (expField v) ∘ₗ extend)
      (fun f g => by
        simp only [LinearMap.comp_apply, extend_mul, tupleDer_mul]
        exact add_comm _ _)
      (exp_gen_mul_exp_neg_gen i)
      (exp_neg_gen_mul_exp_gen i)
    simp only [LinearMap.comp_apply] at h
    rw [h, hp]
    simp only [mul_sub, sub_mul, neg_sub, ← mul_assoc, ← extend_mul, exp_neg_gen_mul_exp_gen,
      extend_one, one_mul]
    simp [mul_assoc, ← extend_mul, exp_gen_mul_exp_neg_gen, extend_one]
  · simpa using hp

end GoldmanTuraev

end

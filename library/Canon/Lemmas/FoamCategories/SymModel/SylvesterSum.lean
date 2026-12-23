/-
The product of the differences of two sets as a sum of products of complementary minors.
-/
import Canon.Lemmas.FoamCategories.SymModel.Laplace
import Canon.Lemmas.FoamCategories.SymModel.Decoration
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The dual Cauchy identity in elementary functions

The resultant of the polynomials with the roots `A` and with the roots `B` is the product of the
differences.  The Laplace expansion of its Sylvester matrix writes it as a signed sum of products
of Jacobi–Trudi determinants in the elementary functions of `A` and of `B`; these are the values
of the sums of decorations in the nilHecke and KLR relations of foams.

* `FoamCat.SymModel.splitSign_eq`: the sign of putting a set of columns first.
* `FoamCat.SymModel.jtDet_pow_mul`: scaling the sequence of a Jacobi–Trudi determinant.
* `FoamCat.SymModel.discriminant_eq_sum_elem`: the identity.
-/

namespace FoamCat.SymModel

open Finset Matrix JacobiTrudi Polynomial

variable {a c : ℕ}

/-- The parts of the first block of minors of the Sylvester matrix. -/
noncomputable def sylvesterParts (T : {T : Finset (Fin (a + c)) // T.card = a}) (k : Fin a) : ℕ :=
  c + k - (splitColumns T (Sum.inl k) : ℕ)

/-- The parts of the second block of minors of the Sylvester matrix. -/
noncomputable def sylvesterPartsCompl (T : {T : Finset (Fin (a + c)) // T.card = a}) (k : Fin c) :
    ℕ :=
  a + k - (splitColumns T (Sum.inr k) : ℕ)

/-- An increasing family is at least the identity and at most the identity moved to the end. -/
theorem le_and_le_of_strictMono {p q : ℕ} (f : Fin p → Fin (p + q)) (hf : StrictMono f)
    (k : Fin p) : (k : ℕ) ≤ f k ∧ (f k : ℕ) ≤ q + k := by
  refine ⟨?_, ?_⟩
  · have h := card_le_card_of_injOn f (s := Iio k) (t := Iio (f k))
      (fun i hi => by simpa using hf (by simpa using hi)) hf.injective.injOn
    simpa using h
  · have h := sub_one_sub_le_of_strictMono f hf k
    have := (f k).isLt
    have := k.isLt
    omega

/-- The sign of the order that puts `T` first: the parity of the displacement of `T`. -/
theorem splitSign_eq (T : {T : Finset (Fin (a + c)) // T.card = a}) :
    splitSign T = (-1) ^ ∑ k, ((splitColumns T (Sum.inl k) : ℕ) - k) := by
  have hl : StrictMono fun k => splitColumns T (Sum.inl k) := fun i j hij => by
    simpa [splitColumns] using hij
  have hr : StrictMono fun k => splitColumns T (Sum.inr k) := fun i j hij => by
    simpa [splitColumns] using hij
  rw [splitSign, ← Equiv.Perm.sign_permCongr finSumFinEquiv, Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [← Finset.filter_gt_eq_Iio, prod_filter, Fin.prod_univ_add]
  simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.trans_apply, Equiv.apply_symm_apply]
  have h1 : ∀ i j : Fin a, (Fin.castAdd c i : Fin (a + c)) < Fin.castAdd c j ↔ i < j :=
    fun i j => Iff.rfl
  have h2 : ∀ (i : Fin a) (j : Fin c), (Fin.castAdd c i : Fin (a + c)) < Fin.natAdd a j :=
    fun i j => Fin.lt_def.2 (lt_of_lt_of_le i.isLt (Nat.le_add_right a j))
  have h3 : ∀ (i : Fin a) (j : Fin c), ¬ (Fin.natAdd a j : Fin (a + c)) < Fin.castAdd c i :=
    fun i j => (h2 i j).not_gt
  have h4 : ∀ i j, (Fin.natAdd a i : Fin (a + c)) < Fin.natAdd a j ↔ i < j := fun i j =>
    ⟨fun h => Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 h)),
      fun h => Fin.lt_def.2 (Nat.add_lt_add_left (Fin.lt_def.1 h) a)⟩
  have el : ∀ i j : Fin a, (if i < j then if splitColumns T (Sum.inl i) <
      splitColumns T (Sum.inl j) then (1 : ℤˣ) else -1 else 1) = 1 := fun i j => by
    split_ifs with hij h
    · rfl
    · exact absurd (hl hij) h
    · rfl
  have er : ∀ i j : Fin c, (if i < j then if splitColumns T (Sum.inr i) <
      splitColumns T (Sum.inr j) then (1 : ℤˣ) else -1 else 1) = 1 := fun i j => by
    split_ifs with hij h
    · rfl
    · exact absurd (hr hij) h
    · rfl
  simp only [h1, h2, h3, h4, if_true, if_false, prod_const_one, el, er, one_mul, mul_one]
  rw [prod_comm, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  have hlt : ∀ j, splitColumns T (Sum.inl i) < splitColumns T (Sum.inr j) ↔
      ¬ splitColumns T (Sum.inr j) < splitColumns T (Sum.inl i) := fun j => by
    rw [not_lt]
    refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun e => ?_⟩
    exact Sum.inl_ne_inr ((splitColumns T).injective e)
  have hcount : (univ.filter fun j => splitColumns T (Sum.inr j) <
      splitColumns T (Sum.inl i)).card + i = (splitColumns T (Sum.inl i) : ℕ) := by
    have h := congrArg Finset.card
      (show (univ : Finset (Fin a ⊕ Fin c)).filter (fun q => splitColumns T q <
        splitColumns T (Sum.inl i)) = (Iio i).disjSum (univ.filter fun j =>
          splitColumns T (Sum.inr j) < splitColumns T (Sum.inl i)) by
        ext (q | q)
        · simpa using (hl.lt_iff_lt (a := q) (b := i))
        · simp)
    have h' : ((univ : Finset (Fin a ⊕ Fin c)).filter fun q => splitColumns T q <
        splitColumns T (Sum.inl i)).card = (splitColumns T (Sum.inl i) : ℕ) := by
      rw [show ((univ : Finset (Fin a ⊕ Fin c)).filter fun q => splitColumns T q <
          splitColumns T (Sum.inl i)) = (Iio (splitColumns T (Sum.inl i))).map
            (splitColumns T).symm.toEmbedding by
        ext q
        simp [mem_map_equiv], card_map, Fin.card_Iio]
    rw [card_disjSum, Fin.card_Iio] at h
    omega
  rw [prod_ite, prod_const_one, one_mul, prod_const,
    show (univ.filter fun j => ¬ splitColumns T (Sum.inl i) < splitColumns T (Sum.inr j)) =
      univ.filter fun j => splitColumns T (Sum.inr j) < splitColumns T (Sum.inl i) from
        filter_congr fun j _ => by rw [hlt, not_not]]
  congr 1
  omega

variable {C : Type*} [CommRing C]

/-- Scaling the `k`-th term of the sequence by `z ^ k` scales a Jacobi–Trudi determinant. -/
theorem jtDet_pow_mul (z : C) (h : ℕ → C) {N : ℕ} (b : Fin N → ℕ) :
    jtDet (fun k => z ^ k * h k) b = z ^ (∑ i, b i) * jtDet h b := by
  rw [jtDet, jtDet, det_apply', det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [of_apply]
  by_cases hn : ∃ i, ((b (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)) < 0
  · obtain ⟨i, hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (extend_of_neg _ hi),
      prod_eq_zero (mem_univ i) (extend_of_neg _ hi), mul_zero, mul_zero]
  · push Not at hn
    have e : ∑ i, ((b (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)).toNat = ∑ i, b i := by
      refine Int.ofNat_inj.1 ?_
      push_cast
      rw [sum_congr rfl fun i _ => Int.toNat_of_nonneg (hn i), sum_add_distrib, sum_sub_distrib,
        Equiv.sum_comp σ fun i => (b i : ℤ), Equiv.sum_comp σ fun i : Fin N => ((i : ℕ) : ℤ)]
      ring
    rw [← e, ← prod_pow_eq_pow_sum, mul_left_comm, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (prod_congr rfl fun i _ => ?_)
    rw [extend, if_pos (hn i), extend, if_pos (hn i)]

variable {n : ℕ} (x : Fin n → C)

/-- The coefficients of the polynomial with the roots `S`. -/
theorem coeff_prod_X_sub_C (S : Finset (Fin n)) (k : ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (x i))).coeff k =
      extend (signedElemOn x S) ((S.card : ℤ) - k) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [extend]
    · rw [prod_empty, coeff_one, if_neg (by omega), extend_of_neg _ (by simp; omega)]
  | insert i S hi ih =>
    rw [prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, card_insert_of_notMem hi, ih]
    have hstep : ∀ z : ℤ, extend (signedElemOn x (insert i S)) z =
        extend (signedElemOn x S) z - x i * extend (signedElemOn x S) (z - 1) := by
      intro z
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · simp [extend_of_neg _ hz, extend_of_neg _ (show z - 1 < 0 by omega)]
      · simp [extend]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = ((m + 1 : ℕ) : ℤ) := ⟨(z - 1).toNat, by omega⟩
        rw [extend_natCast, signedElemOn_insert x hi, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by
          simp, extend_natCast, extend_natCast]
    rw [hstep, show ((S.card + 1 : ℕ) : ℤ) - k - 1 = (S.card : ℤ) - k by push_cast; ring]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, show ((S.card + 1 : ℕ) : ℤ) - (0 : ℕ) = ((S.card + 1 : ℕ) : ℤ) by simp,
        extend_natCast, signedElemOn_eq_zero x S (Nat.lt_succ_self _)]
    | succ k =>
      rw [coeff_X_mul, ih,
        show ((S.card + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (S.card : ℤ) - k by push_cast; ring]

/-- The minor of the shifts of the polynomial with the roots `S` at an increasing choice of
rows. -/
theorem det_extend_signedElemOn (S : Finset (Fin n)) {p q : ℕ} (f : Fin p → Fin (p + q))
    (hf : StrictMono f) :
    det (Matrix.of fun i k : Fin p =>
        extend (signedElemOn x S) ((q : ℤ) - (f k : ℕ) + (i : ℕ))) =
      (-1) ^ (∑ k, (q + k - (f k : ℕ))) * jtDet (elemOn x S) fun k => q + k - (f k : ℕ) := by
  have e : (fun k => (-1 : C) ^ k * elemOn x S k) = signedElemOn x S := by
    funext k
    rw [elemOn, ← mul_assoc, ← mul_pow]
    simp
  rw [← jtDet_pow_mul, e, jtDet, ← det_transpose]
  congr 1
  ext i k
  have := (le_and_le_of_strictMono f hf i).2
  simp only [transpose_apply, of_apply]
  congr 1
  omega

/-- **The dual Cauchy identity in elementary functions.** -/
theorem discriminant_eq_sum_elem [IsDomain C] {A B : Finset (Fin n)} (hA : A.card = a)
    (hB : B.card = c) :
    discriminant x A B = ∑ T : {T : Finset (Fin (a + c)) // T.card = a},
      (-1) ^ (∑ k, ((splitColumns T (Sum.inl k) : ℕ) - k) +
          ∑ k, sylvesterParts T k + ∑ k, sylvesterPartsCompl T k) *
        (jtDet (elemOn x A) (sylvesterPartsCompl T) *
          jtDet (elemOn x B) (sylvesterParts T)) := by
  set f := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i)) with hf
  set g := ∏ i ∈ B, (Polynomial.X - Polynomial.C (x i)) with hg
  have hfd : f.natDegree = a := by rw [hf, natDegree_finsetProd_X_sub_C_eq_card, hA]
  have hgd : g.natDegree = c := by rw [hg, natDegree_finsetProd_X_sub_C_eq_card, hB]
  have hres : discriminant x A B = resultant f g a c := by
    have hroots : f.roots = A.val.map x := by
      rw [hf, Finset.prod_eq_multiset_prod,
        show A.val.map (fun i => Polynomial.X - Polynomial.C (x i)) =
          (A.val.map x).map (fun z => Polynomial.X - Polynomial.C z) by rw [Multiset.map_map]; rfl,
        roots_multiset_prod_X_sub_C]
    conv_rhs => rw [← hfd]
    rw [resultant_eq_prod_eval f g c hgd.le (Splits.prod fun i _ => Splits.X_sub_C (x i)),
      hroots, Multiset.map_map, hf, (monic_prod_X_sub_C x A).leadingCoeff, one_pow, one_mul,
      discriminant, ← Finset.prod_eq_multiset_prod]
    refine prod_congr rfl fun i _ => ?_
    simp [hg, eval_prod]
  have hdet : resultant f g a c = det ((Matrix.of fun (q : Fin a ⊕ Fin c) (i : Fin (a + c)) =>
      sylvester f g a c i (finSumFinEquiv q)).submatrix id finSumFinEquiv) := by
    rw [resultant, ← det_submatrix_equiv_self finSumFinEquiv, ← det_transpose]
    rfl
  rw [hres, hdet, det_eq_sum_split]
  refine sum_congr rfl fun T _ => ?_
  have hl : StrictMono fun k => splitColumns T (Sum.inl k) := fun i j hij => by
    simpa [splitColumns] using hij
  have hr : StrictMono fun k => splitColumns T (Sum.inr k) := fun i j hij => by
    simpa [splitColumns] using hij
  have hcoef : ∀ (S : Finset (Fin n)) (d i t : ℕ), S.card = d →
      (if t ∈ Set.Icc i (i + d) then
        (∏ s ∈ S, (Polynomial.X - Polynomial.C (x s))).coeff (t - i) else 0) =
        extend (signedElemOn x S) ((d : ℤ) - t + i) := by
    intro S d i t hd
    split_ifs with h
    · rw [coeff_prod_X_sub_C, hd]
      congr 1
      have := h.1
      omega
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · have hpos : (0 : ℤ) ≤ (d : ℤ) - t + i := by omega
        rw [extend, if_pos hpos, signedElemOn_eq_zero x S (by omega)]
      · rw [extend_of_neg _ (by omega)]
  have eB : det (Matrix.of fun i k : Fin a =>
      sylvester f g a c (splitColumns T (Sum.inl k)) (finSumFinEquiv (Sum.inl i))) =
      (-1) ^ (∑ k, sylvesterParts T k) * jtDet (elemOn x B) (sylvesterParts T) := by
    refine Eq.trans (congrArg det (Matrix.ext fun i k => ?_))
      (det_extend_signedElemOn x B _ hl)
    simp only [sylvester, of_apply, finSumFinEquiv_apply_left, Fin.addCases_left]
    exact hcoef B c _ _ hB
  have eA : det (Matrix.of fun i k : Fin c =>
      sylvester f g a c (splitColumns T (Sum.inr k)) (finSumFinEquiv (Sum.inr i))) =
      (-1) ^ (∑ k, sylvesterPartsCompl T k) * jtDet (elemOn x A) (sylvesterPartsCompl T) := by
    refine Eq.trans (congrArg det (Matrix.ext fun i k => ?_))
      (det_extend_signedElemOn x A (q := a)
        (fun k => Fin.cast (Nat.add_comm a c) (splitColumns T (Sum.inr k))) hr)
    simp only [sylvester, of_apply, finSumFinEquiv_apply_right, Fin.addCases_right, Fin.val_cast]
    exact hcoef A a _ _ hA
  simp only [of_apply] at eA eB ⊢
  rw [eA, eB, show Equiv.Perm.sign ((splitColumns T).trans finSumFinEquiv.symm) = splitSign T
    from rfl, splitSign_eq, pow_add, pow_add]
  push_cast
  ring

end FoamCat.SymModel

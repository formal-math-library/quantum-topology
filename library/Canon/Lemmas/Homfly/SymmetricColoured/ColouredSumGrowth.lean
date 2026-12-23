/-
The coloured sum of a braid grows linearly as a function of the colour.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.GrowthRecurrence
import Canon.Lemmas.Homfly.SymmetricColoured.QProperShifted
import Canon.Lemmas.Homfly.SymmetricColoured.WeightTraceMultisum

/-!
# The coloured sum of a braid grows linearly

For independent units `a` and `v` the product `Homfly.SymColour.colourDim` is a `q`-proper function
of the rows, as is the inverse of its value for a single row.  The alternating sums of the weight
traces are multisums of `q`-proper functions, so `Homfly.SymColour.colouredSum`, and its quotient by
the value of the unknot, are sums over the rows of multisums: as functions of the colour they have
linear growth and satisfy a recurrence with coefficients polynomial in `v ^ n`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.exists_hasGrowth_reducedColouredSum`;
* `Homfly.SymColour.exists_recurrence_reducedColouredSum`.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K] {a v : Kˣ} {k : ℕ}

/-- A vector of integers extended by zero. -/
def extendInt (z : Fin k → ℤ) (i : ℕ) : ℤ :=
  if h : i < k then z ⟨i, h⟩ else 0

/-- The extension of a natural vector. -/
theorem extendInt_natCast (l : Fin k → ℕ) (i : ℕ) :
    extendInt (fun j => (l j : ℤ)) i = (extendRows l i : ℤ) := by
  simp only [extendInt, extendRows]
  split_ifs <;> simp

variable (a v) in
/-- `colourDim` as a function of a vector of integers. -/
def dimInt (z : Fin k → ℤ) : K :=
  ∏ i ∈ range k,
    (∏ j ∈ Ico (i + 1) k,
        qInt v (extendInt z i - extendInt z j + j - i) / qInt v ((j : ℤ) - i)) *
      (shiftProd (a * v ^ (-(i : ℤ))) v (extendInt z i) * qFact v ((k : ℤ) - i - 1) *
        qFactInv v ((k : ℤ) - i - 1 + extendInt z i))

/-- A row of shifted quantum integers over the quantum integers from `M + 1` on. -/
theorem prod_shiftedQInt_div (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (M : ℕ) (i : ℤ) (b : ℕ) :
    ∏ t ∈ range b, shiftedQInt v a ((t : ℤ) - i) / qInt v ((M : ℤ) + 1 + t) =
      shiftProd (a * v ^ (-i)) v b * qFact v M * qFactInv v ((M : ℤ) + b) := by
  have hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by
    simpa [brc] using brc_ne_zero v hv one_ne_zero (n := 1) one_ne_zero
  have hM : qFact v (M : ℤ) ≠ 0 := by
    simpa using qFact_ne_zero v hv one_ne_zero (Int.natCast_nonneg M)
  have h1 : ∀ t : ℕ, shiftedQInt v a ((t : ℤ) - i) =
      shiftBrc (a * v ^ (-i)) v t / ((v : K) - ((v⁻¹ : Kˣ) : K)) := by
    intro t
    rw [shiftedQInt, shiftBrc_mul_zpow, shiftBrc, mul_inv, ← zpow_neg, neg_add_eq_sub]
  simp only [h1, qInt_eq_brc_div, div_div_div_cancel_right₀ hd, prod_div_distrib]
  rw [shiftProd_natCast, qFactInv_of_nonneg v (by positivity),
    qFact_add_natCast v (Int.natCast_nonneg M), mul_inv, mul_assoc, ← mul_assoc (qFact v (M : ℤ)),
    mul_inv_cancel₀ hM, one_mul, div_eq_mul_inv]

/-- `dimInt` at a natural vector is `colourDim`. -/
theorem dimInt_natCast (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (l : Fin k → ℕ) :
    dimInt a v (fun i => (l i : ℤ)) = colourDim v a k (extendRows l) := by
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp only [extendInt_natCast]
  congr 1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, k = i + M + 1 := ⟨k - i - 1, by omega⟩
  have h1 : (k : ℤ) - i - 1 = (M : ℤ) := by omega
  rw [h1, ← prod_shiftedQInt_div hv]
  refine prod_congr rfl fun t _ => ?_
  rw [show ((k : ℤ) - i + t) = (M : ℤ) + 1 + t by omega]

/-- The value at a single row. -/
theorem colourDim_one (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    colourDim v a 1 (fun _ => n) = shiftProd a v n * qFactInv v n := by
  rw [colourDim, prod_range_one, Ico_self, prod_empty, one_mul]
  refine (prod_congr rfl fun t _ => ?_).trans
    ((prod_shiftedQInt_div (a := a) hv 0 0 n).trans ?_)
  · simp
  · simp [qFact_zero]

/-- The inverse of the value at a single row. -/
theorem inv_colourDim_one (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (n : ℕ) :
    (colourDim v a 1 fun _ => n)⁻¹ = shiftProdInv a v n * qFact v n := by
  rw [colourDim_one (zpow_ne_one_of_independent h), mul_inv, shiftProdInv,
    qFactInv_of_nonneg v (Int.natCast_nonneg n), inv_inv]

/-- The extension by zero is affine in the vector. -/
theorem isAff_extendInt {α : Type*} {g : Fin k → (α → ℤ) → ℤ} (hg : ∀ i, IsAff (g i)) (i : ℕ) :
    IsAff fun z => extendInt (fun j => g j z) i := by
  by_cases h : i < k
  · simpa [extendInt, h] using hg ⟨i, h⟩
  · simpa [extendInt, h] using isAff_const (ι := α) 0

/-- `dimInt` is `q`-proper. -/
theorem isQProper_dimInt (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) :
    IsQProper v (dimInt a v : (Fin k → ℤ) → K) := by
  have hv := zpow_ne_one_of_independent h
  have he : ∀ i : ℕ, IsAff fun z : Fin k → ℤ => extendInt z i := fun i =>
    isAff_extendInt (g := fun j (z : Fin k → ℤ) => z j) (fun j => isAff_coord j) i
  have hF : IsQProperOne v (qFact v) := by simpa using isQProperOne_qFact v hv 1
  have hI : IsQProperOne v (qFactInv v) := by simpa using isQProperOne_qFactInv v hv one_ne_zero
  have hq : ∀ {f : (Fin k → ℤ) → ℤ} (c : K), IsAff f →
      IsQProper v fun z => qInt v (f z) / c := by
    intro f c hf
    refine (congrArg (IsQProper v) (funext fun z => ?_)).mp
      (((isQProper_exp_aff v hf).add ((isQProper_exp_aff v hf.neg).const_mul (-1))).const_mul
        (((v : K) - ((v⁻¹ : Kˣ) : K))⁻¹ * c⁻¹))
    simp only [Pi.add_apply, qInt, div_eq_mul_inv]
    ring
  have hmain : IsQProper v (∏ i ∈ range k,
      ((∏ j ∈ Ico (i + 1) k, fun z : Fin k → ℤ =>
          qInt v (extendInt z i - extendInt z j + j - i) / qInt v ((j : ℤ) - i)) *
        fun z : Fin k → ℤ =>
          shiftProd (a * v ^ (-(i : ℤ))) v (extendInt z i) * qFact v ((k : ℤ) - i - 1) *
            qFactInv v ((k : ℤ) - i - 1 + extendInt z i))) := by
    refine isQProper_prod _ _ fun i _ => (isQProper_prod _ _ fun j _ => hq _ ?_).mul ?_
    · exact (((he i).sub (he j)).add (isAff_const _)).sub (isAff_const _)
    · exact ((((isQProperOne_shiftProd (independent_mul_zpow h (-(i : ℤ)))).comp_aff (he i)).mul
        (isQProper_const v (qFact v ((k : ℤ) - i - 1)))).mul
          (hI.comp_aff ((isAff_const ((k : ℤ) - i - 1)).add (he i))))
  refine (congrArg (IsQProper v) (funext fun z => ?_)).mp hmain
  simp [dimInt, Finset.prod_apply]

/-- The cutoff of the rows of `k` strands of `n` boxes. -/
def rowCut (K : Type*) [Field K] (z : Unit ⊕ Fin k → ℤ) : K :=
  heav K (z (Sum.inl ())) *
    kron K ((∑ i, z (Sum.inr i)) - (k : ℤ) * z (Sum.inl ())) *
    (∏ i, heav K (z (Sum.inr i))) *
      ∏ i, ∏ j, if i ≤ j then heav K (z (Sum.inr i) - z (Sum.inr j)) else 1

/-- The value of the cutoff of the rows. -/
theorem rowCut_eq (z : Unit ⊕ Fin k → ℤ) :
    rowCut K z = if 0 ≤ z (Sum.inl ()) ∧ ∑ i, z (Sum.inr i) = (k : ℤ) * z (Sum.inl ()) ∧
      (∀ i, 0 ≤ z (Sum.inr i)) ∧ Antitone fun i => z (Sum.inr i) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [rowCut, prod_eq_one fun i _ => by simp [heav, h3 i],
      prod_eq_one fun i _ => prod_eq_one fun j _ => ?_]
    · simp [heav, h1, h2, kron]
    · split_ifs with hij
      · simpa [heav] using h4 hij
      · rfl
  · rw [rowCut]
    rcases not_and_or.1 h with h1 | h1
    · simp [heav, h1]
    rcases not_and_or.1 h1 with h2 | h2
    · simp [kron, sub_ne_zero.2 h2]
    rcases not_and_or.1 h2 with h3 | h3
    · obtain ⟨i, hi⟩ := not_forall.1 h3
      rw [prod_eq_zero (f := fun i => heav K (z (Sum.inr i))) (mem_univ i) (by simp [heav, hi])]
      simp
    · obtain ⟨i, j, hij, hlt⟩ : ∃ i j, i ≤ j ∧ z (Sum.inr i) < z (Sum.inr j) := by
        simpa [Antitone] using h3
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_))
      rw [if_pos hij]
      exact if_neg (by omega)

/-- The cutoff of the rows is `q`-proper. -/
theorem isQProper_rowCut (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) :
    IsQProper v (rowCut K : (Unit ⊕ Fin k → ℤ) → K) := by
  have h0 : IsQProper v fun z : Unit ⊕ Fin k → ℤ => heav K (z (Sum.inl ())) :=
    (isQProperOne_heav v hv).comp_aff (isAff_coord _)
  have h1 : IsQProper v fun z : Unit ⊕ Fin k → ℤ =>
      kron K ((∑ i, z (Sum.inr i)) - (k : ℤ) * z (Sum.inl ())) :=
    (isQProperOne_kron v hv).comp_aff
      ((isAff_sum _ _ fun i _ => isAff_coord _).sub ((isAff_coord _).const_mul _))
  have h2 : IsQProper v (∏ i : Fin k, fun z : Unit ⊕ Fin k → ℤ => heav K (z (Sum.inr i))) :=
    isQProper_prod _ _ fun i _ => (isQProperOne_heav v hv).comp_aff (isAff_coord _)
  have h3 : IsQProper v (∏ i : Fin k, ∏ j : Fin k, fun z : Unit ⊕ Fin k → ℤ =>
      if i ≤ j then heav K (z (Sum.inr i) - z (Sum.inr j)) else 1) := by
    refine isQProper_prod _ _ fun i _ => isQProper_prod _ _ fun j _ => ?_
    split_ifs
    · exact (isQProperOne_heav v hv).comp_aff ((isAff_coord _).sub (isAff_coord _))
    · exact isQProper_const v 1
  refine (congrArg (IsQProper v) (funext fun z => ?_)).mp (((h0.mul h1).mul h2).mul h3)
  simp [rowCut, Finset.prod_apply]

/-- **The coloured sum is a multisum of a `q`-proper function**, also after the product with a
`q`-proper function of the colour. -/
theorem exists_isQMultisum_colouredSum_mul (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1)
    (u : List (Fin (k - 1) × Bool)) {φ : ℤ → K} (hφ : IsQProperOne v φ) :
    ∃ F : (Unit → ℤ) → K, IsQMultisum v F ∧
      ∀ n : ℕ, F (fun _ => (n : ℤ)) = colouredSum v a n u * φ n := by
  classical
  have hv := zpow_ne_one_of_independent h
  obtain ⟨T, hT, hTval⟩ := exists_isQMultisum_weightTraceInt hv u k
  let sh : Equiv.Perm (Fin k) → Option (Fin k) → (Unit ⊕ Fin k → ℤ) → ℤ := fun σ o z =>
    o.elim (z (Sum.inl ())) fun i => z (Sum.inr i) + (σ i : ℕ) - (i : ℕ)
  have hsh : ∀ σ o, IsAff (sh σ o) := by
    intro σ o
    rcases o with - | i
    · exact isAff_coord _
    · exact ((isAff_coord _).add (isAff_const _)).sub (isAff_const _)
  have hA : IsQMultisum v fun z : Unit ⊕ Fin k → ℤ =>
      ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) * T fun o => sh σ o z :=
    isQMultisum_sum hv _ _ fun σ _ => (hT.comp_aff (hsh σ)).const_mul _
  have hC : IsQProper v fun z : Unit ⊕ Fin k → ℤ =>
      rowCut K z * (dimInt a v (fun i => z (Sum.inr i)) * φ (z (Sum.inl ()))) :=
    (isQProper_rowCut hv).mul (((isQProper_dimInt h).comp_aff fun i => isAff_coord _).mul
      (hφ.comp_aff (isAff_coord _)))
  let H : (Unit → ℤ) → Finset (Fin k → ℤ) := fun x =>
    Fintype.piFinset fun _ => Finset.Icc 0 ((k : ℤ) * x ())
  have hfin : ∀ x : Unit → ℤ, (Function.support fun y : Fin k → ℤ =>
      rowCut K (Sum.elim x y) * (dimInt a v (fun i => (Sum.elim x y) (Sum.inr i)) *
        φ (Sum.elim x y (Sum.inl ())))) ⊆ ↑(H x) := by
    intro x y hy
    have h1 := left_ne_zero_of_mul (Function.mem_support.1 hy)
    rw [rowCut_eq] at h1
    obtain ⟨-, h2, h3, -⟩ := (ite_ne_right_iff.1 h1).1
    simp only [H, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => ⟨h3 i, h2 ▸ single_le_sum (f := y) (fun j _ => h3 j) (mem_univ i)⟩
  refine ⟨_, hA.finsum_mul hC fun x => (H x).finite_toSet.subset (hfin x), fun n => ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := H _) fun y hy => hfin _
    (right_ne_zero_of_mul (Function.mem_support.1 hy))]
  have hcut : ∀ y : Fin k → ℤ, rowCut K (Sum.elim (fun _ : Unit => (n : ℤ)) y) =
      if 0 ≤ (n : ℤ) ∧ ∑ i, y i = (k : ℤ) * n ∧ (∀ i, 0 ≤ y i) ∧ Antitone y then 1 else 0 :=
    fun y => by
      rw [rowCut_eq]
      rfl
  simp only [hcut, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [← sum_filter, colouredSum, sum_mul]
  refine sum_nbij' (fun y i => (y i).toNat) (fun l i => (l i : ℤ))
    (fun y hy => ?_) (fun l hl => ?_) (fun y hy => ?_) (fun l _ => ?_) (fun y hy => ?_)
  · obtain ⟨-, -, h1, h2, h3⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨?_, fun _ _ => mem_univ _⟩, fun i j hij =>
      Int.toNat_le_toNat (h3 hij)⟩
    rw [sum_toNat h2, h1, ← Nat.cast_mul, Int.toNat_natCast]
  · obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    have hs : ∑ i, (l i : ℤ) = (k : ℤ) * n := by
      rw [← Nat.cast_sum, (mem_piAntidiag.1 hl1).1, Nat.cast_mul]
    refine mem_filter.2 ⟨?_, Int.natCast_nonneg n, hs, fun i => Int.natCast_nonneg _,
      fun i j hij => Int.ofNat_le.2 (hl2 hij)⟩
    simp only [H, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => ⟨Int.natCast_nonneg _,
      hs ▸ single_le_sum (f := fun j => (l j : ℤ)) (fun j _ => Int.natCast_nonneg _) (mem_univ i)⟩
  · obtain ⟨-, -, -, h2, -⟩ := mem_filter.1 hy
    funext i
    exact Int.toNat_of_nonneg (h2 i)
  · funext i
    exact Int.toNat_natCast _
  · obtain ⟨-, -, -, h2, -⟩ := mem_filter.1 hy
    obtain ⟨l, rfl⟩ : ∃ l : Fin k → ℕ, y = fun i => (l i : ℤ) :=
      ⟨fun i => (y i).toNat, funext fun i => (Int.toNat_of_nonneg (h2 i)).symm⟩
    simp only [Int.toNat_natCast, Sum.elim_inr, Sum.elim_inl, dimInt_natCast hv, ← mul_assoc]
    congr 2
    rw [alternatingTrace]
    refine sum_congr rfl fun σ _ => congrArg _ ?_
    rw [← hTval]
    refine congrArg T (funext fun o => ?_)
    rcases o with - | i
    · rfl
    · simp [sh, extendRows]

/-- **The reduced coloured sum grows linearly.** -/
theorem exists_hasGrowth_reducedColouredSum
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (u : List (Fin (k - 1) × Bool)) :
    ∃ F : (Unit → ℤ) → K, HasGrowth v 1 F ∧
      ∀ n : ℕ, F (fun _ => (n : ℤ)) =
        colouredSum v a n u / colourDim v a 1 (fun _ => n) := by
  have hF : IsQProperOne v (qFact v) := by
    simpa using isQProperOne_qFact v (zpow_ne_one_of_independent h) 1
  obtain ⟨F, hF', hval⟩ := exists_isQMultisum_colouredSum_mul h u
    (φ := fun z => shiftProdInv a v z * qFact v z) ((isQProperOne_shiftProdInv h).mul hF)
  refine ⟨F, by simpa using hF'.hasGrowth, fun n => ?_⟩
  rw [hval, div_eq_mul_inv, inv_colourDim_one h]

/-- **The reduced coloured sum satisfies a recurrence**, over any subfield that contains its
values and the power `q = v ^ e`. -/
theorem exists_recurrence_reducedColouredSum {K₀ : Type*} [Field K₀] [Algebra K₀ K]
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (u : List (Fin (k - 1) × Bool)) {e : ℕ}
    (he : e ≠ 0) {q : K₀} (hq : algebraMap K₀ K q = (v : K) ^ e) (G : ℕ → K₀)
    (hG : ∀ n, algebraMap K₀ K (G n) = colouredSum v a n u / colourDim v a 1 (fun _ => n)) :
    ∃ (d : ℕ) (c : Fin (d + 1) → Polynomial K₀), (∃ i, c i ≠ 0) ∧
      ∀ n : ℕ, ∑ i, (c i).eval (q ^ n) * G (n + i) = 0 := by
  obtain ⟨F, hF, hval⟩ := exists_hasGrowth_reducedColouredSum h u
  exact exists_recurrence_subfield hF he hq G fun n => (hG n).trans (hval n).symm

end Homfly.SymColour

end

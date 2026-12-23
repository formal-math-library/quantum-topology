/-
The algebra of a unit step of surgery on a knot, for Lescop's formula.
-/
import Canon.Lemmas.Lescop.BlowDown
import Canon.Lemmas.Lescop.FormulaInvariance

/-!
# A unit step of surgery

A knot with linking numbers `l` to a link with linking matrix `e`, where `e w = l` and `q = l w`,
adds to Lescop's sum a quadratic function of its framing `g`: with `r = g - q` it is
`A + r F - r ^ 2 det e / 24`, for a number `A` and the sum `F` of the link.  The determinant is
`r det e` and the signature changes by the sign of `r`.  With Dedekind reciprocity the change of
`2 F(L) / det E` under a change of the framing is the jump in Walker's surgery formula.

## Main results

* `Lescop.formulaSum_consMatrix_sub`: the sum as a function of the framing.
-/

noncomputable section

namespace FurtherProofs.RationalSurgery.Lescop

open _root_.Lescop
open Finset Matrix

/-! ### Walker's jump -/

/-! ### The framing of the last knot -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a bordered matrix is affine in the corner. -/
theorem det_consMatrix_sub (e : Matrix ι ι ℤ) (l : ι → ℤ) (g g' : ℤ) :
    (consMatrix e l g).det = (consMatrix e l g').det + (g - g') * e.det := by
  have h : consMatrix e l g = (consMatrix e l g').updateRow none
      (consMatrix e l g' none + (g - g') • Pi.single none 1) := by
    ext (_ | i) (_ | j) <;> simp [consMatrix, Matrix.updateRow_apply]
  rw [h, det_updateRow_add, updateRow_eq_self, det_updateRow_smul]
  congr 2
  rw [← det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} ι).symm,
    show (((consMatrix e l g').updateRow none (Pi.single none 1)).submatrix
        (Equiv.optionEquivSumPUnit.{0} ι).symm (Equiv.optionEquivSumPUnit.{0} ι).symm) =
      fromBlocks e (Matrix.of fun i _ => l i) 0 1 by
      ext (i | i) (j | j) <;> simp [consMatrix, Matrix.updateRow_apply],
    det_fromBlocks_zero₂₁, det_one, mul_one]

variable {e : Matrix ι ι ℤ} {l : ι → ℤ} {w : ι → ℚ}
  (hw : e.map (Int.cast : ℤ → ℚ) *ᵥ w = fun i => (l i : ℚ))

include hw

/-- The determinant of the bordered matrix, completing the square. -/
theorem det_consMatrix_eq_mul (g : ℤ) :
    ((consMatrix e l g).det : ℚ) = ((g : ℚ) - ∑ i, (l i : ℚ) * w i) * e.det := by
  set M := (consMatrix e l g).map (Int.cast : ℤ → ℚ) with hM
  set σ := (Equiv.optionEquivSumPUnit.{0} ι).symm
  set U : Matrix (ι ⊕ PUnit.{1}) (ι ⊕ PUnit.{1}) ℚ :=
    fromBlocks 1 (Matrix.of fun i _ => -w i) 0 1
  have hk : M.submatrix σ σ * U = fromBlocks (e.map (Int.cast : ℤ → ℚ)) 0
      (Matrix.of fun _ j => (l j : ℚ))
      (Matrix.of fun _ _ => (g : ℚ) - ∑ i, (l i : ℚ) * w i) := by
    rw [show M.submatrix σ σ = fromBlocks (e.map (Int.cast : ℤ → ℚ))
      (Matrix.of fun i _ => (l i : ℚ)) (Matrix.of fun _ j => (l j : ℚ))
      (Matrix.of fun _ _ => (g : ℚ)) by ext (i | i) (j | j) <;> rfl, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    · ext i j
      have h := congrFun hw i
      simp only [mulVec, dotProduct] at h
      simp only [map_apply] at h
      simp [Matrix.mul_apply]
      linear_combination -h
    · ext i j
      simp [Matrix.mul_apply, add_comm, sub_eq_add_neg]
  have h := congrArg Matrix.det hk
  rw [det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂] at h
  simp only [hM, U, det_fromBlocks_zero₂₁, det_one, mul_one, ← Int.cast_det, det_unique, of_apply,
    Matrix.one_apply_eq] at h
  rw [h, mul_comm]

/-- **The sum as a function of the framing of the last knot.** -/
theorem formulaSum_consMatrix_sub (he : e.IsSymm) (g g' : ℤ) (ζ : Finset (Option ι) → ℚ) :
    formulaSum (consMatrix e l g) ζ = formulaSum (consMatrix e l g') ζ +
      ((g : ℚ) - g') * formulaSum e (fun J => ζ (J.map Function.Embedding.some)) -
      (e.det : ℚ) * ((g : ℚ) - g') * ((g : ℚ) + g' - 2 * ∑ i, (l i : ℚ) * w i) / 24 := by
  set A := blowDownMatrix e l 1 with hA
  set φ := algebraMap ℚ (SquareZeroRing ι)
  set y : ι → SquareZeroRing ι := squareZeroVar
  obtain ⟨H, hH⟩ := exists_resolvent (R := SquareZeroRing ι) squareZeroVar_mul_self
    (e.map (Int.cast : ℤ → SquareZeroRing ι))
  simp only [Matrix.map_apply] at hH
  set v : ι → SquareZeroRing ι := fun i => (l i : SquareZeroRing ι) + ∑ k, H i k * y k * l k
  have hv : ∀ i, v i = (l i : SquareZeroRing ι) + ∑ k, (e i k : SquareZeroRing ι) * y k * v k := by
    intro i
    refine congrArg ((l i : SquareZeroRing ι) + ·) ?_
    simp only [v, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hH i k, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
  have hlH := sum_mul_solution he l hv hH
  set G := ∑ k, (l k : SquareZeroRing ι) * y k * v k with hG
  have hser : ∀ a : ℤ, ∑ J : Finset ι, (∏ i ∈ J, y i) *
      φ ((figureEightOn (consMatrix e l a) J.insertNone : ℤ) : ℚ) =
        ((a : SquareZeroRing ι) + G) ^ 2 + 1 + 2 * ∑ i, y i * H i i * v i ^ 2 := fun a => by
    simp only [φ, map_intCast]
    exact (sum_prod_mul_figureEightOn_bordered l a squareZeroVar_mul_self hv hH hlH).2
  have hdet : (1 - diagonal y * A.map (Int.cast : ℤ → SquareZeroRing ι)).det =
      (1 - diagonal y * e.map (Int.cast : ℤ → SquareZeroRing ι)).det * (1 + G) := by
    rw [hA, det_one_sub_mul_blowDownMatrix y (fun i => y i * v i) e l 1 fun i => ?_]
    · simp only [hG, Int.cast_one, one_mul, mul_assoc]
    · conv_lhs => rw [hv i]
      simp only [mul_assoc]
  set c := ((g : ℚ) - g') * ((g : ℚ) + g' - 2) with hc
  set d := 2 * ((g : ℚ) - g') with hd
  have hconst : ∀ a : ℚ, ∑ J : Finset ι, (∏ i ∈ J, y i) * φ (if J = ∅ then a else 0) = φ a :=
    fun a => by simp [apply_ite φ]
  have hzero : (∑ S, (∏ i ∈ S, y i) * φ ((-1) ^ S.card * (principalMinor e S : ℚ))) *
        (∑ J, (∏ i ∈ J, y i) * φ ((figureEightOn (consMatrix e l g) J.insertNone : ℚ) -
          (figureEightOn (consMatrix e l g') J.insertNone : ℚ) - if J = ∅ then c else 0)) +
      (∑ S, (∏ i ∈ S, y i) * φ ((-1) ^ S.card * (principalMinor A S : ℚ))) *
        (∑ J, (∏ i ∈ J, y i) * φ (if J = ∅ then -d else 0)) = 0 := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, hser, hconst]
    rw [sum_prod_mul_principalMinor, sum_prod_mul_principalMinor, hdet, hc, hd]
    simp only [φ, map_mul, map_sub, map_add, map_neg, map_intCast, map_ofNat]
    ring
  have hsum := sum_compl_mul_add_eq_zero _ _ _ _ hzero
  have hsign : ∀ J : Finset ι, ((-1 : ℚ)) ^ Fintype.card ι * (-1) ^ Jᶜ.card = (-1) ^ J.card := by
    intro J
    rw [← Finset.card_add_card_compl J, ← pow_add, add_assoc, pow_add, ← two_mul, pow_mul]
    simp
  have hbase : ∑ J : Finset ι, (-1) ^ J.card * (principalMinor e Jᶜ : ℚ) *
      ((figureEightOn (consMatrix e l g) J.insertNone : ℚ) -
        (figureEightOn (consMatrix e l g') J.insertNone : ℚ)) =
      c * (e.det : ℚ) + d * (A.det : ℚ) := by
    rw [← sub_eq_zero]
    refine Eq.trans ?_ ((congrArg ((-1 : ℚ) ^ Fintype.card ι * ·) hsum).trans (mul_zero _))
    simp only [mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← mul_assoc, hsign, mul_add, mul_ite, mul_zero]
    simp [principalMinor_univ]
    ring
  have hdA : (A.det : ℚ) = (1 - ∑ i, (l i : ℚ) * w i) * e.det := by
    have h := det_consMatrix (Or.inl rfl : (1 : ℤ) = 1 ∨ _) e l
    rw [one_mul] at h
    simpa [hA, h] using det_consMatrix_eq_mul hw 1
  have hsub : ∀ J : Finset ι, figureEightOn (consMatrix e l g) (J.map Function.Embedding.some) =
      figureEightOn (consMatrix e l g') (J.map Function.Embedding.some) := fun J => by
    refine congrArg figureEightLinking (Matrix.ext fun a b => ?_)
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1
      ((J.map Function.Embedding.some).equivFin.symm a).2
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1
      ((J.map Function.Embedding.some).equivFin.symm b).2
    simp only [submatrix_apply, ← hi, ← hj]
    rfl
  have hmap : ∀ J : Finset ι, figureEightOn (consMatrix e l g') (J.map Function.Embedding.some) =
      figureEightOn e J := fun J => by
    rw [figureEightOn_eq_figureEightLinking _ _
      (J.equivFin.symm.trans (Equiv.ofBijective
        (fun i : J => (⟨some i.1, Finset.mem_map_of_mem _ i.2⟩ :
          {o // o ∈ J.map Function.Embedding.some}))
        ⟨fun i j h => Subtype.ext (Option.some_injective _ (congrArg Subtype.val h)), fun o => by
          obtain ⟨i, hi, ho⟩ := Finset.mem_map.1 o.2
          exact ⟨⟨i, hi⟩, Subtype.ext ho⟩⟩))]
    rfl
  have hminor : ∀ J : Finset ι,
      ((consMatrix (e.submatrix (Subtype.val : {i // i ∉ J} → ι) Subtype.val)
        (fun i => l i.val) g).det : ℚ) =
      ((consMatrix (e.submatrix (Subtype.val : {i // i ∉ J} → ι) Subtype.val)
        (fun i => l i.val) g').det : ℚ) + ((g : ℚ) - g') * principalMinor e Jᶜ := fun J => by
    rw [det_consMatrix_sub _ _ g g', det_compl]
    push_cast
    rfl
  rw [formulaSum, Finset.sum_filter, sum_finset_option, formulaSum, Finset.sum_filter,
    sum_finset_option, formulaSum_eq_sum e]
  simp only [Finset.map_nonempty, det_compl_map_some_eq, det_compl_insertNone, Finset.card_map,
    Finset.card_insertNone, Finset.insertNone_nonempty, if_true, hsub, hminor]
  rw [← sub_eq_zero]
  generalize hq : ∑ i, (l i : ℚ) * w i = q at hdA ⊢
  have hL : ∀ J : Finset ι, ∀ a : ℤ, (principalMinor e Jᶜ : ℚ) * (ζ J.insertNone +
      (-1) ^ (J.card + 1) * (figureEightOn (consMatrix e l a) J.insertNone : ℚ) / 24) =
        (principalMinor e Jᶜ : ℚ) * ζ J.insertNone - (-1) ^ J.card * (principalMinor e Jᶜ : ℚ) *
          (figureEightOn (consMatrix e l a) J.insertNone : ℚ) / 24 := fun J a => by ring
  simp only [hL, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [mul_sub, Finset.sum_sub_distrib] at hbase
  simp only [add_mul, ite_add_zero, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero,
    mul_assoc, hmap]
  rw [hdA, hc, hd] at hbase
  linear_combination (norm := ring_nf) (-1 / 24 : ℚ) * hbase

end FurtherProofs.RationalSurgery.Lescop

end

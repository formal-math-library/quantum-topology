/-
The algebra of a unit step of surgery on a knot, for Lescop's formula.
-/
import Canon.Casson.Walker
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Lescop.BlowDown
import Canon.Lemmas.Lescop.FormulaInvariance
import Canon.Lemmas.NumberTheory.DedekindInverse
import Canon.Lemmas.TorusBundle.Exponent

/-!
# A unit step of surgery

A knot with linking numbers `l` to a link with linking matrix `e`, where `e w = l` and `q = l w`,
adds to Lescop's sum a quadratic function of its framing `g`: with `r = g - q` it is
`A + r F - r ^ 2 det e / 24`, for a number `A` and the sum `F` of the link.  The determinant is
`r det e` and the signature changes by the sign of `r`.  With Dedekind reciprocity the change of
`2 F(L) / det E` under a change of the framing is the jump in Walker's surgery formula.

## Main results

* `Lescop.surgeryJump_unit`: Walker's jump for a slope `(m, 1)` without Dedekind sums.
* `Lescop.formulaSum_consMatrix_sub`: the sum as a function of the framing.
* `Lescop.two_mul_div_sub_eq_surgeryJump`: the unit step.
-/

noncomputable section

namespace Lescop

open Finset Matrix
open Casson.IsWalkerInvariant (surgeryJump signedDedekindSum)

/-! ### Walker's jump -/

/-- **Walker's jump for a slope `(m, 1)`,** by Dedekind reciprocity, with `r = m - y₁ / y₂`. -/
theorem surgeryJump_unit {x y : ℤ × ℤ} (hxy : Casson.IsWalkerInvariant.bracket x y = 1)
    (hy : y.2 ≠ 0) {m : ℤ}
    (hm : m * y.2 - y.1 ≠ 0) {δ : ℕ} (hδ : δ ≠ 0) (Γ : ℚ) {r : ℚ}
    (hr : r = (m : ℚ) - (y.1 : ℚ) / y.2) :
    surgeryJump x y (m, 1) δ Γ = ((((δ : ℚ) ^ 2 - 1) / 12 + Γ) / ((δ : ℚ) * y.2) ^ 2 / r) +
      (SignType.sign r : ℚ) / 4 - r / 12 - (1 + 1 / (y.2 : ℚ) ^ 2) / (12 * r) := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [Casson.IsWalkerInvariant.bracket] at hxy hy hm hr
  set p : ℤ := m * y₂ - y₁ with hp
  have hrel : (x₁ - m * x₂) * y₂ + x₂ * p = 1 := by linear_combination hxy
  have hyq : (y₂ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hy
  have hrp : r = (p : ℚ) / y₂ := by rw [hr, hp]; push_cast; field_simp
  have hsr : (SignType.sign r : ℚ) = (Int.sign (p * y₂) : ℚ) := by
    rw [hrp]
    rcases lt_trichotomy 0 (p * y₂) with h | h | h
    · have hpos : 0 < (p : ℚ) / y₂ := div_pos_iff.2 (mod_cast mul_pos_iff.1 h)
      simp [sign_pos hpos, Int.sign_eq_one_of_pos h]
    · exact absurd h.symm (mul_ne_zero hm hy)
    · have hneg : (p : ℚ) / y₂ < 0 := div_neg_iff.2 (mod_cast mul_neg_iff.1 h)
      simp [sign_neg hneg, Int.sign_eq_neg_one_of_neg h]
  have hodd : ∀ h k : ℤ, dedekindSum (Int.sign k * h) k.natAbs =
      (Int.sign k : ℚ) * dedekindSum h k.natAbs := fun h k => by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [Int.sign_eq_neg_one_of_neg hk, dedekindSum_neg]
    · simp [dedekindSum]
    · simp [Int.sign_eq_one_of_pos hk]
  have hmod : ∀ a b c k : ℤ, a * b + c * k = 1 → a * b ≡ 1 [ZMOD (k.natAbs : ℤ)] :=
    fun a b c k h => Int.modEq_iff_dvd.2 ((Int.natAbs_dvd).2 ⟨c, by linear_combination -h⟩)
  have hy₁ := dedekindSum_eq_of_mul_modEq_one (hmod (x₁ - m * x₂) y₂ x₂ p hrel)
  have hy₂ := dedekindSum_eq_of_mul_modEq_one
    (hmod x₂ p (x₁ - m * x₂) y₂ (by linear_combination hrel))
  have key := dedekindSum_sign_reciprocity hm hy ⟨x₂, x₁ - m * x₂, by linear_combination hrel⟩
  rw [hodd, hodd] at key
  have hneg : y₁ - y₂ * m = -p := by rw [hp]; ring
  simp only [surgeryJump, Casson.IsWalkerInvariant.bracket, signedDedekindSum, mul_zero,
    mul_one, zero_sub, one_mul,
    hneg, Int.natAbs_neg, Int.sign_neg, dedekindSum_neg, Int.cast_neg,
    mul_comm x₂ m, hy₁, hy₂, hrp]
  simp only [zero_mul, sub_zero, Int.cast_one, ← hp]
  rw [← hrp, hsr, hrp]
  have hpq : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hδq : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hδ
  field_simp at key ⊢
  linear_combination (-4 * (δ : ℚ) ^ 2) * key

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

/-- The signature of the bordered matrix. -/
theorem signature_consMatrix (he : e.IsSymm) (g : ℤ) :
    ((consMatrix e l g).map (Int.cast : ℤ → ℝ)).signature =
      (e.map (Int.cast : ℤ → ℝ)).signature + SignType.sign ((g : ℚ) - ∑ i, (l i : ℚ) * w i) := by
  let σ : Fin 1 ⊕ ι ≃ Option ι :=
    (Equiv.sumCongr (Equiv.ofUnique _ PUnit.{1}) (Equiv.refl ι)).trans
      ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit.{0} ι).symm)
  have hwr : e.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => ((w i : ℚ) : ℝ)) = fun i => (l i : ℝ) := by
    funext i
    have h := congrArg (Rat.cast : ℚ → ℝ) (congrFun hw i)
    simpa [mulVec, dotProduct] using h
  have h := signature_fromBlocks_of_mulVec_eq he.isHermitian_map_intCast (g : ℝ) hwr
  rw [signature_const_fin_one] at h
  rw [← signature_submatrix_equiv σ,
    show ((consMatrix e l g).map (Int.cast : ℤ → ℝ)).submatrix σ σ =
      fromBlocks (Matrix.of fun _ _ => (g : ℝ)) (Matrix.of fun _ j => (l j : ℝ))
        (Matrix.of fun i _ => (l i : ℝ)) (e.map (Int.cast : ℤ → ℝ)) by
      ext (i | i) (j | j) <;> rfl, h, add_comm]
  congr 1
  have hcast : (g : ℝ) - (fun i => (l i : ℝ)) ⬝ᵥ (fun i => ((w i : ℚ) : ℝ)) =
      (((g : ℚ) - ∑ i, (l i : ℚ) * w i : ℚ) : ℝ) := by simp [dotProduct]
  rw [hcast]
  rcases lt_trichotomy ((g : ℚ) - ∑ i, (l i : ℚ) * w i) 0 with hs | hs | hs
  · rw [if_neg (not_lt.2 (Rat.cast_nonpos.2 hs.le)), if_pos (Rat.cast_lt_zero.2 hs), sign_neg hs]
    simp
  · simp [hs]
  · rw [if_pos (Rat.cast_pos.2 hs), sign_pos hs]
    simp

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

/-- **The unit step.**  With `y₁ / y₂ = q - f`, `d = δ |y₂|` and
`Γ = d ^ 2 (2 A / det e + 1 / 12) + 1 / 12`, where the sum at framing `f` is
`A + r F - r ^ 2 det e / 24` for `r = f - q`, changing the framing to `f + m` changes
`2 F / det` by Walker's jump for the slope `(m, 1)`. -/
theorem two_mul_div_sub_eq_surgeryJump (he : e.IsSymm) (hD : e.det ≠ 0) (f m : ℤ)
    (hdet : (consMatrix e l (f + m)).det ≠ 0) (ζ : Finset (Option ι) → ℚ) {A : ℚ}
    (hA : formulaSum (consMatrix e l f) ζ =
      A + ((f : ℚ) - ∑ i, (l i : ℚ) * w i) *
          formulaSum e (fun J => ζ (J.map Function.Embedding.some)) -
        ((f : ℚ) - ∑ i, (l i : ℚ) * w i) ^ 2 * (e.det : ℚ) / 24)
    {x y : ℤ × ℤ} {δ : ℕ} (hδ : δ ≠ 0) (hxy : Casson.IsWalkerInvariant.bracket x y = 1)
    (hy : y.2 ≠ 0)
    (hyq : (y.1 : ℚ) / y.2 = (∑ i, (l i : ℚ) * w i) - f) {Γ : ℚ}
    (hΓ : Γ = ((δ : ℚ) * y.2) ^ 2 * (2 * A / e.det + 1 / 12) + 1 / 12) :
    2 * (formulaSum (consMatrix e l (f + m)) ζ + ((consMatrix e l (f + m)).det : ℚ) *
          (((consMatrix e l (f + m)).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8) /
        ((consMatrix e l (f + m)).det : ℚ) -
      2 * (formulaSum e (fun J => ζ (J.map Function.Embedding.some)) +
          (e.det : ℚ) * ((e.map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8) / (e.det : ℚ) =
      surgeryJump x y (m, 1) δ Γ := by
  set q := ∑ i, (l i : ℚ) * w i with hq
  have hDq : (e.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD
  have hdq : ((consMatrix e l (f + m)).det : ℚ) = ((f : ℚ) + m - q) * e.det := by
    rw [det_consMatrix_eq_mul hw, hq]; push_cast; rfl
  have hr : ((f : ℚ) + m - q) ≠ 0 := fun h0 =>
    Int.cast_ne_zero.2 hdet (hdq.trans (by rw [h0, zero_mul]))
  have hrr : ((f : ℚ) + m - q) = (m : ℚ) - (y.1 : ℚ) / y.2 := by rw [hyq]; ring
  have hm : m * y.2 - y.1 ≠ 0 := fun h0 => by
    refine hr ?_
    rw [hrr, show (y.1 : ℚ) = m * y.2 from mod_cast (sub_eq_zero.1 h0).symm,
      mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 hy), sub_self]
  rw [surgeryJump_unit hxy hy hm hδ Γ hrr, formulaSum_consMatrix_sub hw he (f + m) f ζ, hA,
    hdq, signature_consMatrix hw he, hΓ, ← hq]
  generalize (e.det : ℚ) = D at hDq ⊢
  push_cast
  have hyq' : (y.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hy
  have hδq : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hδ
  field_simp
  ring

end Lescop

end

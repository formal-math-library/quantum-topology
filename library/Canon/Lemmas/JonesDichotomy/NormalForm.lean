import Canon.Lemmas.JonesCounting.Coordinates
import Canon.Lemmas.JonesCounting.ExactValue
import Canon.Lemmas.JonesDichotomy.GenericPlat
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The normal form of the generic path model

With `z = A⁻²` (the square root of the variable of the Jones polynomial) and the loop value
`δ = -z - z⁻¹`, the matrices of the letters of a braid word in the generic path model are
normalised so that no power of `A` is left: `N₊ = 1 + z e_i = A⁻¹ σ_i` for a positive letter
and `N₋ = -z² - z e_i = -A⁻³ σ_i⁻¹` for a negative one. The plat formula then gives the Jones
polynomial of the plat closure of a word whose strands come back to their positions as a
function of `z` alone, at every `z` that is not a root of unity.

## Main definitions

* `JonesRep.Generic.normLetter`, `JonesRep.Generic.normWordMatrix`: the normal form of the
  matrix of a letter and of a word.
* `JonesRep.Generic.platScalar`: the factor between the Jones polynomial of the plat closure and
  the entry of the normal form at the zigzag walk.

## Main statements

* `JonesRep.Generic.wordMatrix_eq_smul_normWordMatrix`: the matrix of a word is its normal form
  times `A` for each positive letter and `-A³` for each negative letter.
* `JonesRep.Generic.eval₂_jones_platClosure_platOrientation_norm`: the plat formula in the
  normal form.
* `JonesRep.Generic.map_eval₂_jones_platClosure_eq`: the same for the image in `ℂ` of the value
  in a field `K`, under a map `K →+* ℂ` that sends the point to a number that is no root of
  unity.
-/

namespace JonesRep.Generic

open Matrix JonesApproximation JonesCounting LinkPoly LaurentPolynomial

variable {K : Type*} [Field K]

/-! ### The normal form -/

/-- The normal form of the matrix of a letter of a braid word in the generic path model at
`z = A⁻²`: `1 + z e_i` for a positive letter and `-z² - z e_i` for a negative one. -/
def normLetter (z : K) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool) :
    Matrix (Path r n ℓ) (Path r n ℓ) K :=
  if x.2 then 1 + z • tl (-z - z⁻¹) r n ℓ x.1 else -(z ^ 2 • 1) - z • tl (-z - z⁻¹) r n ℓ x.1

/-- The normal form of the matrix of a braid word: the product of the normal forms of its
letters, the first letter leftmost. -/
def normWordMatrix (z : K) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Path r n ℓ) (Path r n ℓ) K :=
  (w.map (normLetter z r n ℓ)).prod

/-- The normal form of a word with a first letter is the normal form of the letter times the
normal form of the rest. -/
theorem normWordMatrix_cons (z : K) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) :
    normWordMatrix z r n ℓ (x :: w) = normLetter z r n ℓ x * normWordMatrix z r n ℓ w := by
  unfold normWordMatrix
  rw [List.map_cons, List.prod_cons]

/-- The loop value of a unit `A` in terms of `z = A⁻²`: it is `-z - z⁻¹`. -/
theorem loop_eq_neg_sub_inv (A : Kˣ) :
    loop A = -((A⁻¹ : Kˣ) : K) ^ 2 - (((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ := by
  have hinv : (((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ = (A : K) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_inv]
  rw [hinv]
  unfold loop
  ring

/-- The matrix of a letter is its normal form times `A` for a positive letter and `-A³` for a
negative letter. -/
theorem letterMatrix_eq_smul_normLetter (A : Kˣ) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool) :
    letterMatrix A r n ℓ x =
      (if x.2 then (A : K) else -(A : K) ^ 3) • normLetter (((A⁻¹ : Kˣ) : K) ^ 2) r n ℓ x := by
  have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := by simp
  have h1 : (A : K) * ((A⁻¹ : Kˣ) : K) ^ 2 = ((A⁻¹ : Kˣ) : K) := by
    linear_combination ((A⁻¹ : Kˣ) : K) * hab
  have h2 : (A : K) ^ 3 * (((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 = ((A⁻¹ : Kˣ) : K) := by
    linear_combination
      (((A : K) * ((A⁻¹ : Kˣ) : K)) ^ 2 + (A : K) * ((A⁻¹ : Kˣ) : K) + 1) * ((A⁻¹ : Kˣ) : K) * hab
  have h3 : (A : K) ^ 3 * ((A⁻¹ : Kˣ) : K) ^ 2 = (A : K) := by
    linear_combination ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * (A : K) * hab
  unfold letterMatrix normLetter
  rw [← loop_eq_neg_sub_inv]
  rcases x with ⟨i, f⟩
  cases f
  · simp only [Bool.false_eq_true, if_false]
    rw [smul_sub, smul_neg, smul_smul, smul_smul, neg_mul, neg_mul, h2, h3]
    module
  · simp only [if_true]
    rw [smul_add, smul_smul, h1]

/-- **The matrix of a word and its normal form.** The matrix of a word in the generic path
model at the unit `A` is its normal form at `z = A⁻²` times `A` for each positive letter and
`-A³` for each negative letter. -/
theorem wordMatrix_eq_smul_normWordMatrix (A : Kˣ) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix A r n ℓ w =
      ((A : K) ^ (w.countP fun x => x.2) * (-(A : K) ^ 3) ^ (w.countP fun x => !x.2)) •
        normWordMatrix (((A⁻¹ : Kˣ) : K) ^ 2) r n ℓ w := by
  induction w with
  | nil =>
    rw [wordMatrix_nil, List.countP_nil, List.countP_nil, pow_zero, pow_zero, one_mul, one_smul]
    rfl
  | cons x w ih =>
    rw [wordMatrix_cons, normWordMatrix_cons, ih, letterMatrix_eq_smul_normLetter,
      smul_mul_smul_comm, List.countP_cons, List.countP_cons]
    congr 1
    rcases x with ⟨i, f⟩
    cases f
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true, add_zero, pow_succ]
      ring
    · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false, add_zero, pow_succ]
      ring

/-! ### The plat formula in the normal form -/

/-- The factor between the Jones polynomial of the oriented plat closure of a word on `2 n`
strands, letters written as numbers, at `t ^ (1 / 2) = z`, and the entry of the normal form of
its matrix at the zigzag walk: with `T` positive and `F` negative letters and the exponent `E`
of the pass `JonesCounting.phaseExponent` at `r = 3`, it is
`(-1) ^ T z ^ (E / 2 - 2 T - 6 F) δ ^ (n - 1)`. -/
def platScalar (z : K) (n : ℕ) (W : List (ℕ × Bool)) : K :=
  (-1) ^ (W.countP fun x => x.2) * z ^ (phaseExponent 3 n W / 2) *
    z⁻¹ ^ (2 * (W.countP fun x => x.2) + 6 * (W.countP fun x => !x.2)) * (-z - z⁻¹) ^ (n - 1)

/-- A power with the number of the elements of a list that satisfy a condition as its exponent
is a product over the places of the list. -/
private theorem pow_countP_eq_prod {α M : Type*} [CommMonoid M] (x : M) (p : α → Bool)
    (l : List α) : x ^ l.countP p = ∏ c : Fin l.length, if p (l.get c) then x else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, pow_add, ih]
    change _ = ∏ c : Fin (l.length + 1), if p ((a :: l).get c) then x else 1
    rw [Fin.prod_univ_succ, mul_comm]
    congr 1
    change x ^ (if p a = true then 1 else 0) = if p a = true then x else 1
    cases p a <;> simp

/-- A power of an element of a commutative group with the negative of a sum of integers as its
exponent is a product. -/
private theorem zpow_neg_sum_eq_prod {ι G : Type*} [CommGroup G] (s : Finset ι) (y : G)
    (f : ι → ℤ) : y ^ (-∑ i ∈ s, f i) = ∏ i ∈ s, y ^ (-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_add, _root_.zpow_add, ih]

/-- The scalar of one crossing of a plat closure: for a letter with the flag `f` and the bit
`b` that tells whether the strand leaves the crossing at both of its ends `0` and `1` or at
neither, the unit `(-A³) ^ (-sign)` of the crossing times the factor `A` or `-A³` of the letter
is the factor of the letter in `platScalar` at `z = A⁻²`. -/
private theorem crossing_scalar (A : Kˣ) (f b : Bool) :
    (((-A ^ 3) ^ (-(if (b != f) = true then (1 : ℤ) else -1)) : Kˣ) : K) *
        ((if f = true then (A : K) else 1) * if (!f) = true then -(A : K) ^ 3 else 1) =
      (if f = true then (-1 : K) else 1) *
          (((A⁻¹ : Kˣ) : K) ^ 2) ^ (crossingExponent 3 f b / 2) *
        ((if f = true then ((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) ^ 2 else 1) *
          if (!f) = true then ((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) ^ 6 else 1) := by
  have ha : (A : K) ≠ 0 := A.ne_zero
  have hinv : ((A⁻¹ : Kˣ) : K) = (A : K)⁻¹ := Units.val_inv_eq_inv_val A
  have hu : (((-A ^ 3 : Kˣ) : K)) = -(A : K) ^ 3 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val]
  cases f <;> cases b
  · change (((-A ^ 3) ^ (-(-1 : ℤ)) : Kˣ) : K) * (1 * -(A : K) ^ 3) =
      1 * (((A⁻¹ : Kˣ) : K) ^ 2) ^ 3 * (1 * ((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) ^ 6)
    rw [neg_neg, zpow_one, hu, hinv]
    field_simp
  · change (((-A ^ 3) ^ (-(1 : ℤ)) : Kˣ) : K) * (1 * -(A : K) ^ 3) =
      1 * (((A⁻¹ : Kˣ) : K) ^ 2) ^ 6 * (1 * ((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) ^ 6)
    rw [_root_.zpow_neg, zpow_one, Units.val_inv_eq_inv_val, hu, hinv]
    field_simp
  · change (((-A ^ 3) ^ (-(1 : ℤ)) : Kˣ) : K) * ((A : K) * 1) =
      -1 * (((A⁻¹ : Kˣ) : K) ^ 2) ^ 3 * (((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) ^ 2 * 1)
    rw [_root_.zpow_neg, zpow_one, Units.val_inv_eq_inv_val, hu, hinv]
    field_simp
  · change (((-A ^ 3) ^ (-(-1 : ℤ)) : Kˣ) : K) * ((A : K) * 1) =
      -1 * (((A⁻¹ : Kˣ) : K) ^ 2) ^ 0 * (((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) ^ 2 * 1)
    rw [neg_neg, zpow_one, hu, hinv]
    field_simp

/-- **The plat formula in the normal form.** Let `A` be a unit of a field, `z = A⁻²`, and let
the weights `λ_1, …, λ_{r-1}` of the generic path model at `δ = -A² - A⁻²` not vanish. For a
braid word `w` on `2n` strands, `1 ≤ n` and `2n < r`, whose strands come back to their
positions, the Jones polynomial of the plat closure with the orientation
`Braid.platOrientation`, evaluated with `z` as the square root of the variable, is `platScalar`
times the entry at the zigzag walk of the normal form of the matrix of `w`. -/
theorem eval₂_jones_platClosure_platOrientation_norm (A : Kˣ) {r n : ℕ} (hn : 1 ≤ n)
    (hr : 2 * n < r) (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0)
    (w : List (Fin (2 * n - 1) × Bool)) (h : Braid.platPerm (w.map fun x => x.1.val) = 1) :
    eval₂ (Int.castRingHom K) (A⁻¹ ^ 2)
        (jones (Braid.platClosure n w) (Braid.platOrientation w h)) =
      platScalar (((A⁻¹ : Kˣ) : K) ^ 2) n (natWord w) *
        normWordMatrix (((A⁻¹ : Kˣ) : K) ^ 2) r (2 * n) 1 w
          (zigzag r n (by omega)) (zigzag r n (by omega)) := by
  have hT : (natWord w).countP (fun x => x.2) = w.countP fun x => x.2 := by
    unfold natWord
    rw [List.countP_map]
    rfl
  have hF : (natWord w).countP (fun x => !x.2) = w.countP fun x => !x.2 := by
    unfold natWord
    rw [List.countP_map]
    rfl
  -- the exponent of the pass, as a sum over the crossings
  have hE : phaseExponent 3 n (natWord w) / 2 =
      ∑ c : Fin w.length, crossingExponent 3 (w.get c).2
        ((Braid.platOrientation w h).out (c, 0) == (Braid.platOrientation w h).out (c, 1)) / 2 := by
    have h2 : ∀ f b : Bool, crossingExponent 3 f b = 2 * (crossingExponent 3 f b / 2) := by
      intro f b
      cases f <;> cases b <;> rfl
    rw [phaseExponent_natWord 3 w h, Finset.sum_congr rfl fun c _ => h2 _ _, ← Finset.mul_sum,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  -- the unit of the writhe, as a product over the crossings
  have hwr : (((-A ^ 3) ^ (-(Braid.platClosure n w).writhe (Braid.platOrientation w h)) : Kˣ) :
      K) = ∏ c : Fin w.length,
        (((-A ^ 3) ^ (-(if (((Braid.platOrientation w h).out (c, 0) ==
          (Braid.platOrientation w h).out (c, 1)) != (w.get c).2) = true then (1 : ℤ)
            else -1)) : Kˣ) : K) := by
    have e : (-A ^ 3) ^ (-(Braid.platClosure n w).writhe (Braid.platOrientation w h)) =
        ∏ c : Fin w.length, (-A ^ 3) ^
          (-(Braid.platClosure n w).sign (Braid.platOrientation w h) c) :=
      zpow_neg_sum_eq_prod Finset.univ _ _
    rw [e, Units.coe_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold Diagram.PD.sign
    rw [Braid.PlatModel.oddOver_platClosure]
  -- the scalars of the two sides
  have hscal : (((-A ^ 3) ^ (-(Braid.platClosure n w).writhe (Braid.platOrientation w h)) : Kˣ) :
        K) * ((A : K) ^ (w.countP fun x => x.2) * (-(A : K) ^ 3) ^ (w.countP fun x => !x.2)) =
      (-1) ^ (w.countP fun x => x.2) *
          (((A⁻¹ : Kˣ) : K) ^ 2) ^ (phaseExponent 3 n (natWord w) / 2) *
        (((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ ^ 2) ^ (w.countP fun x => x.2) *
          ((((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ ^ 6) ^ (w.countP fun x => !x.2)) := by
    rw [hwr, hE, ← Finset.prod_pow_eq_pow_sum, pow_countP_eq_prod, pow_countP_eq_prod,
      pow_countP_eq_prod, pow_countP_eq_prod, pow_countP_eq_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => crossing_scalar A _ _
  rw [eval₂_jones_platClosure A hn hr hw, wordMatrix_eq_smul_normWordMatrix, Matrix.smul_apply,
    smul_eq_mul, loop_eq_neg_sub_inv]
  unfold platScalar
  rw [hT, hF]
  linear_combination ((-((A⁻¹ : Kˣ) : K) ^ 2 - (((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) ^ (n - 1) *
    normWordMatrix (((A⁻¹ : Kˣ) : K) ^ 2) r (2 * n) 1 w
      (zigzag r n (by omega)) (zigzag r n (by omega))) * hscal

/-- **The plat formula in the normal form, through a map to `ℂ`.** Let `φ` map a field `K` to
`ℂ` and let the image `z` of the unit `s` be no root of unity. For a braid word `w` on `2n`
strands, `1 ≤ n` and `2n < r`, whose strands come back to their positions, the image of the
value at `t ^ (1 / 2) = s` of the Jones polynomial of the plat closure with the orientation
`Braid.platOrientation` is `platScalar` at `z` times the entry at the zigzag walk of the normal
form at `z` of the matrix of `w`. -/
theorem map_eval₂_jones_platClosure_eq {K : Type*} [Field K] (φ : K →+* ℂ) (s : Kˣ)
    (hz : ∀ m : ℕ, 0 < m → φ s ^ m ≠ 1) {r n : ℕ} (hn : 1 ≤ n) (hr : 2 * n < r)
    (w : List (Fin (2 * n - 1) × Bool)) (h : Braid.platPerm (w.map fun x => x.1.val) = 1) :
    φ (eval₂ (Int.castRingHom K) s (jones (Braid.platClosure n w) (Braid.platOrientation w h))) =
      platScalar (φ s) n (natWord w) *
        normWordMatrix (φ s) r (2 * n) 1 w (zigzag r n (by omega)) (zigzag r n (by omega)) := by
  -- a square root of the image of `s`, whose inverse is the unit `A`
  have hz0 : φ s ≠ 0 := (Units.map (φ : K →* ℂ) s).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (φ s) (by norm_num : 0 < 2)
  have hc0 : c ≠ 0 := fun h0 => hz0 (by rw [← hc, h0, zero_pow two_ne_zero])
  set A : ℂˣ := (Units.mk0 c hc0)⁻¹ with hA
  have hAinv : ((A⁻¹ : ℂˣ) : ℂ) = c := by rw [hA, inv_inv, Units.val_mk0]
  have hAz : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = φ s := by rw [hAinv, hc]
  -- the weights do not vanish
  have hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0 := by
    intro j hj _
    refine weight_loop_ne_zero A fun h1 => hz (2 * j) (by omega) ?_
    have hAc : (A : ℂ) * c = 1 := by rw [← hAinv]; simp
    have e : φ s ^ (2 * j) = φ s ^ (2 * j) * (A : ℂ) ^ (4 * j) := by rw [h1, mul_one]
    rw [e, ← hc, ← pow_mul, show 2 * (2 * j) = 4 * j by ring, ← mul_pow, mul_comm c, hAc, one_pow]
  -- the image of the value is the value at the image of the unit
  have hmap := JonesCounting.map_eval₂ (Int.castRingHom K) φ s
    (jones (Braid.platClosure n w) (Braid.platOrientation w h))
  have e1 : φ.comp (Int.castRingHom K) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have e2 : Units.map (φ : K →* ℂ) s = A⁻¹ ^ 2 := by
    ext
    rw [Units.coe_map, Units.val_pow_eq_pow_val, hAz]
    rfl
  rw [e1, e2] at hmap
  have hb := eval₂_jones_platClosure_platOrientation_norm A hn hr hw w h
  rw [hAz] at hb
  exact hmap.trans hb

end JonesRep.Generic

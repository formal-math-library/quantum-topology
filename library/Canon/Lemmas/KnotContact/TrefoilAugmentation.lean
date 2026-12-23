import Canon.Lemmas.AlgebraicSet.Hypersurface
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.KnotContact.TrefoilPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The augmentation polynomial of the two-strand trefoil

For `σ³` on two strands the equations of an augmentation reduce, in the value `y` of the cord from
the second strand to the first, to `c y² + μ y + 1 - V μ = 0` and `(c + μ²) y + U - V μ² = 0`,
`c = λ μ³ V / U`. Eliminating `y` gives the polynomial of the trefoil, and every zero of it with
`c + μ² ≠ 0` is augmentable.
-/

noncomputable section

namespace KnotContact

open NgDGA MvPolynomial

section Equations

variable {R : Type*} [CommRing R]

/-- The three crossings on two strands. -/
def trefoilTwist (R : Type*) [CommRing R] : Twist R (Fin 2) :=
  swapTwist R (p := (0 : Fin 2)) (q := 1) (by decide) *
    (swapTwist R (p := (0 : Fin 2)) (q := 1) (by decide) *
      swapTwist R (p := (0 : Fin 2)) (q := 1) (by decide))

/-- The twist of `σ³` is that of the three crossings. -/
theorem braidTwist_σ_pow_three :
    (braidTwist R 2 (Braid.BraidGroup.σ (n := 2) 0 ^ 3) : Twist R (Fin 2)) = trefoilTwist R := by
  rw [pow_succ', pow_succ', pow_one, map_mul, map_mul, Units.val_mul, Units.val_mul, braidTwist_σ]
  rfl

/-- A character of the cords on two strands is a pair of values. -/
def pairChar (x y : R) : CordAlg R (Fin 2) →ₐ[R] R :=
  FreeAlgebra.lift R fun p => if p.1.1 = 0 then x else y

/-- The pairs of values that augment the twist of `σ³` scaled by `c` on the first strand. -/
theorem augments_trefoilTwist_iff (c μ U V : Rˣ) (x y : R) :
    Augments (augWeight (μ : R) U V 2) (trefoilTwist R * scaleTwist ![c, 1]) (pairChar x y) ↔
      (-((c : R) * y) = x ∧ -(((c⁻¹ : Rˣ) : R) * x) = y) ∧
      ((U : R) - μ = c * ((x * y ^ 2 - 2 * y) * (1 - V * μ) - (1 - x * y) * (V * μ * y)) ∧
        (U : R) * x = c * ((x * y ^ 2 - 2 * y) * x + (1 - x * y) * (1 - V * μ)) ∧
        -((μ : R) * y) = (1 - x * y) * (1 - V * μ) - x * (V * μ * y) ∧
        (U : R) - μ = (1 - x * y) * x + x * (1 - V * μ)) ∧
      (1 - (V : R) * μ = (((U : R) - μ) * (x ^ 2 * y - 2 * x) + U * x * (1 - x * y)) * (c⁻¹ : Rˣ) ∧
        x = ((U : R) - μ) * (1 - x * y) + U * x * y ∧
        -((V : R) * μ * y) = (-((μ : R) * y) * (x ^ 2 * y - 2 * x) + ((U : R) - μ) * (1 - x * y)) *
          (c⁻¹ : Rˣ) ∧
        1 - (V : R) * μ = -((μ : R) * y) * (1 - x * y) + ((U : R) - μ) * y) := by
  have h01 : (⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩ : OffDiag (Fin 2)) ≠
      ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩ := by decide
  have hL : (trefoilTwist R * scaleTwist ![c, 1]).L.map (pairChar x y) =
      Matrix.of ![![(c : R) * (x * y ^ 2 - 2 * y), c * (1 - x * y)], ![1 - x * y, x]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trefoilTwist, Twist.mul_L, swapTwist, scaleTwist, swapMat, swapVal, pairChar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;> ring
  have hR : (trefoilTwist R * scaleTwist ![c, 1]).R'.map (pairChar x y) =
      Matrix.of ![![(x ^ 2 * y - 2 * x) * (c⁻¹ : Rˣ), 1 - x * y],
        ![(1 - x * y) * (c⁻¹ : Rˣ), y]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trefoilTwist, Twist.mul_R', swapTwist, scaleTwist, swapMat, swapVal, pairChar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;> ring
  have hA : (augWeight (μ : R) U V 2).mA.map (pairChar x y) =
      Matrix.of ![![1 - (V : R) * μ, x], ![-((V : R) * μ * y), 1 - V * μ]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Weight.mA, augWeight, weighted, pairChar]
  have hH : (augWeight (μ : R) U V 2).mH.map (pairChar x y) =
      Matrix.of ![![(U : R) - μ, U * x], ![-((μ : R) * y), (U : R) - μ]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Weight.mH, augWeight, weighted, pairChar]
  have hfix : (pairChar x y).comp (trefoilTwist R * scaleTwist ![c, 1]).φ = pairChar x y ↔
      -((c : R) * y) = x ∧ -(((c⁻¹ : Rˣ) : R) * x) = y := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h (FreeAlgebra.ι R ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩)
      have h1 := DFunLike.congr_fun h (FreeAlgebra.ι R ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩)
      simp [trefoilTwist, swapTwist, scaleTwist, swapVal, pairChar] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      ext ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [trefoilTwist, swapTwist, scaleTwist, swapVal, pairChar, h0, h1]
  constructor
  · rintro ⟨hf, hl, hr⟩
    rw [hH, hL, hA, ← Matrix.ext_iff] at hl
    rw [hH, hR, hA, ← Matrix.ext_iff] at hr
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hl hr
    obtain ⟨⟨l0, l1⟩, l2, l3⟩ := hl
    obtain ⟨⟨r0, r1⟩, r2, r3⟩ := hr
    refine ⟨hfix.1 hf, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · linear_combination l0
    · linear_combination l1
    · linear_combination l2
    · linear_combination l3
    · linear_combination r0
    · linear_combination r1
    · linear_combination r2
    · linear_combination r3
  · rintro ⟨hf, ⟨l0, l1, l2, l3⟩, r0, r1, r2, r3⟩
    refine ⟨hfix.2 hf, ?_, ?_⟩
    · rw [hH, hL, hA, ← Matrix.ext_iff]
      simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linear_combination l0
      · linear_combination l1
      · linear_combination l2
      · linear_combination l3
    · rw [hH, hR, hA, ← Matrix.ext_iff]
      simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linear_combination r0
      · linear_combination r1
      · linear_combination r2
      · linear_combination r3

/-- The eliminant of the cord in terms of `c = λ μ³ V / U`. -/
theorem eliminant_eq_zero {c μ U V y : R} (hquad : c * y ^ 2 + μ * y + (1 - V * μ) = 0)
    (hlin : (c + μ ^ 2) * y + (U - V * μ ^ 2) = 0) :
    c * (U - V * μ ^ 2) ^ 2 - μ * (U - V * μ ^ 2) * (c + μ ^ 2) +
      (1 - V * μ) * (c + μ ^ 2) ^ 2 = 0 := by
  linear_combination (c + μ ^ 2) ^ 2 * hquad -
    (c * (c + μ ^ 2) * y - c * (U - V * μ ^ 2) + μ * (c + μ ^ 2)) * hlin

/-- A character that augments the twist of `σ³` gives a root of the eliminant. -/
theorem eliminant_of_augmentable {c μ U V : Rˣ}
    (h : Augmentable (augWeight (μ : R) U V 2) (trefoilTwist R * scaleTwist ![c, 1])) :
    (c : R) * (U - V * μ ^ 2) ^ 2 - μ * (U - V * μ ^ 2) * (c + μ ^ 2) +
      (1 - (V : R) * μ) * (c + μ ^ 2) ^ 2 = 0 := by
  obtain ⟨ε, hε⟩ := h
  obtain ⟨x, y, rfl⟩ : ∃ x y, ε = pairChar x y := by
    refine ⟨ε (FreeAlgebra.ι R ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩),
      ε (FreeAlgebra.ι R ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩), ?_⟩
    ext ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [pairChar]
  obtain ⟨⟨hx, -⟩, ⟨-, -, l2, l3⟩, -⟩ := (augments_trefoilTwist_iff c μ U V x y).1 hε
  subst hx
  have hquad : (c : R) * y ^ 2 + μ * y + (1 - V * μ) = 0 := by linear_combination -l2
  refine eliminant_eq_zero hquad ?_
  linear_combination l3 - ((c : R) * y - μ) * hquad

/-- A root of the eliminant with `c + μ² ≠ 0` is augmentable. -/
theorem augmentable_of_eliminant {K : Type*} [Field K] {c μ U V : Kˣ}
    (hM : (c : K) + (μ : K) ^ 2 ≠ 0)
    (hQ : (c : K) * (U - V * μ ^ 2) ^ 2 - μ * (U - V * μ ^ 2) * (c + μ ^ 2) +
      (1 - (V : K) * μ) * (c + μ ^ 2) ^ 2 = 0) :
    Augmentable (augWeight (μ : K) U V 2) (trefoilTwist K * scaleTwist ![c, 1]) := by
  set M := (c : K) + (μ : K) ^ 2 with hMdef
  set N := (U : K) - V * μ ^ 2 with hN
  obtain ⟨y, hlin⟩ : ∃ y, M * y + N = 0 := ⟨-N / M, by field_simp; ring⟩
  have hquad : (c : K) * y ^ 2 + μ * y + (1 - V * μ) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hM)
    linear_combination hQ + ((c : K) * M * y - c * N + μ * M) * hlin
  have hc : ((c⁻¹ : Kˣ) : K) * c = 1 := c.inv_mul
  -- the common form of the two quadratic equations in `y`
  have hK : (μ : K) ^ 2 * y ^ 2 + (N - μ) * y - (1 - V * μ) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left c.ne_zero
    refine (mul_eq_zero.1 ?_).resolve_left hM
    linear_combination -hQ + (μ : K) ^ 2 * M * hquad + (c * (N - μ) - (μ : K) ^ 3) * hlin
  rw [hMdef, hN] at *
  refine ⟨_, (augments_trefoilTwist_iff c μ U V (-((c : K) * y)) y).2
    ⟨⟨rfl, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · linear_combination y * hc
  · linear_combination hlin + ((c : K) * y - μ) * hquad
  · linear_combination -(c : K) * hK - (c : K) * ((c : K) * y ^ 2 - μ * y + 2) * hquad
  · linear_combination -hquad
  · linear_combination hlin + ((c : K) * y - μ) * hquad
  · linear_combination -hK + (μ : K) * y * hquad -
      y * (((U : K) - μ) * ((c : K) * y ^ 2 + 2) - U * (1 + (c : K) * y ^ 2)) * hc
  · linear_combination -hlin + (μ : K) * hquad
  · refine mul_left_cancel₀ c.ne_zero (mul_left_cancel₀ c.ne_zero (mul_left_cancel₀ hM ?_))
    linear_combination (-(μ : K) ^ 4 + (c : K) * μ *
        (2 * μ * (1 - V * μ) - 2 * μ + ((U : K) - μ)) - V * μ * (c : K) ^ 2) * hlin - (μ : K) * hQ +
      ((c : K) + μ ^ 2) * ((μ : K) ^ 3 + c * (μ * ((c : K) * y ^ 2 - μ * y - (1 - V * μ)) +
        2 * μ - ((U : K) - μ))) * hquad -
      ((c : K) + μ ^ 2) * c * (-(μ : K) * c * y ^ 2 * ((c : K) * y ^ 2 + 2) +
        ((U : K) - μ) * (1 + (c : K) * y ^ 2)) * hc
  · linear_combination -hK + (μ : K) * y * hquad

end Equations

/-- The word `σ³` on two strands. -/
def trefoilWord : List (Fin (2 - 1) × Bool) := List.replicate 3 (0, true)

/-- The braid of the word `σ³`. -/
theorem mk_trefoilWord :
    Braid.BraidGroup.mk 2 (FreeGroup.mk trefoilWord) = Braid.BraidGroup.σ (n := 2) 0 ^ 3 := by
  have e : FreeGroup.mk trefoilWord = FreeGroup.of (0 : Fin (2 - 1)) ^ 3 := by
    simp [trefoilWord, List.replicate, FreeGroup.of, pow_succ]
  rw [e, map_pow, Braid.BraidGroup.mk_of]

/-- The closure of `σ³` is a knot. -/
theorem isKnotWord_trefoilWord : IsKnotWord 2 trefoilWord := by
  refine ⟨two_pos, ?_⟩
  rw [mk_trefoilWord, map_pow, Braid.BraidGroup.toPerm_σ_eq_swap]
  decide

/-- A point of the torus is augmentable for `σ³` exactly when the twist with `c = λ μ³ V / U` is. -/
theorem isAugmentablePoint_trefoil {R : Type*} [CommRing R] (lam μ U V : Rˣ) :
    IsAugmentablePoint lam μ U V (Braid.BraidGroup.σ (n := 2) 0 ^ 3) ↔
      Augmentable (augWeight (μ : R) U V 2)
        (trefoilTwist R * scaleTwist ![lam * μ ^ 3 * V * U⁻¹, 1]) := by
  have h : longitudeScale lam μ U V (Braid.BraidGroup.σ (n := 2) 0 ^ 3) =
      ![lam * μ ^ 3 * V * U⁻¹, 1] := by
    funext i
    fin_cases i
    · simp [longitudeScale, map_pow, Braid.BraidGroup.exponentSum_σ]
      norm_num [zpow_ofNat, mul_assoc]
    · simp [longitudeScale]
  rw [IsAugmentablePoint, braidTwist_σ_pow_three, h]

/-- The part of the augmentation set of `σ³`: it lies in the zero set of the polynomial of the
trefoil and contains the points of it in the torus with `λ μ V + U ≠ 0`. -/
theorem augmentationSet_trefoilWord_subset_superset :
    (∀ p ∈ augmentationSet 2 trefoilWord, aeval p (trefoilPoly ℂ) = 0) ∧
      ∀ p, aeval p (trefoilPoly ℂ) = 0 →
        aeval p (X 0 * X 1 * X 2 * X 3 * (X 0 * X 1 * X 3 + X 2) : MvPolynomial (Fin 4) ℂ) ≠ 0 →
        p ∈ augmentationSet 2 trefoilWord := by
  constructor
  · intro p hp
    obtain ⟨-, lam, μ, U, V, rfl, h⟩ := (mem_augmentationSet_iff _ _).1 hp
    rw [mk_trefoilWord, isAugmentablePoint_trefoil] at h
    have e := eliminant_of_augmentable h
    simp [Units.val_mul] at e
    rw [aeval_trefoilPoly]
    have hμ := μ.ne_zero
    have hU := U.ne_zero
    field_simp at e
    simp
    refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 3 hμ)
    linear_combination e
  · intro p hp hg
    simp at hg
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hg
    refine (mem_augmentationSet_iff _ _).2 ⟨isKnotWord_trefoilWord, Units.mk0 _ h0, Units.mk0 _ h1,
      Units.mk0 _ h2, Units.mk0 _ h3, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    rw [mk_trefoilWord, isAugmentablePoint_trefoil]
    refine augmentable_of_eliminant ?_ ?_
    · simp [Units.val_mul]
      intro h
      field_simp at h
      exact h4 (mul_left_cancel₀ (pow_ne_zero 2 h1) (by linear_combination h))
    · simp [Units.val_mul]
      field_simp
      rw [aeval_trefoilPoly] at hp
      linear_combination p 1 ^ 3 * hp

/-- A point of the zero set of the polynomial of the trefoil where `λ μ U V (λ μ V + U) ≠ 0`. -/
theorem exists_point_trefoilPoly :
    ∃ p : Fin 4 → ℂ, aeval p (trefoilPoly ℂ) = 0 ∧
      aeval p (X 0 * X 1 * X 2 * X 3 * (X 0 * X 1 * X 3 + X 2) : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
  refine ⟨![1 / 3, 1, 1, 3], ?_, ?_⟩
  · rw [aeval_trefoilPoly]
    simp
    norm_num
  · simp

/-- The three-dimensional part of the augmentation set of `σ³`. -/
theorem purePart_augmentationSet_trefoilWord :
    purePart ℂ 3 (augmentationSet 2 trefoilWord) = zeroLocus ℂ (Ideal.span {trefoilPoly ℂ}) := by
  obtain ⟨p, hp, hg⟩ := exists_point_trefoilPoly
  exact purePart_eq_zeroLocus_span_singleton (Fintype.card_fin 4) prime_trefoilPoly hp hg
    augmentationSet_trefoilWord_subset_superset.1 augmentationSet_trefoilWord_subset_superset.2

/-- The polynomial of the trefoil is an augmentation polynomial of `σ³`. -/
theorem isAugmentationPolynomial_trefoilWord :
    IsAugmentationPolynomial 2 trefoilWord (trefoilPoly ℤ) := by
  refine ⟨isKnotWord_trefoilWord, fun d hd => ?_, ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hd
    have := congrArg (aeval (![0, 0, 1, 0] : Fin 4 → ℤ)) hf
    rw [aeval_trefoilPoly, map_mul] at this
    simp at this
    exact IsUnit.of_mul_eq_one (-eval (![0, 0, 1, 0] : Fin 4 → ℤ) f) (by linear_combination this)
  · rw [map_trefoilPoly]
    exact prime_trefoilPoly.squarefree
  · obtain ⟨f, hf⟩ := hi
    fin_cases i
    · have := congrArg (aeval (![0, 0, 1, 0] : Fin 4 → ℤ)) hf
      simp [trefoilPoly] at this
    · have := congrArg (aeval (![0, 0, 1, 0] : Fin 4 → ℤ)) hf
      simp [trefoilPoly] at this
    · have := congrArg (aeval (![1, 1, 0, 2] : Fin 4 → ℤ)) hf
      simp [trefoilPoly] at this
    · have := congrArg (aeval (![0, 0, 1, 0] : Fin 4 → ℤ)) hf
      simp [trefoilPoly] at this
  · rw [map_trefoilPoly, purePart_augmentationSet_trefoilWord]

/-- Evaluation at an integer point commutes with the change of coefficients to `ℂ`. -/
theorem aeval_map_intCast {σ : Type*} (p : σ → ℤ) (f : MvPolynomial σ ℤ) :
    aeval (fun i => (p i : ℂ)) (map (Int.castRingHom ℂ) f) = ((aeval p f : ℤ) : ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg, Int.cast_add]
  | mul_X f i hf => simp only [map_mul, map_X, aeval_X, hf, Int.cast_mul]

/-- The augmentation polynomials of `σ³` are the two signs of the polynomial of the trefoil. -/
theorem eq_trefoilPoly_or_eq_neg {A : MvPolynomial (Fin 4) ℤ}
    (h : IsAugmentationPolynomial 2 trefoilWord A) :
    A = trefoilPoly ℤ ∨ A = -trefoilPoly ℤ := by
  obtain ⟨-, hcont, hsq, -, hz⟩ := h
  rw [purePart_augmentationSet_trefoilWord] at hz
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_zeroLocus_eq prime_trefoilPoly hsq hz
  set d : ℤ := -aeval (![0, 0, 1, 0] : Fin 4 → ℤ) A
  have hd : (d : ℂ) = c := by
    have h1 := congrArg (aeval fun i => ((![0, 0, 1, 0] : Fin 4 → ℤ) i : ℂ)) hc
    rw [map_mul, aeval_C, aeval_trefoilPoly, aeval_map_intCast] at h1
    simp only [d, Int.cast_neg]
    rw [h1]
    simp
  have hA : A = C d * trefoilPoly ℤ := by
    refine map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
    rw [map_mul, map_C, map_trefoilPoly, hc, ← hd]
    rfl
  rcases Int.isUnit_iff.1 (hcont d ⟨_, hA⟩) with h1 | h1
  · exact Or.inl (by rw [hA, h1, map_one, one_mul])
  · exact Or.inr (by rw [hA, h1, map_neg, map_one, neg_one_mul])

end KnotContact

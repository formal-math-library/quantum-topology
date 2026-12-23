import Canon.AlgebraicSet.PurePart
import Canon.Lemmas.KnotContact.AugmentationSet
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The augmentation polynomial of the one-strand unknot

The empty word on one strand is augmentable exactly on the part in the torus of the zero set of
`P = U - λ - μ + λ μ V`. The polynomial `P` is prime and monic of degree one in `U`, so its zero
set is the closure of that part and has dimension three; `± P` are the augmentation polynomials.
-/

noncomputable section

namespace KnotContact

open MvPolynomial NgDGA

/-- The augmentation polynomial of the unknot, with coefficients in any ring. -/
def unknotPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  X 2 - X 0 - X 1 + X 0 * X 1 * X 3

/-- Changing the coefficients of the polynomial of the unknot. -/
theorem map_unknotPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (unknotPoly R) = unknotPoly S := by
  simp [unknotPoly]

/-- The polynomial of the unknot at a point. -/
theorem aeval_unknotPoly {S : Type*} [CommRing S] (p : Fin 4 → S) :
    aeval p (unknotPoly S) = p 2 - p 0 - p 1 + p 0 * p 1 * p 3 := by
  simp [unknotPoly]

/-- The one-strand empty word is augmentable exactly where `U - λ - μ + λ μ V` vanishes. -/
theorem isAugmentablePoint_one {R : Type*} [CommRing R] (lam μ U V : Rˣ) :
    IsAugmentablePoint lam μ U V (1 : Braid.BraidGroup 1) ↔
      (U : R) - lam - μ + lam * μ * V = 0 := by
  have hl : longitudeScale lam μ U V (1 : Braid.BraidGroup 1) = fun _ => lam := by
    ext i
    simp [longitudeScale, Fin.val_eq_zero]
  rw [IsAugmentablePoint, hl, map_one, Units.val_one, one_mul]
  constructor
  · rintro ⟨ε, -, hL, -⟩
    have h := congrFun (congrFun hL 0) 0
    simp [scaleTwist, Weight.mA, Weight.mH, augWeight, Matrix.mul_apply] at h
    linear_combination h
  · intro h
    refine ⟨FreeAlgebra.lift R fun _ => 0, ?_, ?_, ?_⟩
    · ext ⟨⟨i, j⟩, hij⟩
      exact absurd (Subsingleton.elim i j) hij
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [scaleTwist, Weight.mA, Weight.mH, augWeight, Matrix.mul_apply]
      linear_combination h
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [scaleTwist, Weight.mA, Weight.mH, augWeight, Matrix.mul_apply]
      linear_combination -(((lam⁻¹ : Rˣ) : R)) * h -
        (1 - (V : R) * μ) * Units.inv_mul lam

/-- The empty word on one strand closes to a knot. -/
theorem isKnotWord_one : IsKnotWord 1 [] :=
  ⟨one_pos, fun i j => by rw [Subsingleton.elim i j]⟩

/-- The augmentation set of the one-strand empty word. -/
theorem augmentationSet_one :
    augmentationSet 1 [] =
      {p | (∀ i, p i ≠ 0) ∧ aeval p (unknotPoly ℂ) = 0} := by
  ext p
  rw [mem_augmentationSet_iff, and_iff_right isKnotWord_one, ← FreeGroup.one_eq_mk, map_one]
  simp only [isAugmentablePoint_one, aeval_unknotPoly, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨lam, μ, U, V, rfl, h⟩
    refine ⟨fun i => ?_, by simpa using h⟩
    fin_cases i <;> simp
  · rintro ⟨h0, h⟩
    refine ⟨Units.mk0 _ (h0 0), Units.mk0 _ (h0 1), Units.mk0 _ (h0 2), Units.mk0 _ (h0 3), ?_,
      by simpa using h⟩
    funext i
    fin_cases i <;> rfl

/-- The substitution of `λ + μ - λ μ V` for `U`. -/
def unknotSubst : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  aeval ![X 0, X 1, X 0 + X 1 - X 0 * X 1 * X 2, X 2]

/-- The kernel of the substitution is spanned by the polynomial of the unknot. -/
theorem ker_unknotSubst : RingHom.ker unknotSubst = Ideal.span {unknotPoly ℂ} := by
  refine le_antisymm (fun f hf => ?_) ?_
  · let j : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ := aeval ![X 0, X 1, X 3]
    have key : ∀ f, f - j (unknotSubst f) ∈ Ideal.span {unknotPoly ℂ} := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp [j, unknotSubst]
      | add f g hf hg =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem hf hg
      | mul_X f i hf =>
        have hi : X i - j (unknotSubst (X i)) ∈ Ideal.span {unknotPoly ℂ} := by
          fin_cases i <;> simp [j, unknotSubst, unknotPoly, Ideal.mem_span_singleton]
          exact dvd_of_eq (by ring)
        rw [map_mul, map_mul, show f * X i - j (unknotSubst f) * j (unknotSubst (X i)) =
          (f - j (unknotSubst f)) * X i + j (unknotSubst f) * (X i - j (unknotSubst (X i))) by ring]
        exact add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ hi)
    have := key f
    rwa [show unknotSubst f = 0 from hf, map_zero, sub_zero] at this
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    show unknotSubst (unknotPoly ℂ) = 0
    simp [unknotSubst, unknotPoly]
    ring

/-- The substitution is onto. -/
theorem unknotSubst_surjective : Function.Surjective unknotSubst := by
  intro g
  refine ⟨aeval ![X 0, X 1, X 3] g, ?_⟩
  have : unknotSubst.comp (aeval ![X 0, X 1, X 3]) = AlgHom.id ℂ _ := by
    ext i
    fin_cases i <;> simp [unknotSubst]
  exact DFunLike.congr_fun this g

/-- The ideal of the polynomial of the unknot is prime. -/
theorem isPrime_span_unknotPoly : (Ideal.span {unknotPoly ℂ}).IsPrime :=
  ker_unknotSubst ▸ RingHom.ker_isPrime _

/-- The polynomial of the unknot is not zero. -/
theorem unknotPoly_ne_zero : unknotPoly ℂ ≠ 0 := by
  intro h
  have := congrArg (aeval (![0, 0, 1, 0] : Fin 4 → ℂ)) h
  simp [unknotPoly] at this

/-- The vanishing ideal of the augmentation set of the one-strand unknot. -/
theorem vanishingIdeal_augmentationSet_one :
    vanishingIdeal ℂ (augmentationSet 1 []) = Ideal.span {unknotPoly ℂ} := by
  rw [augmentationSet_one]
  refine le_antisymm (fun f hf => ?_) ?_
  · rw [← ker_unknotSubst, RingHom.mem_ker]
    let g : MvPolynomial (Fin 3) ℂ := X 0 + X 1 - X 0 * X 1 * X 2
    have h : unknotSubst f * (g * X 0 * X 1 * X 2) = 0 := by
      refine MvPolynomial.funext fun x => ?_
      by_cases hx : eval x g * x 0 * x 1 * x 2 = 0
      · simp only [map_mul, eval_X, hx, mul_zero, map_zero]
      · simp only [mul_eq_zero, not_or] at hx
        obtain ⟨⟨⟨hg, h0⟩, h1⟩, h2⟩ := hx
        let p : Fin 4 → ℂ := ![x 0, x 1, eval x g, x 2]
        have hp : (∀ i, p i ≠ 0) ∧ aeval p (unknotPoly ℂ) = 0 := by
          refine ⟨fun i => by fin_cases i <;> simpa [p], ?_⟩
          simp [aeval_unknotPoly, p, g]
          ring
        have he : eval x (unknotSubst f) = aeval p f := by
          have : (aeval x : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ).comp unknotSubst = aeval p := by
            ext i
            fin_cases i <;> simp [unknotSubst, p, g]
          rw [← DFunLike.congr_fun this f, AlgHom.comp_apply, aeval_eq_eval]
        rw [map_mul, he, hf p hp, zero_mul, map_zero]
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exfalso
      have := congrArg (eval (fun _ => (1 : ℂ))) h
      simp [g] at this
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact fun p hp => hp.2

/-- The three-dimensional part of the augmentation set of the one-strand unknot is the zero set of
its polynomial. -/
theorem purePart_augmentationSet_one :
    purePart ℂ 3 (augmentationSet 1 []) = zeroLocus ℂ (Ideal.span {unknotPoly ℂ}) := by
  have hp := isPrime_span_unknotPoly
  have hdim : ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span {unknotPoly ℂ}) =
      ((3 : ℕ) : WithBot ℕ∞) := by
    rw [← ker_unknotSubst, ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientKerAlgEquivOfSurjective unknotSubst_surjective).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin,
      zero_add]
  rw [purePart, vanishingIdeal_augmentationSet_one, Ideal.minimalPrimes_eq_subsingleton_self]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun P hP => ?_) fun x hx => ?_
  · rw [show P = _ from hP.1]
  · exact Set.mem_biUnion (x := Ideal.span {unknotPoly ℂ}) ⟨rfl, hdim⟩ hx

/-- The integer polynomial of the unknot is an augmentation polynomial of the one-strand word. -/
theorem isAugmentationPolynomial_one : IsAugmentationPolynomial 1 [] (unknotPoly ℤ) := by
  refine ⟨isKnotWord_one, fun d hd => ?_, ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hd
    have := congrArg (coeff (Finsupp.single 2 1)) hf
    rw [coeff_C_mul] at this
    refine IsUnit.of_mul_eq_one (coeff (Finsupp.single 2 1) f) (this.symm.trans ?_)
    simp [unknotPoly, coeff_X, Finsupp.single_eq_single_iff, mul_assoc, coeff_X_mul']
  · rw [map_unknotPoly]
    exact (Ideal.span_singleton_prime unknotPoly_ne_zero).1 isPrime_span_unknotPoly |>.squarefree
  · obtain ⟨f, hf⟩ := hi
    have := congrArg (aeval (fun j : Fin 4 => if j = i then (0 : ℤ) else
      if j = 2 then 3 else 1)) hf
    fin_cases i <;> simp [unknotPoly] at this
  · rw [map_unknotPoly, purePart_augmentationSet_one]

/-- The augmentation polynomials of the one-strand word are the two signs of the polynomial of
the unknot. -/
theorem eq_unknotPoly_or_eq_neg {A : MvPolynomial (Fin 4) ℤ}
    (h : IsAugmentationPolynomial 1 [] A) : A = unknotPoly ℤ ∨ A = -unknotPoly ℤ := by
  obtain ⟨-, hcont, hsq, -, hz⟩ := h
  rw [purePart_augmentationSet_one] at hz
  have hp := isPrime_span_unknotPoly
  have hrad : Ideal.span {map (Int.castRingHom ℂ) A} = Ideal.span {unknotPoly ℂ} := by
    have h1 := congrArg (vanishingIdeal ℂ) hz
    rw [vanishingIdeal_zeroLocus_eq_radical, vanishingIdeal_zeroLocus_eq_radical, hp.radical,
      Ideal.radical_eq_iff.2 ((isRadical_iff_span_singleton).1 hsq.isRadical)] at h1
    exact h1
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hrad.symm
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  set d : ℤ := coeff (Finsupp.single 2 1) A
  have hd : (d : ℂ) = c := by
    have := congrArg (coeff (Finsupp.single 2 1)) hu
    rw [hc, mul_comm, coeff_C_mul, coeff_map] at this
    simpa [unknotPoly, coeff_X, Finsupp.single_eq_single_iff, mul_assoc, coeff_X_mul'] using this.symm
  have hA : A = C d * unknotPoly ℤ := by
    refine map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
    rw [map_mul, map_C, map_unknotPoly, ← hu, hc, ← hd, mul_comm]
    rfl
  rcases Int.isUnit_iff.1 (hcont d ⟨_, hA⟩) with hd | hd
  · exact Or.inl (by rw [hA, hd, map_one, one_mul])
  · exact Or.inr (by rw [hA, hd, map_neg, map_one, neg_one_mul])

end KnotContact

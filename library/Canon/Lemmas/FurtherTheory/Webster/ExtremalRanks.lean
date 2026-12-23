import Canon.Lemmas.FurtherTheory.Webster.KLRCharacter
import Canon.Lemmas.FloerLinks.Webster.BoxShiftDual
import Canon.Lemmas.KLR.Gamma.IntegralHom

/-!
# The idempotents of two reduced words of the longest element

A dominant weight and a reduced word of the longest element give a divided-power sequence. In the
module `V(λ)` its monomial is the lowest weight vector, whatever the word. So the idempotents of two
such words have the same ranks wherever the words that vanish in `V(λ)` act by zero, and their
images are isomorphic in degree `0`.

## Main definitions

* `FurtherTheory.Webster.IsExtremalIdem`: an idempotent of the divided powers of a word.

## Main results

* `FurtherTheory.Webster.rankOn_eq_of_isExtremalIdem`: the ranks.
* `FurtherTheory.Webster.exists_exchange_of_isExtremalIdem`: the isomorphism.
-/

universe u v w

open scoped LaurentPolynomial

noncomputable section

namespace FurtherTheory.Webster

open QuantumGroup KLR KLR.CupCap KacMoody FloerLinks.Webster
open QuantumGroup.IntegrableModule.RootForm
open KLRAlgebra (Seq laurentEquiv)
open LaurentPolynomial (T invert)

variable {I : Type u} {C : CartanDatum I}

/-- The factor of a divided-power sequence is the product of its factorials up to a power of the
variable. -/
theorem coe_laurentEquiv_dividedFactor (L : List (I × ℕ)) :
    ((laurentEquiv (invert (dividedFactor C.pairing L) * T (dividedShift C L : ℤ)) :
      laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = divFactorial C L := by
  have key : ∀ (i : I) (a : ℕ), invert (∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1),
      (T (C.pairing i i) : ℤ[T;T⁻¹]) ^ s) * T ((C.d i * a.choose 2 : ℕ) : ℤ) =
        (qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) a : ℤ[T;T⁻¹]) := by
    intro i a
    rw [qFactorial_unit_T_pow]
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih, map_mul, Nat.choose_succ_succ' a 1,
        Nat.choose_one_right, mul_add, Nat.cast_add, add_comm ((C.d i * a : ℕ) : ℤ),
        LaurentPolynomial.T_add, mul_mul_mul_comm]
      congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_pow, LaurentPolynomial.invert_T, LaurentPolynomial.T_pow,
        ← LaurentPolynomial.T_add, CartanPairing.pairing_self]
      congr 1
      push_cast
      ring
  induction L with
  | nil => simp [dividedFactor, dividedShift, divFactorial]
  | cons p L ih =>
    have h : invert (dividedFactor C.pairing (p :: L)) * T (dividedShift C (p :: L) : ℤ) =
        qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d p.1) p.2 *
          (invert (dividedFactor C.pairing L) * T (dividedShift C L : ℤ)) := by
      rw [← key]
      simp only [dividedFactor, dividedShift, List.map_cons, List.prod_cons, List.sum_cons,
        Nat.cast_add, LaurentPolynomial.T_add, map_mul]
      ring
    rw [h, map_mul, Subalgebra.coe_mul, ih, KLRAlgebra.coe_laurentEquiv_qFactorial]
    rfl

variable {ν : Multiset I} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- An idempotent of the divided powers of a word at a dominant weight: the idempotent of the
letters splits into shifted copies of it. -/
def IsExtremalIdem (C : CartanDatum I) (n : I → ℕ) (w : List I) (e : KLRAlgebra Q ν) : Prop :=
  e * e = e ∧ e ∈ KLRAlgebra.grading C.pairing Q ν 0 ∧
    ∃ s : Seq ν, List.ofFn s.1 = letters (extremalSequence C w fun i => (n i : ℤ)) ∧
      HasSplitting (fun d => (KLRAlgebra.grading C.pairing Q ν d : Set _)) (KLRAlgebra.idem Q s) e
        (invert (dividedFactor C.pairing (extremalSequence C w fun i => (n i : ℤ))))

variable (hQ : IsParameterPolynomials C Q) {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
  {φ : KLRAlgebra Q ν →ₙₐ[k] A}
  (hφ : {n | ∃ r ∈ KLRAlgebra.grading C.pairing Q ν n, φ r ≠ 0}.Finite) {n : I → ℕ}
  (h0 : ∀ (i : I) (L : List I), φ (wordIdem Q ν (List.replicate (n i + 1) i ++ L)) = 0)

include hQ hφ h0

/-- The characters of words are the values of a functional at monomials. -/
theorem exists_functional_character (J : Submodule k A) :
    ∃ ℓ : IntegrableModule.RootForm C n →ₗ[RatFunc ℚ] RatFunc ℚ, ∀ L : List I,
      ℓ (monomialVector C n L) =
        ((laurentEquiv (character C φ J (φ (wordIdem Q ν L))) : laurentSubalgebra ℤ ℚ) :
          RatFunc ℚ) := by
  let _ := B.grading k Q C fun i j _ => hQ.isWeightedHomogeneous_pairing i j
  let ι : ℤ[T;T⁻¹] →+* RatFunc ℚ := (laurentAEval (genericParameter ℚ)).toRingHom
  let ρ : halfRing hQ →+ RatFunc ℚ := ι.toAddMonoidHom.comp (klrAction hQ J hφ).value
  have hρ : ∀ L, ρ (wordClass hQ L) = ι (character C φ J (φ (wordIdem Q ν L))) := fun L =>
    congrArg ι (value_wordClass hQ J hφ L)
  obtain ⟨ℓ, hℓ⟩ := exists_functional_monomialVector hQ n ρ
    (fun r x => (congrArg ι ((klrAction hQ J hφ).value_smul r x)).trans (map_mul ι _ _))
    fun i L => by
      have h : character C φ J (0 : A) = 0 := finsum_eq_zero_of_forall_eq_zero fun n => by
        rw [rankOn_eq_zero.2 fun x _ => zero_mul x, Nat.cast_zero, zero_mul]
      rw [hρ, h0, h, map_zero]
  exact ⟨ℓ, fun L => (hℓ L).trans (hρ L)⟩

variable [Fintype I] [DecidableEq I]

/-- Two such idempotents have the same ranks. -/
theorem rankOn_eq_of_isExtremalIdem {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') {e e' : KLRAlgebra Q ν} (he : IsExtremalIdem C n w e)
    (he' : IsExtremalIdem C n w' e') (J : Submodule k A) :
    rankOn (φ e) (degreePiece C φ J 0) = rankOn (φ e') (degreePiece C φ J 0) := by
  obtain ⟨ℓ, hℓ⟩ := exists_functional_character hQ hφ h0 J
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have key : ∀ {v : List I} (_ : C.IsLongestWord v) {x : KLRAlgebra Q ν},
      IsExtremalIdem C n v x →
      ((laurentEquiv (character C φ J (φ x)) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
        ((laurentEquiv (T (boxShift C w n : ℤ)) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) *
          ℓ (IntegrableModule.RootForm.extremalVector C n w.reverse) := by
    rintro v hv x ⟨-, -, s, hs, hsplit⟩
    set L := extremalSequence C v fun i => (n i : ℤ)
    have h1 := hℓ (letters L)
    rw [monomialVector_letters_extremalSequence, map_smul, ← hs, KacMoody.wordIdem_ofFn,
      character_of_hasSplitting J hφ hsplit] at h1
    have h2 := coe_laurentEquiv_dividedFactor (C := C) L
    have h3 := divFactorial_ne_zero C L
    rw [← h2] at h1 h3
    rw [map_mul, Subalgebra.coe_mul] at h1 h3
    rw [map_mul, Subalgebra.coe_mul, smul_eq_mul, mul_assoc] at h1
    rw [boxShift_eq_of_isLongestWord C hw hv, extremalVector_eq_of_isLongestWord C n hC
      (CartanDatum.IsLongestWord.reverse C hw) (CartanDatum.IsLongestWord.reverse C hv)]
    exact (mul_left_cancel₀ (left_ne_zero_of_mul h3) h1).symm
  have h1 : character C φ J (φ e) = character C φ J (φ e') :=
    laurentEquiv.injective (Subtype.ext ((key hw he).trans (key hw' he').symm))
  let κ : ℤ[T;T⁻¹] →+ ℤ :=
    (Finsupp.applyAddHom 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have h2 : ∀ x : A, κ (character C φ J x) = rankOn x (degreePiece C φ J 0) := fun x => by
    have h : ∀ m : ℤ, κ ((rankOn x (degreePiece C φ J m) : ℤ[T;T⁻¹]) * T m) =
        rankOn x (degreePiece C φ J m) * if m = 0 then 1 else 0 := fun m => by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      exact congrArg _ (LaurentPolynomial.T_apply 0 m)
    rw [character, κ.map_finsum ((finite_rankOn J hφ x).subset fun n hn h => hn (by
      rw [h, Nat.cast_zero, zero_mul])), finsum_eq_single _ 0 fun m hm => by
        rw [h, if_neg hm, mul_zero], h, if_pos rfl, mul_one]
  have h3 := h2 (φ e)
  rw [h1, h2] at h3
  exact_mod_cast h3.symm

omit [Fintype I] [DecidableEq I] [Module.Finite k A] hQ hφ h0 in
/-- On a stable subspace the part of degree `0` is enough. -/
theorem rankOn_degreePiece_zero {J : Submodule k A}
    (hJ : ∀ r ∈ KLRAlgebra.grading C.pairing Q ν 0, ∀ x ∈ J, φ r * x ∈ J) {e : KLRAlgebra Q ν}
    (he : e ∈ KLRAlgebra.grading C.pairing Q ν 0) (hee : e * e = e) :
    rankOn (φ e) (degreePiece C φ J 0) = rankOn (φ e) J := by
  have h1 : degreePiece C φ J 0 ≤ J := Submodule.span_le.2 (by
    rintro _ ⟨r, hr, x, hx, rfl⟩
    exact hJ r hr x hx)
  refine congrArg (fun K : Submodule k A => Module.finrank k K)
    (le_antisymm (Submodule.map_mono h1) ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨φ e * x, Submodule.subset_span ⟨e, he, x, hx, rfl⟩, ?_⟩
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul, hee]

/-- **Two such idempotents are isomorphic in degree `0`.** -/
theorem exists_exchange_of_isExtremalIdem {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') {e e' : KLRAlgebra Q ν} (he : IsExtremalIdem C n w e)
    (he' : IsExtremalIdem C n w' e') :
    ∃ r ∈ KLRAlgebra.grading C.pairing Q ν 0, ∃ r' ∈ KLRAlgebra.grading C.pairing Q ν 0,
      φ e * φ r = φ r ∧ φ r * φ e' = φ r ∧ φ e' * φ r' = φ r' ∧ φ r' * φ e = φ r' ∧
        φ r * φ r' = φ e ∧ φ r' * φ r = φ e' := by
  let S : NonUnitalSubalgebra k A :=
    { carrier := φ '' KLRAlgebra.grading C.pairing Q ν 0
      add_mem' := by
        rintro _ _ ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩
        exact ⟨r + r', add_mem hr hr', map_add φ r r'⟩
      zero_mem' := ⟨0, zero_mem _, map_zero φ⟩
      mul_mem' := by
        rintro _ _ ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩
        exact ⟨r * r', by simpa using KLRAlgebra.mul_mem_grading _ Q ν hr hr', map_mul φ r r'⟩
      smul_mem' := by
        rintro c _ ⟨r, hr, rfl⟩
        exact ⟨c • r, Submodule.smul_mem _ c hr, map_smul φ c r⟩ }
  obtain ⟨_, ⟨r, hr, rfl⟩, _, ⟨r', hr', rfl⟩, h⟩ := exists_exchange S (e := φ e) (e' := φ e')
    ⟨e, he.2.1, rfl⟩ ⟨e', he'.2.1, rfl⟩ (by rw [← map_mul, he.1]) (by rw [← map_mul, he'.1])
    fun J hJ => by
      have hJ' : ∀ r ∈ KLRAlgebra.grading C.pairing Q ν 0, ∀ x ∈ J, φ r * x ∈ J :=
        fun r hr => hJ _ ⟨r, hr, rfl⟩
      rw [← rankOn_degreePiece_zero hJ' he.2.1 he.1, ← rankOn_degreePiece_zero hJ' he'.2.1 he'.1]
      exact rankOn_eq_of_isExtremalIdem hQ hφ h0 hw hw' he he' J
  exact ⟨r, hr, r', hr', h⟩

end FurtherTheory.Webster

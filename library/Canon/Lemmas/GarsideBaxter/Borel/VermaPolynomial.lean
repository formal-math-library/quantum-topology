/-
Polynomial dependence of the lowering word modules on their highest weight.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringQuotient
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The operators of the lowering words as polynomials in the highest weight

The module of lowering words has an integral weight `wt` and scalars `η` as parameters.  The
operators of all generators depend on them through polynomials in the numbers
`q_i ^ (± wt i)` and `η i r`.  A polynomial that vanishes at all these points vanishes at all
points whose first coordinates are mutually inverse, so that identities extend to highest weights
that are not integral.

## Main statements

* `GarsideBaxter.Borel.lift_gen_mem_polyOp`: every word in the generators depends polynomially.
* `GarsideBaxter.Borel.eval_verma_eq_zero`: the extension of identities.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.LoweringWord

namespace GarsideBaxter.Borel

/-- The parameters of a module of lowering words: an integral weight and the scalars of the
`h_{i,r}`. -/
abbrev VermaParam (I : Type) : Type :=
  (I → ℤ) × (I → ℤ → ℂ)

/-- The space on the lowering words. -/
abbrev WordSpace (I : Type) : Type :=
  List (I × ℤ) →₀ ℂ

/-- The basis of the lowering words. -/
noncomputable abbrev wordBasis (I : Type) : Basis (List (I × ℤ)) ℂ (WordSpace I) :=
  Finsupp.basisSingleOne

/-- The polynomials in the parameters: variables for `q_i ^ (s wt i)` and for `η i r`. -/
abbrev VermaPoly (I : Type) : Type :=
  MvPolynomial ((I × ℤˣ) ⊕ (I × ℤ)) ℂ

/-- The point of the variables with values `K i ^ s` and `η i r`. -/
noncomputable def vermaPoint {I : Type} (K : I → ℂˣ) (η : I → ℤ → ℂ) :
    (I × ℤˣ) ⊕ (I × ℤ) → ℂ :=
  Sum.elim (fun x => ((K x.1 ^ (x.2 : ℤ) : ℂˣ) : ℂ)) fun x => η x.1 x.2

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- A polynomial as a function of the parameters. -/
noncomputable def onParams : VermaPoly I →ₐ[ℂ] (VermaParam I → ℂ) :=
  MvPolynomial.aeval fun x p => vermaPoint (fun i => qPow C q i ^ p.1 i) p.2 x

/-- The value of a polynomial at parameters. -/
theorem onParams_apply (P : VermaPoly I) (p : VermaParam I) :
    onParams C q P p = MvPolynomial.eval (vermaPoint (fun i => qPow C q i ^ p.1 i) p.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [onParams]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ]
  | mul_X P x hP => simp only [map_mul, Pi.mul_apply, hP]; simp [onParams]

/-- In one first coordinate a polynomial is a Laurent polynomial. -/
theorem exists_polynomial_update [DecidableEq I] (P : VermaPoly I) (K : I → ℂˣ) (η : I → ℤ → ℂ)
    (a : I) : ∃ (N : ℕ) (R : Polynomial ℂ), ∀ z : ℂˣ,
      (z : ℂ) ^ N * MvPolynomial.eval (vermaPoint (Function.update K a z) η) P =
        R.eval (z : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, Polynomial.C c, fun z => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨N, R, hR⟩ := hP
    obtain ⟨N', R', hR'⟩ := hQ
    refine ⟨N + N', R * Polynomial.X ^ N' + R' * Polynomial.X ^ N, fun z => ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, ← hR z, ← hR' z, pow_add]
    ring
  | mul_X P x hP =>
    obtain ⟨N, R, hR⟩ := hP
    have hfix : (∀ z, vermaPoint (Function.update K a z) η x = vermaPoint K η x) →
        ∃ (N : ℕ) (R : Polynomial ℂ), ∀ z : ℂˣ, (z : ℂ) ^ N *
          MvPolynomial.eval (vermaPoint (Function.update K a z) η) (P * MvPolynomial.X x) =
            R.eval (z : ℂ) := fun h => ⟨N, R * Polynomial.C (vermaPoint K η x), fun z => by
      simp only [map_mul, MvPolynomial.eval_X, h z, Polynomial.eval_mul, Polynomial.eval_C, ← hR z,
        mul_assoc]⟩
    rcases x with ⟨i, s⟩ | x
    · rcases eq_or_ne i a with rfl | hi
      · rcases Int.units_eq_one_or s with rfl | rfl
        · refine ⟨N, R * Polynomial.X, fun z => ?_⟩
          simp [vermaPoint, ← hR z, mul_assoc]
        · refine ⟨N + 1, R, fun z => ?_⟩
          simp only [map_mul, MvPolynomial.eval_X, vermaPoint, Sum.elim_inl,
            Function.update_self, Units.val_neg, Units.val_one, zpow_neg_one, ← hR z, pow_succ,
            Units.val_inv_eq_inv_val]
          field_simp
      · exact hfix fun z => by simp [vermaPoint, Function.update_of_ne hi]
    · exact hfix fun z => by simp [vermaPoint]

/-- **Identities extend from integral highest weights.** A polynomial that vanishes at all integral
parameters vanishes at every point with invertible first coordinates. -/
theorem eval_verma_eq_zero [Finite I] (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {P : VermaPoly I}
    (hP : onParams C q P = 0) (K : I → ℂˣ) (η : I → ℤ → ℂ) :
    MvPolynomial.eval (vermaPoint K η) P = 0 := by
  classical
  have := Fintype.ofFinite I
  suffices h : ∀ T : Finset I, ∀ K : I → ℂˣ, (∀ i, i ∉ T → ∃ n : ℤ, K i = qPow C q i ^ n) →
      MvPolynomial.eval (vermaPoint K η) P = 0 from
    h Finset.univ K fun i hi => absurd (Finset.mem_univ i) hi
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro K hK
    choose n hn using fun i => hK i (Finset.notMem_empty i)
    have h := congrFun hP (n, η)
    rwa [onParams_apply, ← funext hn, Pi.zero_apply] at h
  | insert a T _ ih =>
    intro K hK
    obtain ⟨N, R, hR⟩ := exists_polynomial_update P K η a
    have hzero : ∀ n : ℤ, R.eval ((qPow C q a ^ n : ℂˣ) : ℂ) = 0 := fun n => by
      rw [← hR, ih (Function.update K a (qPow C q a ^ n)) fun i hi => ?_, mul_zero]
      rcases eq_or_ne i a with rfl | hia
      · exact ⟨n, Function.update_self ..⟩
      · rw [Function.update_of_ne hia]
        exact hK i (by simp [hia, hi])
    have hR0 : R = 0 := R.eq_zero_of_infinite_isRoot <|
      (Set.infinite_range_of_injective (f := fun n : ℤ => ((qPow C q a ^ n : ℂˣ) : ℂ))
        fun m n h => injective_zpow_iff_not_isOfFinOrder.2 (hq a) (Units.ext h)).mono
        (Set.range_subset_iff.2 fun n => hzero n)
    have h := hR (K a)
    rw [Function.update_eq_self, hR0, Polynomial.eval_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (K a).ne_zero)

variable (C q) in
/-- The families of vectors that depend polynomially on the parameters. -/
noncomputable def polyVec : Submodule ℂ (VermaParam I → WordSpace I) :=
  Submodule.span ℂ
    {v | ∃ (P : VermaPoly I) (w : List (I × ℤ)), v = fun p => onParams C q P p • wordBasis I w}

/-- A polynomial multiple of a word. -/
theorem poly_smul_word_mem (P : VermaPoly I) (w : List (I × ℤ)) :
    (fun p => onParams C q P p • wordBasis I w) ∈ polyVec C q :=
  Submodule.subset_span ⟨P, w, rfl⟩

/-- The constant family of a word. -/
theorem word_mem_polyVec (w : List (I × ℤ)) :
    (fun _ => wordBasis I w) ∈ polyVec C q := by
  simpa using poly_smul_word_mem (C := C) (q := q) 1 w

/-- Polynomial multiples of polynomial families are polynomial. -/
theorem poly_smul_mem {v : VermaParam I → WordSpace I} (hv : v ∈ polyVec C q) (P : VermaPoly I) :
    (fun p => onParams C q P p • v p) ∈ polyVec C q := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨Q, w, rfl⟩ := hv
    simpa [smul_smul] using poly_smul_word_mem (C := C) (q := q) (P * Q) w
  | zero => simp only [Pi.zero_apply, smul_zero]; exact zero_mem (polyVec C q)
  | add v w _ _ hv hw => simpa [smul_add] using! add_mem hv hw
  | smul c v _ hv => simpa [smul_comm _ c] using! Submodule.smul_mem _ c hv

variable (C q) in
/-- The families of operators that keep polynomial families polynomial. -/
noncomputable def polyOp : Subalgebra ℂ (VermaParam I → Module.End ℂ (WordSpace I)) where
  carrier := {D | ∀ v ∈ polyVec C q, (fun p => D p (v p)) ∈ polyVec C q}
  mul_mem' hD hE v hv := hD _ (hE v hv)
  add_mem' hD hE v hv := (polyVec C q).add_mem (hD v hv) (hE v hv)
  algebraMap_mem' c v hv := by
    simpa [Algebra.algebraMap_eq_smul_one] using! (polyVec C q).smul_mem c hv

/-- It suffices to look at the words. -/
theorem mem_polyOp_of_basis {D : VermaParam I → Module.End ℂ (WordSpace I)}
    (h : ∀ w, (fun p => D p (wordBasis I w)) ∈ polyVec C q) : D ∈ polyOp C q := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨P, w, rfl⟩ := hv
    simp only [map_smul]
    exact poly_smul_mem (h w) P
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem (polyVec C q)
  | add v w _ _ hv hw => simpa using! add_mem hv hw
  | smul c v _ hv => simpa using! Submodule.smul_mem _ c hv

/-- The lowering modes. -/
theorem lower_mem_polyOp (j : I) (l : ℤ) :
    (fun _ => lower (wordBasis I) j l) ∈ polyOp C q :=
  mem_polyOp_of_basis fun w => by simpa only [lower_basis] using word_mem_polyVec ((j, l) :: w)

/-- The zero modes. -/
theorem kOp_mem_polyOp (s : ℤˣ) (i : I) :
    (fun p : VermaParam I => kOp C q p.1 (wordBasis I) s i) ∈ polyOp C q := by
  refine mem_polyOp_of_basis fun w => ?_
  convert poly_smul_word_mem (C := C) (q := q) (MvPolynomial.X (Sum.inl (i, s)) * MvPolynomial.C
    ((qPow C q i ^ (-((s : ℤ) * (w.map fun a => C.cartan i a.1).sum)) : ℂˣ) : ℂ)) w using 1
  funext p
  rw [kOp_basis, onParams_apply, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  simp only [vermaPoint, Sum.elim_inl, ← zpow_mul, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The `h_{i,r}`. -/
theorem imag_mem_polyOp (i : I) (r : ℤ) :
    (fun p : VermaParam I => imag C q p.2 (wordBasis I) i r) ∈ polyOp C q := by
  refine mem_polyOp_of_basis fun w => ?_
  simp only [imag, Basis.constr_basis]
  induction w with
  | nil =>
    convert poly_smul_word_mem (C := C) (q := q) (MvPolynomial.X (Sum.inr (i, r))) [] using 1
    funext p
    simp [imagWord, onParams_apply, vermaPoint]
  | cons a w ih =>
    exact sub_mem (lower_mem_polyOp a.1 a.2 _ ih)
      (Submodule.smul_mem _ _ (word_mem_polyVec ((a.1, a.2 + r) :: w)))

/-- Exponentials of polynomial families of series. -/
theorem expCoeff_mem_polyOp {G : VermaParam I → PowerSeries (Module.End ℂ (WordSpace I))}
    (hG : ∀ m, (fun p => PowerSeries.coeff m (G p)) ∈ polyOp C q) (n : ℕ) :
    (fun p => QuantumLoop.expCoeff ℂ (G p) n) ∈ polyOp C q := by
  have hpow : ∀ l n, (fun p => PowerSeries.coeff n (G p ^ l)) ∈ polyOp C q := by
    intro l
    induction l with
    | zero =>
      intro n
      simp only [pow_zero, PowerSeries.coeff_one]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | succ l ih =>
      intro n
      simp only [pow_succ, PowerSeries.coeff_mul]
      convert sum_mem (t := Finset.HasAntidiagonal.antidiagonal n)
        fun x _ => mul_mem (ih x.1) (hG x.2) using 1
      funext p
      simp
  simp only [QuantumLoop.expCoeff]
  convert sum_mem (t := Finset.range (n + 1)) fun l _ =>
    (polyOp C q).smul_mem (hpow l n) ((l.factorial : ℂ))⁻¹ using 1
  funext p
  simp

/-- The Cartan modes. -/
theorem cartan_mem_polyOp (s : ℤˣ) (i : I) (n : ℤ) :
    (fun p : VermaParam I => cartan C q p.1 p.2 (wordBasis I) s i n) ∈ polyOp C q := by
  simp only [cartan]
  split_ifs
  · refine mul_mem (kOp_mem_polyOp s i) (expCoeff_mem_polyOp (fun m => ?_) _)
    simp only [imagSeries, PowerSeries.coeff_mk]
    split_ifs
    exacts [zero_mem _, (polyOp C q).smul_mem (imag_mem_polyOp i _) _]
  · exact zero_mem _

/-- The raising modes. -/
theorem raise_mem_polyOp [DecidableEq I] (i : I) (r : ℤ) :
    (fun p : VermaParam I => raise C q p.1 p.2 (wordBasis I) i r) ∈ polyOp C q := by
  refine mem_polyOp_of_basis fun w => ?_
  simp only [raise, Basis.constr_basis]
  induction w with
  | nil => exact zero_mem (polyVec C q)
  | cons a w ih =>
    refine add_mem (lower_mem_polyOp a.1 a.2 _ ih) ?_
    split_ifs
    · refine Submodule.smul_mem _ _ ?_
      exact sub_mem (cartan_mem_polyOp 1 i _ _ (word_mem_polyVec w))
        (cartan_mem_polyOp (-1) i _ _ (word_mem_polyVec w))
    · exact zero_mem (polyVec C q)

/-- **Words in the generators depend polynomially on the parameters.** -/
theorem lift_gen_mem_polyOp [DecidableEq I] (u : FreeAlgebra ℂ (Gen I)) :
    (fun p : VermaParam I => FreeAlgebra.lift ℂ (gen C q p.1 p.2 (wordBasis I)) u) ∈
      polyOp C q := by
  induction u using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes]; exact (polyOp C q).algebraMap_mem c
  | grade1 g =>
    simp only [FreeAlgebra.lift_ι_apply]
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s <;> simp only [gen]
    · split_ifs
      exacts [raise_mem_polyOp i r, lower_mem_polyOp i r]
    exacts [imag_mem_polyOp i r, kOp_mem_polyOp s i, one_mem _]
  | mul a b ha hb => simpa only [map_mul] using! mul_mem ha hb
  | add a b ha hb => simpa only [map_add] using! add_mem ha hb

/-- The component at the empty word of a polynomial family is a polynomial. -/
theorem exists_onParams_eq_coord {v : VermaParam I → WordSpace I} (hv : v ∈ polyVec C q) :
    ∃ P, ∀ p, onParams C q P p = (wordBasis I).coord [] (v p) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨P, w, rfl⟩ := hv
    by_cases hw : w = []
    · exact ⟨P, fun p => by simp [Basis.coord_apply, hw]⟩
    · exact ⟨0, fun p => by simp [Basis.coord_apply, hw]⟩
  | zero => exact ⟨0, fun p => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨P, hP⟩ := hv
    obtain ⟨Q, hQ⟩ := hw
    exact ⟨P + Q, fun p => by simp only [map_add, Pi.add_apply, hP, hQ]⟩
  | smul c v _ hv =>
    obtain ⟨P, hP⟩ := hv
    exact ⟨c • P, fun p => by simp only [map_smul, Pi.smul_apply, hP]⟩

end GarsideBaxter.Borel

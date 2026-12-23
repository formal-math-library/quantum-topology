import Canon.Lemmas.KhovanovRozansky.ElementarySyzygy
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Logic.Equiv.Sum
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Adjoining the roots of the alphabets

In a polynomial ring whose variables `⟨s, i⟩` stand for the elementary symmetric polynomials of
alphabets of sizes `c s`, the substitution that takes those of one alphabet to the elementary
symmetric polynomials of as many variables has a left inverse linear over the ring, obtained by
averaging over the permutations.  So membership in ideals can be tested after it.

## Main results

* `FoamCat.map_segmentPoly`: the image of the generating polynomial of an alphabet.
* `FoamCat.mem_span_of_rootHom_mem`: ideals are contracted from the ring with roots.
-/

open MvPolynomial

namespace FoamCat

variable {S : Type*} (c : S → ℕ) (k : Type*) [CommRing k]

/-- The generating polynomial `1 + e₁ T + ⋯ + e_c T^c` of an alphabet. -/
noncomputable def segmentPoly (s : S) :
    Polynomial (MvPolynomial (Σ s, Fin (c s)) k) :=
  1 + ∑ i : Fin (c s), Polynomial.C (X ⟨s, i⟩) * Polynomial.X ^ ((i : ℕ) + 1)

/-- The constant coefficient of a generating polynomial is one. -/
theorem coeff_zero_segmentPoly (s : S) : (segmentPoly c k s).coeff 0 = 1 := by
  simp [segmentPoly, Polynomial.coeff_X_pow]

/-- The other coefficients of a generating polynomial. -/
theorem coeff_succ_segmentPoly (s : S) (j : ℕ) :
    (segmentPoly c k s).coeff (j + 1) = if h : j < c s then X ⟨s, ⟨j, h⟩⟩ else 0 := by
  rw [segmentPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_one,
    if_neg (Nat.succ_ne_zero j), zero_add]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun i _ hi => by
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      exact fun e => hi (Fin.ext (by simpa using e.symm)))
      (fun hn => absurd (Finset.mem_univ _) hn)]
    simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    exact fun e => h (by have := i.isLt; omega)

/-- The degree of a generating polynomial is at most the size of the alphabet. -/
theorem natDegree_segmentPoly_le (s : S) : (segmentPoly c k s).natDegree ≤ c s := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [coeff_succ_segmentPoly, dif_neg (by omega)]

variable {c k}

/-- A ring map takes the generating polynomial of an alphabet to any polynomial of the degree of
the alphabet with constant coefficient one and the images of the variables as coefficients. -/
theorem map_segmentPoly {A : Type*} [CommRing A] (φ : MvPolynomial (Σ s, Fin (c s)) k →+* A)
    (s : S) {Q : Polynomial A} (h0 : Q.coeff 0 = 1) (hdeg : Q.natDegree ≤ c s)
    (hφ : ∀ i, φ (X ⟨s, i⟩) = Q.coeff ((i : ℕ) + 1)) : (segmentPoly c k s).map φ = Q := by
  ext j
  rcases j with _ | j
  · rw [Polynomial.coeff_map, coeff_zero_segmentPoly, map_one, h0]
  · rw [Polynomial.coeff_map, coeff_succ_segmentPoly]
    split_ifs with h
    · exact hφ ⟨j, h⟩
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

variable [DecidableEq S]

variable (c k) in
/-- The substitution of the elementary symmetric polynomials of the variables of the alphabet `s`
for these variables. -/
noncomputable def rootHom (s : S) :
    MvPolynomial (Σ s, Fin (c s)) k →ₐ[k] MvPolynomial (Σ s, Fin (c s)) k :=
  aeval fun v => if v.1 = s then
    (∏ i : Fin (c s), ElementarySyzygy.lin (⟨s, i⟩ : Σ s, Fin (c s))).coeff ((v.2 : ℕ) + 1)
  else X v

/-- The substitution fixes the variables of the other alphabets. -/
theorem rootHom_X_of_ne {s : S} {v : Σ s, Fin (c s)} (h : v.1 ≠ s) :
    rootHom c k s (X v) = X v := by
  rw [rootHom, aeval_X, if_neg h]

/-- The substitution of roots factors the generating polynomial. -/
theorem map_segmentPoly_rootHom (s : S) :
    (segmentPoly c k s).map (rootHom c k s).toRingHom =
      ∏ i : Fin (c s), ElementarySyzygy.lin (⟨s, i⟩ : Σ s, Fin (c s)) := by
  refine map_segmentPoly _ s ?_ ?_ fun i => ?_
  · rw [Polynomial.coeff_zero_prod]
    exact Finset.prod_eq_one fun i _ => ElementarySyzygy.coeff_zero_lin _
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ElementarySyzygy.natDegree_lin_le _).trans
      (by simp)
  · simp [rootHom]

omit [DecidableEq S] in
/-- The coefficients of `∏ (1 + X_i T)` are the elementary symmetric polynomials. -/
theorem coeff_prod_lin_univ {A : Type*} [CommRing A] (m j : ℕ) :
    (∏ i : Fin m, ElementarySyzygy.lin (k := A) i).coeff j = esymm (Fin m) A j := by
  rw [ElementarySyzygy.coeff_prod_lin, esymm]

variable {K : Type*} [Field K] [CharZero K]

/-- The substitution of roots has an additive left inverse that is linear over the ring. -/
theorem exists_retraction_rootHom (s : S) :
    ∃ ρ : MvPolynomial (Σ s, Fin (c s)) K →+ MvPolynomial (Σ s, Fin (c s)) K,
      ρ 1 = 1 ∧ ∀ p q, ρ (rootHom c K s p * q) = p * ρ q := by
  classical
  let A := MvPolynomial {v : Σ s, Fin (c s) // v.1 ≠ s} K
  let split : (Σ s, Fin (c s)) ≃ Fin (c s) ⊕ {v : Σ s, Fin (c s) // v.1 ≠ s} :=
    { toFun := fun v =>
        if h : v.1 = s then Sum.inl (Fin.cast (congrArg c h) v.2) else Sum.inr ⟨v, h⟩
      invFun := Sum.elim (fun i => ⟨s, i⟩) Subtype.val
      left_inv := by
        rintro ⟨t, i⟩
        by_cases h : t = s
        · subst h; simp
        · simp [h]
      right_inv := by
        rintro (i | ⟨v, hv⟩)
        · simp
        · simp [hv] }
  let e : MvPolynomial (Σ s, Fin (c s)) K ≃ₐ[K] MvPolynomial (Fin (c s)) A :=
    (renameEquiv K split).trans (sumAlgEquiv K _ _)
  have heX : ∀ i, e (X ⟨s, i⟩) = X i := fun i => by
    rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
      show split ⟨s, i⟩ = Sum.inl i by simp [split]]
    exact sumAlgEquiv_X_inl _ _ _ _
  have heX' : ∀ v (hv : (v : Σ s, Fin (c s)).1 ≠ s), e (X v) = C (X ⟨v, hv⟩) := fun v hv => by
    rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
      show split v = Sum.inr ⟨v, hv⟩ by simp [split, hv]]
    exact sumAlgEquiv_X_inr _ _ _ _
  let ψ : MvPolynomial (Fin (c s)) A →ₐ[A] MvPolynomial (Fin (c s)) A :=
    aeval fun i => esymm (Fin (c s)) A ((i : ℕ) + 1)
  have hlin : (∏ i : Fin (c s), ElementarySyzygy.lin (k := K) (⟨s, i⟩ : Σ s, Fin (c s))).map
      (e : MvPolynomial (Σ s, Fin (c s)) K →+* MvPolynomial (Fin (c s)) A) =
        ∏ i, ElementarySyzygy.lin (k := A) i := by
    simp [Polynomial.map_prod, ElementarySyzygy.lin, heX]
  have hcomm : ∀ p, e (rootHom c K s p) = ψ (e p) := by
    intro p
    refine congrArg (fun f : MvPolynomial (Σ s, Fin (c s)) K →ₐ[K] _ => f p)
      (algHom_ext (f := e.toAlgHom.comp (rootHom c K s))
        (g := (ψ.restrictScalars K).comp e.toAlgHom) fun v => ?_)
    obtain ⟨t, i⟩ := v
    by_cases h : t = s
    · subst h
      have h' := congrArg (fun P => Polynomial.coeff P ((i : ℕ) + 1)) hlin
      simp only [Polynomial.coeff_map, coeff_prod_lin_univ] at h'
      simpa [rootHom, ψ, heX] using h'
    · simp [rootHom_X_of_ne (v := ⟨t, i⟩) h, ψ, heX' ⟨t, i⟩ h]
  -- averaging over the permutations
  have hinv : ∀ q, (C (algebraMap K A ((Nat.factorial (c s) : K))⁻¹) *
      ∑ g : Equiv.Perm (Fin (c s)), rename g q).IsSymmetric := fun q g' => by
    rw [map_mul, rename_C, map_sum]
    congr 1
    simp only [rename_rename]
    exact Fintype.sum_equiv (Equiv.mulLeft g') _ _ fun g => rfl
  let avg : MvPolynomial (Fin (c s)) A →+ symmetricSubalgebra (Fin (c s)) A :=
    AddMonoidHom.mk' (fun q => (⟨C (algebraMap K A ((Nat.factorial (c s) : K))⁻¹) *
        ∑ g : Equiv.Perm (Fin (c s)), rename g q, hinv q⟩ :
          symmetricSubalgebra (Fin (c s)) A))
      fun x y => Subtype.ext (by simp [map_add, Finset.sum_add_distrib, mul_add])
  let η : MvPolynomial (Fin (c s)) A ≃ₐ[A] symmetricSubalgebra (Fin (c s)) A :=
    esymmAlgEquiv (Fin (c s)) A (Fintype.card_fin _)
  have hη : ∀ p, ((η p : symmetricSubalgebra (Fin (c s)) A) : MvPolynomial (Fin (c s)) A) = ψ p :=
    fun p => esymmAlgHom_apply p
  have havg : ∀ p q, avg (ψ p * q) = η p * avg q := fun p q => by
    refine Subtype.ext ?_
    have hsym : ∀ g : Equiv.Perm (Fin (c s)), rename g (ψ p) = ψ p := fun g => by
      have h := (η p).2 g
      rwa [hη] at h
    simp only [avg, AddMonoidHom.mk'_apply, Subalgebra.coe_mul, hη, map_mul, hsym,
      ← Finset.mul_sum]
    ring
  have havg1 : avg 1 = 1 := by
    refine Subtype.ext ?_
    simp only [avg, AddMonoidHom.mk'_apply, map_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Subalgebra.coe_one, nsmul_eq_mul, mul_one]
    rw [← map_natCast (C (σ := Fin (c s)) (R := A)), ← map_mul, ← map_natCast (algebraMap K A),
      ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_one, map_one]
  refine ⟨AddMonoidHom.mk' (fun q => e.symm (η.symm (avg (e q))))
    (fun x y => by simp only [map_add]), ?_, fun p q => ?_⟩
  · simp [havg1]
  · simp [hcomm, havg]

/-- An element lies in an ideal if its image with roots lies in the ideal of the images. -/
theorem mem_span_of_rootHom_mem (s : S) {G : Set (MvPolynomial (Σ s, Fin (c s)) K)}
    {p : MvPolynomial (Σ s, Fin (c s)) K}
    (h : rootHom c K s p ∈ Ideal.span (rootHom c K s '' G)) : p ∈ Ideal.span G := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_retraction_rootHom (K := K) (c := c) s
  have key : ∀ x ∈ Ideal.span (rootHom c K s '' G), ∀ y, ρ (y * x) ∈ Ideal.span G := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      intro y
      rw [mul_comm, hρ]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span hg)
    | zero => intro y; simp
    | add x x' _ _ hx hx' =>
      intro y
      rw [mul_add, map_add]
      exact add_mem (hx y) (hx' y)
    | smul a x _ hx =>
      intro y
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (y * a)
  have h1 := key _ h 1
  rwa [one_mul, ← mul_one (rootHom c K s p), hρ, hρ1, mul_one] at h1

/-- The substitution of roots is injective. -/
theorem rootHom_injective (s : S) : Function.Injective (rootHom c K s) := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_retraction_rootHom (K := K) (c := c) s
  intro p q h
  have h' : ρ (rootHom c K s p * 1) = ρ (rootHom c K s q * 1) := by rw [h]
  rwa [hρ, hρ, hρ1, mul_one, mul_one] at h'

end FoamCat

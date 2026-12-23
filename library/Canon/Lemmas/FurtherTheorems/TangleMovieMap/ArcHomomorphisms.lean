/-
The morphisms from the complex of an arc to its shifts.
-/
import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.KhovanovRozansky.ForgetChains
import Canon.Lemmas.MatrixFactorization.Component
import Canon.Lemmas.MatrixFactorization.LinearCoprime
import Canon.Lemmas.MatrixFactorization.RankOneRestrict
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The morphisms from the complex of an arc to its shifts

The factorization of an arc from the mark `j` to the mark `i` is given by the two polynomials
`π = (xᵢⁿ⁺¹ - xⱼⁿ⁺¹) / (xᵢ - xⱼ)` and `xᵢ - xⱼ`.  A homomorphism to its grading shift `{q}` is the
multiplication by a polynomial of degree `-q`, and it is homotopic to zero exactly when this
polynomial lies in the ideal of the two.  If there are no other variables, the quotient by this
ideal has the basis `1, xᵢ, …, xᵢⁿ⁻¹`.  The homomorphisms to the shifts `⟨1⟩{q}` are all homotopic
to zero.  The same holds for the morphisms of the complexes with these factorizations in
cohomological degree `0`.

## Main definitions

* `FurtherTheorems.TangleMovie.Arc.toComplexes`: a factorization as a complex with one term.

## Main results

* `FurtherTheorems.TangleMovie.Arc.exists_ne_zero_iff`: the shifts `{q}` with a morphism other than
  zero.
* `FurtherTheorems.TangleMovie.Arc.eq_zero_of_shift`: there is none to the shifts `⟨1⟩{q}`.
* `FurtherTheorems.TangleMovie.Arc.exists_zsmul_eq_zsmul`: any two morphisms are proportional.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky MvPolynomial

namespace FurtherTheorems.TangleMovie.Arc

variable {ι : Type} {n : ℕ} {i j : ι}

/-! ### The two polynomials of an arc -/

/-- The polynomial `π` of an arc with all variables equal. -/
theorem aeval_arcPoly {A : Type} [CommRing A] [Algebra ℚ A] (x : A) :
    aeval (fun _ => x) (arcPoly n (X i : MvPolynomial ι ℚ) (X j)) = (n + 1 : ℕ) * x ^ n := by
  have e := map_arcPoly (aeval fun _ : ι => x).toRingHom n (X i : MvPolynomial ι ℚ) (X j)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at e
  rw [e, arcPoly_diagonal]

/-- With all variables equal to one the polynomial `π` of an arc is not zero. -/
theorem aeval_arcPoly_ne_zero :
    aeval (fun _ => (Polynomial.X : Polynomial ℚ)) (arcPoly n (X i : MvPolynomial ι ℚ) (X j)) ≠
      0 := by
  rw [aeval_arcPoly]
  exact mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) (pow_ne_zero n Polynomial.X_ne_zero)

/-- A homogeneous polynomial with all variables equal is a multiple of a power. -/
theorem aeval_of_hasDegree {A : Type} [CommRing A] [Algebra ℚ A] (x : A) {r : MvPolynomial ι ℚ}
    {k : ℕ} (hr : HasDegree r (2 * k)) :
    aeval (fun _ => x) r = algebraMap ℚ A (∑ d ∈ r.support, coeff d r) * x ^ k := by
  rw [aeval_def, eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := (hasDegree_iff r _).1 hr d (mem_support_iff.1 hd)
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  congr 2
  omega

/-- Modulo the difference of the only two variables a homogeneous polynomial is a multiple of a
power of the one. -/
theorem dvd_sub_of_hasDegree (hι : ∀ v, v = i ∨ v = j) {r : MvPolynomial ι ℚ} {k : ℕ}
    (hr : HasDegree r (2 * k)) : ∃ c : ℚ, X i - X j ∣ r - C c * X i ^ k := by
  refine ⟨∑ d ∈ r.support, coeff d r, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)⟩
  have h : Ideal.Quotient.mkₐ ℚ (Ideal.span {(X i - X j : MvPolynomial ι ℚ)}) =
      (Ideal.Quotient.mkₐ ℚ _).comp (aeval fun _ => X i) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    rcases hι v with rfl | rfl
    · rfl
    · exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)).symm
  refine (DFunLike.congr_fun h r).trans ?_
  rw [AlgHom.comp_apply, aeval_of_hasDegree _ hr]
  rfl

/-- The powers of a variable at an end of an arc lie in the ideal of its two polynomials exactly
from the exponent `n` on. -/
theorem X_pow_mem_span_iff {k : ℕ} :
    (X i : MvPolynomial ι ℚ) ^ k ∈ Ideal.span {arcPoly n (X i) (X j), X i - X j} ↔ n ≤ k := by
  have hn : ((n : ℚ) + 1) ≠ 0 := n.cast_add_one_ne_zero
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, t, e⟩ := Ideal.mem_span_pair.1 h
    have e' := congrArg (aeval fun _ : ι => (Polynomial.X : Polynomial ℚ)) e
    rw [map_add, map_mul, map_mul, map_sub, map_pow, aeval_arcPoly, aeval_X, aeval_X, sub_self,
      mul_zero, add_zero] at e'
    exact (pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X).1
      (Dvd.intro_left _ ((mul_assoc _ _ _).trans e'))
  · have hd : (arcPoly n (X i) (X j) : MvPolynomial ι ℚ) -
        ((n + 1 : ℕ) : MvPolynomial ι ℚ) * X i ^ n ∈
          Ideal.span {(X i - X j : MvPolynomial ι ℚ)} := by
      have hx := Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self (X i - X j : MvPolynomial ι ℚ))
      rw [← Ideal.Quotient.eq, map_arcPoly, ← hx, arcPoly_diagonal, map_mul, map_pow, map_natCast]
    have ha : (X i : MvPolynomial ι ℚ) ^ n ∈ Ideal.span {arcPoly n (X i) (X j), X i - X j} := by
      have h2 := Ideal.mul_mem_left (Ideal.span {arcPoly n (X i) (X j), X i - X j})
        (C ((n : ℚ) + 1)⁻¹) (Ideal.sub_mem _
          (Ideal.subset_span (Set.mem_insert (arcPoly n (X i) (X j)) _))
          (Ideal.span_mono (Set.subset_insert _ _) hd))
      rwa [sub_sub_cancel, ← mul_assoc, ← map_natCast (C (σ := ι)), ← C_mul, Nat.cast_add_one,
        inv_mul_cancel₀ hn, C_1, one_mul] at h2
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    exact Ideal.mul_mem_right _ _ ha

/-! ### Homomorphisms up to homotopy -/

section Homomorphisms

variable {w : MvPolynomial ι ℚ} (h : X i ^ (n + 1) - X j ^ (n + 1) = w) {q : ℤ}

/-- A homomorphism from the factorization of an arc to its grading shift `{q}` is the multiplication
by a polynomial of degree `-q`. -/
theorem exists_smul_of_hom (φ : (arcFactorizationB n i j).ofEq h ⟶
      ((arcFactorizationB n i j).ofEq h).gradingShift q) :
    ∃ r : MvPolynomial ι ℚ, HasDegree r (-q) ∧
      φ.1 = Matrix.toLin' (r • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ), φ.1 = Matrix.toLin' A :=
    ⟨LinearMap.toMatrix' φ.1, (Matrix.toLin'_toMatrix' _).symm⟩
  have hg := φ.2.1
  have hc := φ.2.2
  rw [hA] at hg hc
  replace hg := (isGradedMap_matrix_iff _ _ _ _ A 0 0).1 hg
  replace hc : A * !![0, X i - X j; arcPoly n (X i) (X j), 0] =
      !![0, X i - X j; arcPoly n (X i) (X j), 0] * A :=
    Matrix.toLin'.injective ((Matrix.toLin'_mul _ _).trans (hc.trans (Matrix.toLin'_mul _ _).symm))
  have h₀₁ : A 0 1 = 0 := (hg 1 0).1 (show (0 : ZMod 2) ≠ 1 + 0 by decide)
  have h₁₀ : A 1 0 = 0 := (hg 0 1).1 (show (1 : ZMod 2) ≠ 0 + 0 by decide)
  have h₁₁ : A 1 1 = A 0 0 := by
    have e := congrFun (congrFun hc 1) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at e
    refine mul_right_cancel₀ (fun h0 => aeval_arcPoly_ne_zero (n := n) (i := i) (j := j) ?_)
      ((show A 1 1 * arcPoly n (X i) (X j) = A 0 0 * arcPoly n (X i) (X j) from ?_))
    · rw [h0, map_zero]
    · simpa [mul_comm] using e
  refine ⟨A 0 0, (hg 0 0).2.congr ?_, hA.trans (congrArg _ ?_)⟩
  · show (0 : ℤ) + 0 - (0 + q) = -q
    ring
  · ext k l
    fin_cases k <;> fin_cases l <;> simp [h₀₁, h₁₀, h₁₁]

/-- The multiplication by a homogeneous polynomial on the factorization of an arc is homotopic to
zero exactly when the polynomial lies in the ideal of the two polynomials of the arc. -/
theorem homotopic_zero_iff {r : MvPolynomial ι ℚ} (hr : HasDegree r (-q))
    {φ : (arcFactorizationB n i j).ofEq h ⟶ ((arcFactorizationB n i j).ofEq h).gradingShift q}
    (hφ : φ.1 = Matrix.toLin' (r • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))) :
    GradedFactorization.Homotopic φ 0 ↔ r ∈ Ideal.span {arcPoly n (X i) (X j), X i - X j} := by
  constructor
  · rintro ⟨f, hf, e⟩
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ), f = Matrix.toLin' A :=
      ⟨LinearMap.toMatrix' f, (Matrix.toLin'_toMatrix' _).symm⟩
    subst hA
    have e' : r • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) =
        A * !![0, X i - X j; arcPoly n (X i) (X j), 0] +
          !![0, X i - X j; arcPoly n (X i) (X j), 0] * A := by
      apply Matrix.toLin'.injective
      rw [← hφ, map_add, Matrix.toLin'_mul, Matrix.toLin'_mul]
      exact (sub_zero _).symm.trans e
    have e₀ := congrFun (congrFun e' 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at e₀
    exact Ideal.mem_span_pair.2 ⟨A 0 1, A 1 0, by rw [e₀]; simp [mul_comm]⟩
  · intro hr'
    obtain ⟨s, t, e⟩ := Ideal.mem_span_pair.1 hr'
    have ha : HasDegree (arcPoly n (X i : MvPolynomial ι ℚ) (X j)) (2 * n) :=
      hasDegree_arcPoly n (HasDegree.X i) (HasDegree.X j)
    have hb : HasDegree (X i - X j : MvPolynomial ι ℚ) 2 := (HasDegree.X i).sub (HasDegree.X j)
    have e' : r = degreeComponent (-q - 2 * n) s * arcPoly n (X i) (X j) +
        degreeComponent (-q - 2) t * (X i - X j) := by
      rw [← degreeComponent_mul ha, ← degreeComponent_mul hb, sub_add_cancel, sub_add_cancel,
        ← map_add, e, degreeComponent_of_hasDegree hr]
    have h₀ := hasDegree_degreeComponent (-q - 2 * n) s
    have h₁ := hasDegree_degreeComponent (-q - 2) t
    set s' := degreeComponent (-q - 2 * n) s
    set t' := degreeComponent (-q - 2) t
    refine ⟨Matrix.toLin' !![0, s'; t', 0], (isGradedMap_matrix_iff (G := Fin 2) (H := Fin 2)
      _ _ _ _ _ 1 (-(n + 1))).2 fun g k => ?_, ?_⟩
    · fin_cases g <;> fin_cases k
      · exact ⟨fun _ => rfl, HasDegree.zero _⟩
      · refine ⟨fun hne => absurd rfl hne, h₁.congr ?_⟩
        show -q - 2 = (0 : ℤ) + -(n + 1) - (n + 1 - 2 * n + q)
        ring
      · refine ⟨fun hne => absurd (show (0 : ZMod 2) = 1 + 1 by decide) hne, h₀.congr ?_⟩
        show -q - 2 * n = (n : ℤ) + 1 - 2 * n + -(n + 1) - (0 + q)
        ring
      · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · have e₂ : r • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) =
          !![0, s'; t', 0] * !![0, X i - X j; arcPoly n (X i) (X j), 0] +
            !![0, X i - X j; arcPoly n (X i) (X j), 0] * !![0, s'; t', 0] := by
        rw [e']
        ext k l
        fin_cases k <;> fin_cases l <;> simp [mul_comm, add_comm]
      refine (sub_zero _).trans (hφ.trans ((congrArg _ e₂).trans ?_))
      rw [map_add, Matrix.toLin'_mul, Matrix.toLin'_mul]
      rfl

/-- Every homomorphism from the factorization of an arc with distinct ends to its shift `⟨1⟩{q}` is
homotopic to zero. -/
theorem homotopic_zero_of_shift (hij : i ≠ j) (φ : (arcFactorizationB n i j).ofEq h ⟶
      (((arcFactorizationB n i j).ofEq h).gradingShift q).shift) :
    GradedFactorization.Homotopic φ 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ), φ.1 = Matrix.toLin' A :=
    ⟨LinearMap.toMatrix' φ.1, (Matrix.toLin'_toMatrix' _).symm⟩
  have hg := φ.2.1
  have hc := φ.2.2
  rw [hA] at hg hc
  replace hg := (isGradedMap_matrix_iff _ _ _ _ A 0 0).1 hg
  replace hc : A * !![0, X i - X j; arcPoly n (X i) (X j), 0] =
      -(!![0, X i - X j; arcPoly n (X i) (X j), 0] * A) := by
    apply Matrix.toLin'.injective
    rw [map_neg, Matrix.toLin'_mul, Matrix.toLin'_mul, ← LinearMap.neg_comp]
    exact hc
  have h₀₀ : A 0 0 = 0 := (hg 0 0).1 (show (0 + 1 : ZMod 2) ≠ 0 + 0 by decide)
  have h₁₁ : A 1 1 = 0 := (hg 1 1).1 (show (1 + 1 : ZMod 2) ≠ 1 + 0 by decide)
  have hb : HasDegree (X i - X j : MvPolynomial ι ℚ) 2 := (HasDegree.X i).sub (HasDegree.X j)
  have hb₀ : (X i - X j : MvPolynomial ι ℚ) ≠ 0 := sub_ne_zero.2 fun e => hij (X_injective e)
  have e₀ : A 0 1 * arcPoly n (X i) (X j) = -((X i - X j) * A 1 0) := by
    have e := congrFun (congrFun hc 0) 0
    rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at e
    simpa using e
  -- the difference of the two variables divides the entry `A 0 1`
  obtain ⟨c, hc'⟩ : X i - X j ∣ A 0 1 := by
    refine ((irreducible_of_hasDegree_two hb hb₀).prime.dvd_or_dvd
      (Dvd.intro _ ((mul_neg _ _).trans e₀.symm))).resolve_right fun ⟨c, hc⟩ =>
        aeval_arcPoly_ne_zero (n := n) (i := i) (j := j) ?_
    rw [hc, map_mul, map_sub, aeval_X, aeval_X, sub_self, zero_mul]
  have h₀₁ : A 0 1 = degreeComponent (-1 - n - q) c * (X i - X j) := by
    rw [← degreeComponent_mul hb, ← mul_comm (X i - X j), ← hc']
    refine (degreeComponent_of_hasDegree ((hg 1 0).2.congr ?_)).symm
    show (n : ℤ) + 1 - 2 * n + 0 - (0 + q) = -1 - n - q + 2
    ring
  have hd := hasDegree_degreeComponent (-1 - n - q) c
  set c' := degreeComponent (-1 - n - q) c
  have h₁₀ : A 1 0 = -(arcPoly n (X i) (X j) * c') := by
    apply mul_left_cancel₀ hb₀
    rw [← neg_eq_iff_eq_neg.2 e₀, h₀₁]
    ring
  refine ⟨Matrix.toLin' !![c', 0; 0, 0],
    (isGradedMap_matrix_iff (G := Fin 2) (H := Fin 2) _ _ _ _ _ 1 (-(n + 1))).2 fun g k => ?_, ?_⟩
  · fin_cases g <;> fin_cases k
    · refine ⟨fun hne => absurd (show (0 + 1 : ZMod 2) = 0 + 1 from rfl) hne, hd.congr ?_⟩
      show -1 - n - q = (0 : ℤ) + -(n + 1) - (0 + q)
      ring
    all_goals exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · have e : A = !![c', 0; 0, 0] * !![0, X i - X j; arcPoly n (X i) (X j), 0] +
        -(!![0, X i - X j; arcPoly n (X i) (X j), 0] * !![c', 0; 0, 0]) := by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [h₀₀, h₀₁, h₁₀, h₁₁]
    refine (sub_zero _).trans (hA.trans ((congrArg _ e).trans ?_))
    rw [map_add, map_neg, Matrix.toLin'_mul, Matrix.toLin'_mul, ← LinearMap.neg_comp]
    rfl

/-- The multiplication by a polynomial of degree `-q`, from the factorization of an arc to its
grading shift `{q}`. -/
noncomputable def smulHom {r : MvPolynomial ι ℚ} (hr : HasDegree r (-q)) :
    (arcFactorizationB n i j).ofEq h ⟶ ((arcFactorizationB n i j).ofEq h).gradingShift q :=
  ⟨Matrix.toLin' (r • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))),
    (isGradedMap_matrix_iff (G := Fin 2) (H := Fin 2) _ _ _ _ _ 0 0).2 fun g k => by
      rw [Matrix.smul_apply, smul_eq_mul]
      by_cases hk : k = g
      · subst hk
        rw [Matrix.one_apply_eq, mul_one]
        refine ⟨fun hne => absurd (add_zero _).symm hne, hr.congr ?_⟩
        show -q = _ + 0 - (_ + q)
        ring
      · rw [Matrix.one_apply_ne hk, mul_zero]
        exact ⟨fun _ => rfl, HasDegree.zero _⟩, by
    show Matrix.toLin' _ ∘ₗ Matrix.toLin' !![0, X i - X j; arcPoly n (X i) (X j), 0] =
      Matrix.toLin' !![0, X i - X j; arcPoly n (X i) (X j), 0] ∘ₗ Matrix.toLin' _
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      mul_one]⟩

end Homomorphisms

/-! ### Complexes with one term -/

section Complexes

variable {w : MvPolynomial ι ℚ}

/-- A factorization as a complex with this one term, in cohomological degree `0`, in the homotopy
category of complexes over the homotopy category of factorizations. -/
noncomputable def toComplexes (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) :
    GradedFactorization ι n w ⥤ HomotopyCategory (hmfAll ι n w) (ComplexShape.up ℤ) :=
  toHmfAll ι n w ⋙ HomologicalComplex.single _ _ 0 ⋙ HomotopyCategory.quotient _ _

instance : (toComplexes ι n w).Full :=
  inferInstanceAs (toHmfAll ι n w ⋙ HomologicalComplex.single _ _ 0 ⋙
    HomotopyCategory.quotient _ _).Full

instance : (toComplexes ι n w).Additive :=
  inferInstanceAs (toHmfAll ι n w ⋙ HomologicalComplex.single _ _ 0 ⋙
    HomotopyCategory.quotient _ _).Additive

/-- Between complexes with one term in cohomological degree `0` a morphism is zero exactly when the
homomorphism of factorizations is homotopic to zero. -/
theorem toComplexes_map_eq_zero_iff {M N : GradedFactorization ι n w} (f : M ⟶ N) :
    (toComplexes ι n w).map f = 0 ↔ GradedFactorization.Homotopic f 0 := by
  rw [← toHmfAll_map_eq_iff, Functor.map_zero]
  constructor
  · intro h
    have H := (HomotopyCategory.homotopyOfEq _ _
      (h.trans ((HomotopyCategory.quotient _ _).map_zero _ _).symm)).comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp), HomologicalComplex.single_obj_d,
      HomologicalComplex.single_obj_d, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add,
      HomologicalComplex.single_map_f_self, HomologicalComplex.zero_f] at H
    rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at H
  · intro h
    show (HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.single _ _ 0).map ((toHmfAll ι n w).map f)) = 0
    rw [h, Functor.map_zero, Functor.map_zero]

variable (h : X i ^ (n + 1) - X j ^ (n + 1) = w) {q : ℤ}

/-- From the complex of an arc with no other marks to its shift `{q}` there is a morphism other than
zero exactly for `q = 0, -2, …, -2 (n - 1)`. -/
theorem exists_ne_zero_iff (hι : ∀ v, v = i ∨ v = j) :
    (∃ φ : (toComplexes ι n w).obj ((arcFactorizationB n i j).ofEq h) ⟶
      (toComplexes ι n w).obj (((arcFactorizationB n i j).ofEq h).gradingShift q), φ ≠ 0) ↔
      ∃ k < n, q = -2 * (k : ℤ) := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨f, rfl⟩ := (toComplexes ι n w).map_surjective φ
    obtain ⟨r, hr, hf⟩ := exists_smul_of_hom h f
    rw [Ne, toComplexes_map_eq_zero_iff, homotopic_zero_iff h hr hf] at hφ
    obtain ⟨d, hd⟩ := ne_zero_iff.1 fun h0 : r = 0 => hφ (h0 ▸ Ideal.zero_mem _)
    have hk := (hasDegree_iff r _).1 hr d hd
    refine ⟨Finsupp.degree d, ?_, by linarith⟩
    by_contra hn
    obtain ⟨c, s, e⟩ := dvd_sub_of_hasDegree hι (hr.congr hk.symm)
    rw [sub_eq_iff_eq_add.1 e] at hφ
    exact hφ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (X_pow_mem_span_iff.2 (not_lt.1 hn))))
  · rintro ⟨k, hk, rfl⟩
    have hr : HasDegree (X i ^ k : MvPolynomial ι ℚ) (-(-2 * k)) :=
      ((HasDegree.X i).pow k).congr (by ring)
    refine ⟨(toComplexes ι n w).map (smulHom h hr), fun h0 => ?_⟩
    rw [toComplexes_map_eq_zero_iff, homotopic_zero_iff h hr rfl, X_pow_mem_span_iff] at h0
    exact absurd hk (not_lt.2 h0)

/-- Every morphism from the complex of an arc with distinct ends to its shift `⟨1⟩{q}` is zero. -/
theorem eq_zero_of_shift (hij : i ≠ j)
    (φ : (toComplexes ι n w).obj ((arcFactorizationB n i j).ofEq h) ⟶
      (toComplexes ι n w).obj (((arcFactorizationB n i j).ofEq h).gradingShift q).shift) :
    φ = 0 := by
  obtain ⟨f, rfl⟩ := (toComplexes ι n w).map_surjective φ
  exact (toComplexes_map_eq_zero_iff f).2 (homotopic_zero_of_shift h hij f)

/-- Any two morphisms from the complex of an arc with no other marks to its shift `{q}` are
proportional. -/
theorem exists_zsmul_eq_zsmul (hι : ∀ v, v = i ∨ v = j)
    (φ ψ : (toComplexes ι n w).obj ((arcFactorizationB n i j).ofEq h) ⟶
      (toComplexes ι n w).obj (((arcFactorizationB n i j).ofEq h).gradingShift q)) :
    ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ s • φ = t • ψ := by
  obtain ⟨f, rfl⟩ := (toComplexes ι n w).map_surjective φ
  obtain ⟨g, rfl⟩ := (toComplexes ι n w).map_surjective ψ
  obtain ⟨r, hr, hf⟩ := exists_smul_of_hom h f
  obtain ⟨r', hr', hg⟩ := exists_smul_of_hom h g
  have key : ∀ s t : ℤ, X i - X j ∣ (s : MvPolynomial ι ℚ) * r - t * r' →
      s • (toComplexes ι n w).map f = t • (toComplexes ι n w).map g := by
    intro s t hst
    have hz : ∀ (s : ℤ) {r : MvPolynomial ι ℚ}, HasDegree r (-q) →
        HasDegree ((s : MvPolynomial ι ℚ) * r) (-q) := fun s r hr => by
      rw [← map_intCast (C : ℚ →+* MvPolynomial ι ℚ)]
      exact ((HasDegree.C _).mul hr).congr (zero_add _)
    have e : (s • f - t • g).1 = Matrix.toLin' (((s : MvPolynomial ι ℚ) * r - t * r') •
        (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))) := by
      refine (show (s • f - t • g).1 = s • f.1 - t • g.1 from rfl).trans ?_
      rw [hf, hg, sub_smul, map_sub, mul_smul, mul_smul, Int.cast_smul_eq_zsmul,
        Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul]
      rfl
    rw [← sub_eq_zero, ← Functor.map_zsmul, ← Functor.map_zsmul, ← Functor.map_sub,
      toComplexes_map_eq_zero_iff, homotopic_zero_iff h ((hz s hr).sub (hz t hr')) e]
    exact Ideal.mem_of_dvd _ hst (Ideal.subset_span (by simp))
  by_cases h0 : r = 0
  · exact ⟨1, 0, .inl one_ne_zero, key 1 0 (by simp [h0])⟩
  obtain ⟨d, hd⟩ := ne_zero_iff.1 h0
  have hk := (hasDegree_iff r _).1 hr d hd
  obtain ⟨c, e⟩ := dvd_sub_of_hasDegree hι (hr.congr hk.symm)
  obtain ⟨c', e'⟩ := dvd_sub_of_hasDegree hι (hr'.congr hk.symm)
  by_cases hc : c = 0
  · exact ⟨1, 0, .inl one_ne_zero, key 1 0 (by simpa [hc] using e)⟩
  refine ⟨c'.num * c.den, c.num * c'.den, .inr (mul_ne_zero (Rat.num_ne_zero.2 hc)
    (Nat.cast_ne_zero.2 c'.den_ne_zero)), key _ _ ?_⟩
  have hq : ((c'.num * c.den : ℤ) : ℚ) * c = ((c.num * c'.den : ℤ) : ℚ) * c' := by
    have h₁ := Rat.mul_den_eq_num c
    have h₂ := Rat.mul_den_eq_num c'
    push_cast
    rw [← h₁, ← h₂]
    ring
  have h₁ := (e.mul_left ((c'.num * c.den : ℤ) : MvPolynomial ι ℚ)).sub
    (e'.mul_left ((c.num * c'.den : ℤ) : MvPolynomial ι ℚ))
  convert h₁ using 1
  have h₂ := congrArg (fun x => (C x : MvPolynomial ι ℚ) * X i ^ Finsupp.degree d) hq
  simp only [map_mul, map_intCast] at h₂
  linear_combination h₂

end Complexes

end FurtherTheorems.TangleMovie.Arc

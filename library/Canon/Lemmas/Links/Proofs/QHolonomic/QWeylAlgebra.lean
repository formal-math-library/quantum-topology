import Canon.Lemmas.QHolonomic.Action
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomic
import Canon.RingTheory.WeylAlgebra.Quantum

/-!
# The q-Weyl algebra as a skew monoid algebra and by generators and relations

The library defines the q-Weyl algebra in `r` variables over a commutative ring as a quotient of a
free algebra, and a second time as the skew monoid algebra `Canon.QWeylAlgebra` of polynomials in
the multiplication operators, twisted by the monoid of shifts. This file proves that the two
algebras are isomorphic by a map that keeps the generators, and that this map respects the actions
on functions of `r` natural numbers, hence the recursion ideals.

## Main definitions

* `Published.Links.QWeyl.algebraEquiv`: the isomorphism with `QHolonomic.QWeylAlgebra`.
* `Published.Links.QWeyl.quotientEquiv`: the isomorphism with `QWeylAlgebra`.

## Main results

* `Published.Links.QWeyl.toEnd_algebraEquiv`: the actions on functions agree.
* `Published.Links.QWeyl.mem_recursionIdeal_iff`: the recursion ideals agree.
-/

noncomputable section

namespace Published.Links.QWeyl

open MvPolynomial

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

section Commuting

variable {σ : Type*}

open scoped IsMulCommutative in
/-- The value of a polynomial at pairwise commuting elements of an algebra that need not be
commutative. -/
def commutingAeval (x : σ → B) (hx : ∀ i j, x i * x j = x j * x i) : MvPolynomial σ R →ₐ[R] B :=
  haveI : IsMulCommutative (Algebra.adjoin R (Set.range x)) :=
    Algebra.isMulCommutative_adjoin R (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hx i j)
  (Algebra.adjoin R (Set.range x)).val.comp
    (aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

@[simp]
theorem commutingAeval_X (x : σ → B) (hx : ∀ i j, x i * x j = x j * x i) (i : σ) :
    commutingAeval (R := R) x hx (X i) = x i := by
  simp [commutingAeval]

end Commuting

section Lift

variable {q : Rˣ} {r : ℕ}

theorem mvPolynomialScale_C (u : Fin r → R) (a : R) : Canon.mvPolynomialScale u (C a) = C a := by
  simp [Canon.mvPolynomialScale]

theorem mvPolynomialScale_X (u : Fin r → R) (i : Fin r) :
    Canon.mvPolynomialScale u (X i) = C (u i) * X i := by
  simp [Canon.mvPolynomialScale]

theorem mvPolynomialScale_monomial (u : Fin r → R) (s : Fin r →₀ ℕ) (a : R) :
    Canon.mvPolynomialScale u (monomial s a) = (∏ i, u i ^ s i) • monomial s a := by
  rw [Canon.mvPolynomialScale, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), smul_eq_C_mul]
  ring

variable {x y : Fin r → B}

/-- A polynomial in the `y j` moves past `x i` when its `i`-th variable is multiplied by `q`. -/
theorem commutingAeval_mul (hy : ∀ i j, y i * y j = y j * y i)
    (hxy : ∀ i j, i ≠ j → x i * y j = y j * x i) (hyx : ∀ i, y i * x i = (q : R) • (x i * y i))
    (i : Fin r) (p : MvPolynomial (Fin r) R) :
    commutingAeval y hy p * x i =
      x i * commutingAeval y hy (Canon.mvPolynomialScale (Function.update 1 i (q : R)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [mvPolynomialScale_C, algHom_C, Algebra.commutes]
  | add p p' hp hp' => rw [map_add, map_add, map_add, add_mul, mul_add, hp, hp']
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, mvPolynomialScale_X, map_mul, algHom_C, commutingAeval_X,
      mul_assoc]
    obtain rfl | hij := eq_or_ne j i
    · rw [hyx, mul_smul_comm, ← mul_assoc, hp, Function.update_self, mul_assoc,
        ← Algebra.smul_def, mul_smul_comm, mul_smul_comm]
    · rw [← hxy i j hij.symm, ← mul_assoc, hp, Function.update_of_ne hij, Pi.one_apply, map_one,
        one_mul, mul_assoc]

/-- The monomial in pairwise commuting elements with the given exponents. -/
def commutingPow (y : Fin r → B) (hy : ∀ i j, y i * y j = y j * y i) :
    Canon.QShift q (Fin r → ℕ) →* B where
  toFun k := commutingAeval (R := R) y hy (monomial (Finsupp.equivFunOnFinite.symm k.exp) 1)
  map_one' := by
    have h : Finsupp.equivFunOnFinite.symm (0 : Fin r → ℕ) = 0 := by ext; simp
    rw [Canon.QShift.exp_one, h, ← C_apply, C_1, map_one]
  map_mul' k l := by
    have h : Finsupp.equivFunOnFinite.symm (k.exp + l.exp) =
        Finsupp.equivFunOnFinite.symm k.exp + Finsupp.equivFunOnFinite.symm l.exp := by ext; simp
    rw [Canon.QShift.exp_mul, h, ← map_mul, monomial_mul, one_mul]

theorem commutingPow_single (hy : ∀ i j, y i * y j = y j * y i) (i : Fin r) :
    commutingPow (R := R) (q := q) y hy (Canon.QShift.of q (Pi.single i 1)) = y i := by
  have h : Finsupp.equivFunOnFinite.symm (Pi.single i 1 : Fin r → ℕ) = Finsupp.single i 1 := by
    ext; simp
  change commutingAeval (R := R) y hy
    (monomial (Finsupp.equivFunOnFinite.symm (Pi.single i 1)) 1) = _
  rw [h]
  exact commutingAeval_X y hy i

/-- A monomial in the `y j` moves past `x i` at the cost of a power of `q`. -/
theorem commutingPow_mul (hy : ∀ i j, y i * y j = y j * y i)
    (hxy : ∀ i j, i ≠ j → x i * y j = y j * x i) (hyx : ∀ i, y i * x i = (q : R) • (x i * y i))
    (i : Fin r) (k : Canon.QShift q (Fin r → ℕ)) :
    commutingPow (R := R) y hy k * x i =
      (q : R) ^ k.exp i • (x i * commutingPow (R := R) y hy k) := by
  have h := commutingAeval_mul hy hxy hyx i (monomial (Finsupp.equivFunOnFinite.symm k.exp) 1)
  rw [mvPolynomialScale_monomial, map_smul, mul_smul_comm, Finset.prod_eq_single i
    (fun j _ hj => by rw [Function.update_of_ne hj, Pi.one_apply, one_pow]) (by simp),
    Function.update_self] at h
  exact h

/-- A monomial in the `y j` moves past a polynomial in the `x i` when the variables of the latter
are multiplied by powers of `q`. -/
theorem commutingPow_mul_commutingAeval (hx : ∀ i j, x i * x j = x j * x i)
    (hy : ∀ i j, y i * y j = y j * y i) (hxy : ∀ i j, i ≠ j → x i * y j = y j * x i)
    (hyx : ∀ i, y i * x i = (q : R) • (x i * y i)) (k : Canon.QShift q (Fin r → ℕ))
    (p : MvPolynomial (Fin r) R) :
    commutingAeval x hx (k • p) * commutingPow (R := R) y hy k =
      commutingPow (R := R) y hy k * commutingAeval x hx p := by
  rw [Canon.QShift.smul_mvPolynomial_def]
  induction p using MvPolynomial.induction_on with
  | C a => rw [mvPolynomialScale_C, algHom_C, Algebra.commutes]
  | add p p' hp hp' => rw [map_add, map_add, map_add, add_mul, mul_add, hp, hp']
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, mvPolynomialScale_X, map_mul, algHom_C, commutingAeval_X,
      ← mul_assoc (commutingPow y hy k), ← hp, mul_assoc, mul_assoc, mul_assoc,
      commutingPow_mul hy hxy hyx, ← Algebra.smul_def]

/-- The universal property of the skew monoid algebra `Canon.QWeylAlgebra`: elements `x i`, `y i` of
an algebra that satisfy the relations of the q-Weyl algebra are the images of the generators `Q i`,
`E i` under an algebra map. -/
def skewLift (hx : ∀ i j, x i * x j = x j * x i) (hy : ∀ i j, y i * y j = y j * y i)
    (hxy : ∀ i j, i ≠ j → x i * y j = y j * x i) (hyx : ∀ i, y i * x i = (q : R) • (x i * y i)) :
    Canon.QWeylAlgebra R q r →ₐ[R] B :=
  SkewMonoidAlgebra.liftNCAlgHom (commutingAeval x hx) (commutingPow (R := R) y hy)
    (commutingPow_mul_commutingAeval hx hy hxy hyx _ _)

variable (hx : ∀ i j, x i * x j = x j * x i) (hy : ∀ i j, y i * y j = y j * y i)
  (hxy : ∀ i j, i ≠ j → x i * y j = y j * x i) (hyx : ∀ i, y i * x i = (q : R) • (x i * y i))

theorem skewLift_term (p : MvPolynomial (Fin r) R) (k : Fin r → ℕ) :
    skewLift hx hy hxy hyx (Canon.QWeylAlgebra.term q p k) =
      commutingAeval x hx p * commutingPow (R := R) y hy (Canon.QShift.of q k) :=
  SkewMonoidAlgebra.liftNC_single _ _ _ _

theorem skewLift_Q (i : Fin r) :
    skewLift hx hy hxy hyx (Canon.QWeylAlgebra.Q q i) = x i := by
  rw [Canon.QWeylAlgebra.Q, skewLift_term, Canon.QShift.of_zero, map_one, mul_one,
    commutingAeval_X]

theorem skewLift_E (i : Fin r) :
    skewLift hx hy hxy hyx (Canon.QWeylAlgebra.E q i) = y i := by
  rw [Canon.QWeylAlgebra.E, skewLift_term, map_one, one_mul, commutingPow_single]

/-- Two algebra maps out of `Canon.QWeylAlgebra` that agree on the generators are equal. -/
theorem skewHom_ext {f g : Canon.QWeylAlgebra R q r →ₐ[R] B}
    (hQ : ∀ i, f (Canon.QWeylAlgebra.Q q i) = g (Canon.QWeylAlgebra.Q q i))
    (hE : ∀ i, f (Canon.QWeylAlgebra.E q i) = g (Canon.QWeylAlgebra.E q i)) : f = g := by
  refine AlgHom.ext fun P => ?_
  induction P using SkewMonoidAlgebra.induction_on with
  | zero => rw [map_zero, map_zero]
  | add P P' hP hP' => rw [map_add, map_add, hP, hP']
  | single k p =>
    have hk : f (Canon.QWeylAlgebra.term q 1 k.exp) = g (Canon.QWeylAlgebra.term q 1 k.exp) := by
      have key : ∀ k : Canon.QShift q (Fin r → ℕ), k ∈ MonoidHom.eqLocusM
          ((f : Canon.QWeylAlgebra R q r →* B).comp (SkewMonoidAlgebra.of _ _))
          ((g : Canon.QWeylAlgebra R q r →* B).comp (SkewMonoidAlgebra.of _ _)) := fun k => by
        have h : k = ∏ i, Canon.QShift.of q (Pi.single i 1) ^ k.exp i := by
          refine Multiplicative.toAdd.injective ?_
          change k.exp = Multiplicative.toAdd (∏ i, Multiplicative.ofAdd (Pi.single i 1) ^ k.exp i)
          rw [toAdd_prod]
          ext j
          simp [Pi.single_apply]
        rw [h]
        exact prod_mem fun i _ => pow_mem (hE i) _
      exact key k
    have hp : f (Canon.QWeylAlgebra.term q p 0) = g (Canon.QWeylAlgebra.term q p 0) := by
      induction p using MvPolynomial.induction_on with
      | C a => exact (f.commutes a).trans (g.commutes a).symm
      | add p p' hp hp' =>
        have h : Canon.QWeylAlgebra.term q (p + p') 0 =
            Canon.QWeylAlgebra.term q p 0 + Canon.QWeylAlgebra.term q p' 0 :=
          SkewMonoidAlgebra.single_add _ _ _
        rw [h, map_add, map_add, hp, hp']
      | mul_X p i hp =>
        have h : Canon.QWeylAlgebra.term q (p * X i) 0 =
            Canon.QWeylAlgebra.term q p 0 * Canon.QWeylAlgebra.Q q i := by
          simp [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.term_mul_term, mvPolynomialScale_X]
        rw [h, map_mul, map_mul, hp, hQ]
    have h : SkewMonoidAlgebra.single k p =
        Canon.QWeylAlgebra.term q p 0 * Canon.QWeylAlgebra.term q 1 k.exp := by
      rw [Canon.QWeylAlgebra.term_mul_term, map_one, mul_one, zero_add]
      rfl
    rw [h, map_mul, map_mul, hp, hk]

end Lift

section Equivalence

variable (q : Rˣ) (r : ℕ)

theorem skew_Q_mul_Q (i j : Fin r) : Canon.QWeylAlgebra.Q q i * Canon.QWeylAlgebra.Q q j =
    Canon.QWeylAlgebra.Q q j * Canon.QWeylAlgebra.Q q i := by
  simp [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.term_mul_term, mvPolynomialScale_X, mul_comm]

theorem skew_E_mul_E (i j : Fin r) : Canon.QWeylAlgebra.E q i * Canon.QWeylAlgebra.E q j =
    Canon.QWeylAlgebra.E q j * Canon.QWeylAlgebra.E q i := by
  simp [Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.term_mul_term, add_comm]

/-- The q-Weyl algebras `Canon.QWeylAlgebra` and `QHolonomic.QWeylAlgebra` in `r` variables are
isomorphic, by the isomorphism that keeps the generators. -/
def algebraEquiv :
    Canon.QWeylAlgebra R q r ≃ₐ[R] _root_.QHolonomic.QWeylAlgebra R (q : R) (Fin r) :=
  AlgEquiv.ofAlgHom
    (skewLift _root_.QHolonomic.QWeylAlgebra.Q_mul_Q _root_.QHolonomic.QWeylAlgebra.E_mul_E
      (fun _ _ h => _root_.QHolonomic.QWeylAlgebra.Q_mul_E h)
      _root_.QHolonomic.QWeylAlgebra.E_mul_Q)
    (_root_.QHolonomic.QWeylAlgebra.lift
      (Sum.elim (Canon.QWeylAlgebra.Q q) (Canon.QWeylAlgebra.E q))
      (_root_.QHolonomic.QWeylAlgebra.lift_eq_of_rel _ _ (Canon.QWeylAlgebra.E_mul_Q q)
        (fun _ _ h => (Canon.QWeylAlgebra.E_mul_Q_of_ne q h.symm).symm) (skew_Q_mul_Q q r)
        (skew_E_mul_E q r)))
    (_root_.QHolonomic.QWeylAlgebra.algHom_ext
      (fun i => by simp [_root_.QHolonomic.QWeylAlgebra.lift_Q, skewLift_Q])
      (fun i => by simp [_root_.QHolonomic.QWeylAlgebra.lift_E, skewLift_E]))
    (skewHom_ext (fun i => by simp [_root_.QHolonomic.QWeylAlgebra.lift_Q, skewLift_Q])
      (fun i => by simp [_root_.QHolonomic.QWeylAlgebra.lift_E, skewLift_E]))

/-- The isomorphism sends `Canon.QWeylAlgebra.Q` to `QHolonomic.QWeylAlgebra.Q`. -/
@[simp]
theorem algebraEquiv_Q (i : Fin r) : algebraEquiv q r (Canon.QWeylAlgebra.Q q i) =
    _root_.QHolonomic.QWeylAlgebra.Q (q : R) i :=
  skewLift_Q _ _ (fun _ _ h => _root_.QHolonomic.QWeylAlgebra.Q_mul_E h)
    _root_.QHolonomic.QWeylAlgebra.E_mul_Q i

/-- The isomorphism sends `Canon.QWeylAlgebra.E` to `QHolonomic.QWeylAlgebra.E`. -/
@[simp]
theorem algebraEquiv_E (i : Fin r) : algebraEquiv q r (Canon.QWeylAlgebra.E q i) =
    _root_.QHolonomic.QWeylAlgebra.E (q : R) i :=
  skewLift_E _ _ (fun _ _ h => _root_.QHolonomic.QWeylAlgebra.Q_mul_E h)
    _root_.QHolonomic.QWeylAlgebra.E_mul_Q i

end Equivalence

section Quotient

variable (q : Rˣ) (ι : Type*)

/-- The two presentations of the q-Weyl algebra, `QWeylAlgebra` and `QHolonomic.QWeylAlgebra`, give
isomorphic algebras, by the isomorphism that keeps the generators. -/
def presentationEquiv :
    _root_.QWeylAlgebra R q ι ≃ₐ[R] _root_.QHolonomic.QWeylAlgebra R (q : R) ι :=
  have hrel {x y} (h : _root_.QWeylAlgebra.Rel R q ι x y) :
      RingQuot.mkAlgHom R (_root_.QWeylAlgebra.Rel R q ι) x = RingQuot.mkAlgHom R _ y :=
    RingQuot.mkAlgHom_rel R h
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim (_root_.QHolonomic.QWeylAlgebra.Q (q : R))
      (_root_.QHolonomic.QWeylAlgebra.E (q : R))), fun _ _ h => by
        induction h with
        | QQ i j => simpa using _root_.QHolonomic.QWeylAlgebra.Q_mul_Q i j
        | EE i j => simpa using _root_.QHolonomic.QWeylAlgebra.E_mul_E i j
        | QE i j h => simpa using _root_.QHolonomic.QWeylAlgebra.Q_mul_E h
        | EQ i => simpa [← Algebra.smul_def] using _root_.QHolonomic.QWeylAlgebra.E_mul_Q i⟩)
    (_root_.QHolonomic.QWeylAlgebra.lift
      (Sum.elim (_root_.QWeylAlgebra.Q (q := q)) (_root_.QWeylAlgebra.E (q := q)))
      (_root_.QHolonomic.QWeylAlgebra.lift_eq_of_rel _ _
        (fun i => by
          simpa [Algebra.smul_def, _root_.QWeylAlgebra.Q, _root_.QWeylAlgebra.E] using hrel (.EQ i))
        (fun i j h => by
          simpa [_root_.QWeylAlgebra.Q, _root_.QWeylAlgebra.E] using hrel (.QE i j h))
        (fun i j => by simpa [_root_.QWeylAlgebra.Q] using hrel (.QQ i j))
        (fun i j => by simpa [_root_.QWeylAlgebra.E] using hrel (.EE i j))))
    (_root_.QHolonomic.QWeylAlgebra.algHom_ext
      (fun i => by simp [_root_.QHolonomic.QWeylAlgebra.lift_Q, _root_.QWeylAlgebra.Q])
      (fun i => by simp [_root_.QHolonomic.QWeylAlgebra.lift_E, _root_.QWeylAlgebra.E]))
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => by
      rcases x with i | i
      · simp [_root_.QHolonomic.QWeylAlgebra.lift_Q, _root_.QWeylAlgebra.Q]
      · simp [_root_.QHolonomic.QWeylAlgebra.lift_E, _root_.QWeylAlgebra.E])))

variable {ι}

@[simp]
theorem presentationEquiv_Q (i : ι) : presentationEquiv q ι (_root_.QWeylAlgebra.Q i) =
    _root_.QHolonomic.QWeylAlgebra.Q (q : R) i := by
  simp [presentationEquiv, _root_.QWeylAlgebra.Q]

@[simp]
theorem presentationEquiv_E (i : ι) : presentationEquiv q ι (_root_.QWeylAlgebra.E i) =
    _root_.QHolonomic.QWeylAlgebra.E (q : R) i := by
  simp [presentationEquiv, _root_.QWeylAlgebra.E]

/-- The q-Weyl algebra `Canon.QWeylAlgebra` in `r` variables and the q-Weyl algebra `QWeylAlgebra`
on the index type `Fin r` are isomorphic, by the isomorphism that keeps the generators. -/
def quotientEquiv (r : ℕ) : Canon.QWeylAlgebra R q r ≃ₐ[R] _root_.QWeylAlgebra R q (Fin r) :=
  (algebraEquiv q r).trans (presentationEquiv q (Fin r)).symm

/-- The generator `Canon.QWeylAlgebra.Q` corresponds to the generator `QWeylAlgebra.Q`. -/
@[simp]
theorem quotientEquiv_Q {r : ℕ} (i : Fin r) :
    quotientEquiv q r (Canon.QWeylAlgebra.Q q i) = _root_.QWeylAlgebra.Q i := by
  simp [quotientEquiv, AlgEquiv.symm_apply_eq]

/-- The generator `Canon.QWeylAlgebra.E` corresponds to the generator `QWeylAlgebra.E`. -/
@[simp]
theorem quotientEquiv_E {r : ℕ} (i : Fin r) :
    quotientEquiv q r (Canon.QWeylAlgebra.E q i) = _root_.QWeylAlgebra.E i := by
  simp [quotientEquiv, AlgEquiv.symm_apply_eq]

end Quotient

section Action

variable (q : Rˣ) {r : ℕ} (V : Type*) [AddCommGroup V] [Module R V]

/-- The action `Canon.QWeylAlgebra.act` on functions of `r` natural numbers is linear. -/
def actHom : Canon.QWeylAlgebra R q r →ₐ[R] Module.End R ((Fin r → ℕ) → V) :=
  { Canon.QWeylAlgebra.act q with
    commutes' := fun a => by
      ext f n
      exact (Canon.QWeylAlgebra.act_term q (C a) 0 f n).trans (by simp) }

theorem actHom_Q_apply (i : Fin r) (f : (Fin r → ℕ) → V) (n : Fin r → ℕ) :
    actHom q V (Canon.QWeylAlgebra.Q q i) f n = (q : R) ^ n i • f n :=
  (Canon.QWeylAlgebra.act_term q (X i) 0 f n).trans (by simp)

theorem actHom_E_apply (i : Fin r) (f : (Fin r → ℕ) → V) (n : Fin r → ℕ) :
    actHom q V (Canon.QWeylAlgebra.E q i) f n = f (n + Pi.single i 1) :=
  (Canon.QWeylAlgebra.act_term q 1 (Pi.single i 1) f n).trans (by simp)

variable {V}

/-- The actions of the two q-Weyl algebras on functions of `r` natural numbers agree under the
isomorphism that keeps the generators. -/
theorem toEnd_algebraEquiv (P : Canon.QWeylAlgebra R q r) (f : (Fin r → ℕ) → V) :
    _root_.QHolonomic.QWeylAlgebra.toEnd V (q : R) (algebraEquiv q r P) f =
      Canon.QWeylAlgebra.act q P f := by
  have h : (_root_.QHolonomic.QWeylAlgebra.toEnd V (q : R)).comp
      (algebraEquiv q r : Canon.QWeylAlgebra R q r →ₐ[R] _) = actHom q V := by
    refine skewHom_ext (fun i => ?_) fun i => ?_ <;> ext f n
    · simp [actHom_Q_apply, _root_.QHolonomic.QWeylAlgebra.toEnd_Q_apply]
    · simp [actHom_E_apply, _root_.QHolonomic.QWeylAlgebra.toEnd_E_apply]
  exact LinearMap.congr_fun (AlgHom.congr_fun h P) f

/-- The recursion ideals `Canon.recursionIdeal` and `QHolonomic.recursionIdeal` of a function of `r`
natural numbers agree: the isomorphism of the two q-Weyl algebras that keeps the generators carries
one onto the other. -/
theorem mem_recursionIdeal_iff {P : Canon.QWeylAlgebra R q r} {f : (Fin r → ℕ) → V} :
    algebraEquiv q r P ∈ _root_.QHolonomic.recursionIdeal (q : R) f ↔
      P ∈ Canon.recursionIdeal q f := by
  rw [_root_.QHolonomic.mem_recursionIdeal, toEnd_algebraEquiv]
  rfl

/-- The recursion ideal `Canon.recursionIdeal` is the preimage of `QHolonomic.recursionIdeal` under
the isomorphism of the two q-Weyl algebras. -/
theorem comap_recursionIdeal (f : (Fin r → ℕ) → V) :
    (_root_.QHolonomic.recursionIdeal (q : R) f).comap (algebraEquiv q r) =
      Canon.recursionIdeal q f :=
  Ideal.ext fun _ => mem_recursionIdeal_iff q

end Action

end Published.Links.QWeyl

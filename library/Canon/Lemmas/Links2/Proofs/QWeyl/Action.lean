import Canon.Other.Proofs.KnotPolynomial.QHolonomic
import Canon.RingTheory.WeylAlgebra.Quantum
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The `q`-Weyl algebra of the proofs and the official one

The proofs define the `q`-Weyl algebra in `r` variables as a skew monoid algebra
(`Canon.QWeylAlgebra`), the official definition by generators and relations (`QWeylAlgebra`). The
two algebras are isomorphic, generator by generator, and the isomorphism carries the action of the
first on functions of `r` natural numbers to the action of the second.

## Main statements

* `Published2.Links.QWeyl.algebraEquiv`: the isomorphism of the two algebras.
* `Published2.Links.QWeyl.act_algebraEquiv`: it carries one action to the other.
-/

noncomputable section

open SkewMonoidAlgebra

namespace Published2.Links.QWeyl

variable {R : Type*} [CommRing R] {q : Rˣ} {r : ℕ}

section Presented

variable {ι : Type*}

/-- The generators `Q i` of the presented `q`-Weyl algebra commute. -/
theorem Q_mul_Q (i j : ι) :
    (QWeylAlgebra.Q i * QWeylAlgebra.Q j : QWeylAlgebra R q ι) =
      QWeylAlgebra.Q j * QWeylAlgebra.Q i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel R (.QQ i j)).trans (map_mul _ _ _))

/-- The generators `E i` of the presented `q`-Weyl algebra commute. -/
theorem E_mul_E (i j : ι) :
    (QWeylAlgebra.E i * QWeylAlgebra.E j : QWeylAlgebra R q ι) =
      QWeylAlgebra.E j * QWeylAlgebra.E i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel R (.EE i j)).trans (map_mul _ _ _))

/-- `Q i` and `E j` commute for `i ≠ j`. -/
theorem Q_mul_E {i j : ι} (h : i ≠ j) :
    (QWeylAlgebra.Q i * QWeylAlgebra.E j : QWeylAlgebra R q ι) =
      QWeylAlgebra.E j * QWeylAlgebra.Q i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel R (.QE i j h)).trans (map_mul _ _ _))

/-- `E i` and `Q i` commute up to the factor `q`. -/
theorem E_mul_Q (i : ι) :
    (QWeylAlgebra.E i * QWeylAlgebra.Q i : QWeylAlgebra R q ι) =
      (q : R) • (QWeylAlgebra.Q i * QWeylAlgebra.E i) := by
  refine (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel R (.EQ i)).trans ?_)
  rw [← Algebra.smul_def, map_smul, map_mul]
  rfl

open scoped IsMulCommutative in
/-- Polynomials in the commuting generators `Q i` of the presented `q`-Weyl algebra. -/
def polyQ : MvPolynomial ι R →ₐ[R] QWeylAlgebra R q ι :=
  haveI := Algebra.isMulCommutative_adjoin R
    (s := Set.range (QWeylAlgebra.Q : ι → QWeylAlgebra R q ι))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact Q_mul_Q i j)
  (Algebra.adjoin R (Set.range (QWeylAlgebra.Q : ι → QWeylAlgebra R q ι))).val.comp
    (MvPolynomial.aeval fun i : ι => ⟨QWeylAlgebra.Q i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- `polyQ` sends the `i`-th variable to `Q i`. -/
theorem polyQ_X (i : ι) :
    polyQ (MvPolynomial.X i) = (QWeylAlgebra.Q i : QWeylAlgebra R q ι) := by
  simp [polyQ]

end Presented

/-- Powers of the generators `E i` and `E j` commute for `i ≠ j`. -/
theorem pairwise_commute_powers_E : Pairwise fun i j : Fin r => ∀ x y : Multiplicative ℕ,
    Commute (powersHom (QWeylAlgebra R q (Fin r)) (QWeylAlgebra.E i) x)
      (powersHom (QWeylAlgebra R q (Fin r)) (QWeylAlgebra.E j) y) := fun i j _ _ _ =>
  (show Commute (QWeylAlgebra.E i) (QWeylAlgebra.E j) from E_mul_E i j).pow_pow _ _

/-- The monoid of shifts of `r` natural numbers is a product of `r` copies of the monoid of
powers of one letter. -/
def shiftEquiv (q : Rˣ) (r : ℕ) : Canon.QShift q (Fin r → ℕ) ≃* (Fin r → Multiplicative ℕ) where
  toFun g i := Multiplicative.ofAdd (g.exp i)
  invFun f := Canon.QShift.of q fun i => (f i).toAdd
  map_mul' _ _ := rfl

/-- The components of `shiftEquiv` are the exponents of the shift. -/
theorem shiftEquiv_apply (g : Canon.QShift q (Fin r → ℕ)) (i : Fin r) :
    shiftEquiv q r g i = Multiplicative.ofAdd (g.exp i) := rfl

/-- `shiftEquiv` on the shift of one argument. -/
theorem shiftEquiv_single (i : Fin r) (m : ℕ) :
    shiftEquiv q r (Canon.QShift.of q (Pi.single i m)) =
      Pi.mulSingle i (Multiplicative.ofAdd m) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [shiftEquiv_apply]
  · simp [shiftEquiv_apply, hj]

/-- The monomials in the commuting generators `E i` of the presented `q`-Weyl algebra. -/
def monoE : Canon.QShift q (Fin r → ℕ) →* QWeylAlgebra R q (Fin r) :=
  (MonoidHom.noncommPiCoprod _ pairwise_commute_powers_E).comp (shiftEquiv q r).toMonoidHom

/-- `monoE` on the shift of one argument is a power of one generator. -/
theorem monoE_single (i : Fin r) (m : ℕ) :
    monoE (Canon.QShift.of q (Pi.single i m)) =
      (QWeylAlgebra.E i ^ m : QWeylAlgebra R q (Fin r)) := by
  rw [monoE, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    shiftEquiv_single, MonoidHom.noncommPiCoprod_mulSingle, powersHom_apply, toAdd_ofAdd]

/-- The map from the presented `q`-Weyl algebra to the skew monoid algebra that matches the
generators. -/
def toSkew : QWeylAlgebra R q (Fin r) →ₐ[R] Canon.QWeylAlgebra R q r :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R
    (Sum.elim (Canon.QWeylAlgebra.Q q) (Canon.QWeylAlgebra.E q)), fun x y h => by
      induction h with
      | QQ i j =>
        simp [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.term_mul_term, Canon.mvPolynomialScale,
          mul_comm]
      | EE i j =>
        simp [Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.term_mul_term, Canon.mvPolynomialScale,
          add_comm]
      | QE i j h =>
        simpa using (Canon.QWeylAlgebra.E_mul_Q_of_ne q h.symm).symm
      | EQ i =>
        simpa [Algebra.smul_def] using Canon.QWeylAlgebra.E_mul_Q q i⟩

/-- `toSkew` sends `Q i` to `Q i`. -/
theorem toSkew_Q (i : Fin r) :
    toSkew (QWeylAlgebra.Q i : QWeylAlgebra R q (Fin r)) = Canon.QWeylAlgebra.Q q i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)

/-- `toSkew` sends `E i` to `E i`. -/
theorem toSkew_E (i : Fin r) :
    toSkew (QWeylAlgebra.E i : QWeylAlgebra R q (Fin r)) = Canon.QWeylAlgebra.E q i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)

/-- Moving `E i` past a polynomial in the `Q`'s rescales the `i`-th variable by `q`. -/
theorem polyQ_smul_mul_E (i : Fin r) (p : MvPolynomial (Fin r) R) :
    (polyQ (Canon.QShift.of q (Pi.single i 1 : Fin r → ℕ) • p) * QWeylAlgebra.E i :
      QWeylAlgebra R q (Fin r)) = QWeylAlgebra.E i * polyQ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, smul_algebraMap, AlgHom.commutes]
    exact Algebra.commutes _ _
  | add p p' hp hp' => rw [smul_add, map_add, add_mul, hp, hp', map_add, mul_add]
  | mul_X p j hp =>
    have hj : (polyQ (Canon.QShift.of q (Pi.single i 1 : Fin r → ℕ) •
        (MvPolynomial.X j : MvPolynomial (Fin r) R)) * QWeylAlgebra.E i :
        QWeylAlgebra R q (Fin r)) = QWeylAlgebra.E i * QWeylAlgebra.Q j := by
      rw [Canon.QShift.smul_mvPolynomial_def]
      by_cases h : j = i
      · subst h
        simp [Canon.mvPolynomialScale, E_mul_Q, polyQ_X, ← MvPolynomial.smul_eq_C_mul]
      · simp [Canon.mvPolynomialScale, polyQ_X, Q_mul_E h, h]
    rw [smul_mul', map_mul, mul_assoc, hj, ← mul_assoc, hp, map_mul, polyQ_X, mul_assoc]

/-- Moving a monomial in the `E`'s past a polynomial in the `Q`'s rescales the variables by powers
of `q`. -/
theorem polyQ_smul_mul_monoE (g : Canon.QShift q (Fin r → ℕ)) (p : MvPolynomial (Fin r) R) :
    (polyQ (g • p) * monoE g : QWeylAlgebra R q (Fin r)) = monoE g * polyQ p := by
  obtain ⟨k, rfl⟩ : ∃ k, Canon.QShift.of q k = g := ⟨g.exp, rfl⟩
  induction k using Pi.single_induction generalizing p with
  | zero => simp [Canon.QShift.of_zero]
  | add k l hk hl =>
    rw [Canon.QShift.of_add, mul_smul, map_mul, ← mul_assoc, hk, mul_assoc, hl, mul_assoc]
  | single i m =>
    induction m generalizing p with
    | zero => simp [Canon.QShift.of_zero]
    | succ m ih =>
      rw [Pi.single_add, Canon.QShift.of_add, mul_smul, map_mul, ← mul_assoc, ih, mul_assoc,
        monoE_single i 1, pow_one, polyQ_smul_mul_E, mul_assoc]

/-- The map from the skew monoid algebra to the presented `q`-Weyl algebra. -/
def ofSkew : Canon.QWeylAlgebra R q r →ₐ[R] QWeylAlgebra R q (Fin r) :=
  liftNCAlgHom polyQ monoE fun {p g} => polyQ_smul_mul_monoE g p

/-- `ofSkew` on the terms `p(Q) * E ^ k`. -/
theorem ofSkew_term (p : MvPolynomial (Fin r) R) (k : Fin r → ℕ) :
    ofSkew (Canon.QWeylAlgebra.term q p k) = polyQ p * monoE (Canon.QShift.of q k) :=
  liftNC_single _ _ _ _

/-- `ofSkew` sends `Q i` to `Q i`. -/
theorem ofSkew_Q (i : Fin r) :
    ofSkew (Canon.QWeylAlgebra.Q q i) = (QWeylAlgebra.Q i : QWeylAlgebra R q (Fin r)) := by
  rw [Canon.QWeylAlgebra.Q, ofSkew_term, polyQ_X, Canon.QShift.of_zero, map_one, mul_one]

/-- `ofSkew` sends `E i` to `E i`. -/
theorem ofSkew_E (i : Fin r) :
    ofSkew (Canon.QWeylAlgebra.E q i) = (QWeylAlgebra.E i : QWeylAlgebra R q (Fin r)) := by
  rw [Canon.QWeylAlgebra.E, ofSkew_term, map_one, one_mul, monoE_single, pow_one]

/-- `toSkew` sends a polynomial in the `Q`'s to the term with that polynomial. -/
theorem toSkew_polyQ (p : MvPolynomial (Fin r) R) :
    toSkew (polyQ p : QWeylAlgebra R q (Fin r)) = Canon.QWeylAlgebra.term q p 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    rfl
  | add p p' hp hp' =>
    rw [map_add, map_add, hp, hp']
    exact (single_add _ _ _).symm
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, polyQ_X, toSkew_Q, Canon.QWeylAlgebra.Q,
      Canon.QWeylAlgebra.term_mul_term, add_zero]
    simp [Canon.mvPolynomialScale]

/-- `toSkew` sends a monomial in the `E`'s to the term with that monomial. -/
theorem toSkew_monoE (k : Fin r → ℕ) :
    toSkew (monoE (Canon.QShift.of q k) : QWeylAlgebra R q (Fin r)) =
      Canon.QWeylAlgebra.term q 1 k := by
  induction k using Pi.single_induction with
  | zero =>
    rw [Canon.QShift.of_zero, map_one, map_one]
    rfl
  | add k l hk hl =>
    rw [Canon.QShift.of_add, map_mul, map_mul, hk, hl, Canon.QWeylAlgebra.term_mul_term]
    simp
  | single i m =>
    rw [monoE_single, map_pow, toSkew_E]
    induction m with
    | zero =>
      rw [pow_zero, Pi.single_zero]
      rfl
    | succ m ih =>
      rw [pow_succ, ih, Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.term_mul_term, Pi.single_add]
      simp

/-- The official `q`-Weyl algebra in `r` variables is isomorphic to the one of the proofs, by the
algebra isomorphism that sends `Q i` to `Q i` and `E i` to `E i`. -/
def algebraEquiv : QWeylAlgebra R q (Fin r) ≃ₐ[R] Canon.QWeylAlgebra R q r :=
  AlgEquiv.ofAlgHom toSkew ofSkew
    (AlgHom.ext fun x => by
      induction x using SkewMonoidAlgebra.induction_on with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | single g p =>
        have h : (single g p : Canon.QWeylAlgebra R q r) = Canon.QWeylAlgebra.term q p g.exp := rfl
        rw [h, AlgHom.comp_apply, ofSkew_term, map_mul, toSkew_polyQ, toSkew_monoE,
          Canon.QWeylAlgebra.term_mul_term, map_one, mul_one, zero_add]
        rfl)
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => by
      rcases g with i | i
      · exact (congrArg ofSkew (toSkew_Q i)).trans (ofSkew_Q i)
      · exact (congrArg ofSkew (toSkew_E i)).trans (ofSkew_E i))))

/-- The isomorphism of the two algebras sends `Q i` to `Q i`. -/
@[simp] theorem algebraEquiv_Q (i : Fin r) :
    algebraEquiv (QWeylAlgebra.Q i : QWeylAlgebra R q (Fin r)) = Canon.QWeylAlgebra.Q q i :=
  toSkew_Q i

/-- The isomorphism of the two algebras sends `E i` to `E i`. -/
@[simp] theorem algebraEquiv_E (i : Fin r) :
    algebraEquiv (QWeylAlgebra.E i : QWeylAlgebra R q (Fin r)) = Canon.QWeylAlgebra.E q i :=
  toSkew_E i

/-- The action of the `q`-Weyl algebra of the proofs on functions of `r` natural numbers with values
in a module is the official action, along the isomorphism of the two algebras. -/
theorem act_algebraEquiv {V : Type*} [AddCommGroup V] [Module R V]
    (P : QWeylAlgebra R q (Fin r)) :
    Canon.QWeylAlgebra.act q (algebraEquiv P) = QWeylAlgebra.actNat V P := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ P
  induction x using FreeAlgebra.induction with
  | grade0 a =>
    rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
    ext f n
    refine (Canon.QWeylAlgebra.act_term q (MvPolynomial.C a) 0 f n).trans ?_
    rw [MvPolynomial.eval_C, add_zero, Module.algebraMap_end_apply, Pi.smul_apply]
  | grade1 g =>
    have h : QWeylAlgebra.actNat V (RingQuot.mkAlgHom R (QWeylAlgebra.Rel R q (Fin r))
        (FreeAlgebra.ι R g)) = QWeylAlgebra.ops V (powersHom Rˣ q) g :=
      (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)
    rw [h]
    ext f n
    rcases g with i | i
    · refine (congrArg (fun P => Canon.QWeylAlgebra.act q P f n) (algebraEquiv_Q i)).trans ?_
      rw [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.act_term]
      simp [QWeylAlgebra.ops]
    · refine (congrArg (fun P => Canon.QWeylAlgebra.act q P f n) (algebraEquiv_E i)).trans ?_
      rw [Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.act_term]
      simp [QWeylAlgebra.ops, LinearMap.funLeft_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy, map_mul]

end Published2.Links.QWeyl

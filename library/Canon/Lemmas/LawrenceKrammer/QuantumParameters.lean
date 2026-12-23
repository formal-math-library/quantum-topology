import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The parameters of the quantum Lawrence–Krammer representation

Let `q` and `s` be non-zero elements of a field `F` that satisfy no polynomial relation with integer
coefficients. The ring homomorphism from the Laurent polynomials `ℤ[Q^{±1}, T^{±1}]`, the group ring
of `ℤ × ℤ`, to `F` that sends `Q` to `s⁻²` and `T` to `-q²` is then injective
(`LawrenceKrammer.laurentEval_quantum_injective`), so it extends to the field of fractions. These
are the values of the two variables of the Lawrence–Krammer representation in its identification
with highest weight vectors of `U_q(sl₂)`.

The homomorphism is the composite of three injective maps: the automorphism `T ↦ -T`, the map
induced by the injective endomorphism `(a, b) ↦ (2 b, -2 a)` of `ℤ × ℤ`, and the evaluation at
`(q, s)`.
-/

namespace LawrenceKrammer

open MonoidAlgebra

/-- The homomorphism `(i, j) ↦ a ^ i * b ^ j` from `ℤ × ℤ`, written multiplicatively, to a
commutative monoid, for two units `a` and `b`. -/
def monomialHom {R : Type*} [CommMonoid R] (a b : Rˣ) : Multiplicative (ℤ × ℤ) →* R :=
  (Units.coeHom R).comp
    ((zpowersHom Rˣ a).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)) *
      (zpowersHom Rˣ b).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)))

/-- The value of `monomialHom` at `(i, j)`. -/
theorem monomialHom_ofAdd {R : Type*} [CommMonoid R] (a b : Rˣ) (i j : ℤ) :
    monomialHom a b (Multiplicative.ofAdd (i, j)) = ((a ^ i * b ^ j : Rˣ) : R) := by
  simp [monomialHom]

/-- The evaluation of Laurent polynomials in two variables at two units `a`, `b`. -/
noncomputable def laurentEval {R : Type*} [CommRing R] (a b : Rˣ) :
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* R :=
  (MonoidAlgebra.lift ℤ R (Multiplicative (ℤ × ℤ)) (monomialHom a b)).toRingHom

/-- The evaluation of a monomial. -/
theorem laurentEval_single {R : Type*} [CommRing R] (a b : Rˣ) (i j r : ℤ) :
    laurentEval a b (single (Multiplicative.ofAdd (i, j)) r) =
      r * ((a ^ i * b ^ j : Rˣ) : R) := by
  simp [laurentEval, MonoidAlgebra.lift_single, monomialHom_ofAdd, zsmul_eq_mul]

/-- The evaluation of the first variable. -/
theorem laurentEval_fst {R : Type*} [CommRing R] (a b : Rˣ) :
    laurentEval a b (single (Multiplicative.ofAdd (1, 0)) 1) = (a : R) := by
  simp [laurentEval_single]

/-- The evaluation of the second variable. -/
theorem laurentEval_snd {R : Type*} [CommRing R] (a b : Rˣ) :
    laurentEval a b (single (Multiplicative.ofAdd (0, 1)) 1) = (b : R) := by
  simp [laurentEval_single]

/-- Every Laurent polynomial times a monomial is a polynomial in the two variables. -/
theorem exists_single_mul_eq_eval₂ (x : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    ∃ (m : ℕ) (p : MvPolynomial (Fin 2) ℤ), ∀ k : ℕ, m ≤ k →
      single (Multiplicative.ofAdd ((k : ℤ), (k : ℤ))) 1 * x =
        MvPolynomial.eval₂Hom (Int.castRingHom _)
          ![of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
            of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))]
          ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ (k - m) * p) := by
  have hpow : ∀ i j : ℕ, single (Multiplicative.ofAdd ((i : ℤ), (j : ℤ))) (1 : ℤ) =
      of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^ i *
        of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ j := by
    intro i j
    rw [← map_pow (of ℤ (Multiplicative (ℤ × ℤ))), ← map_pow (of ℤ (Multiplicative (ℤ × ℤ))),
      ← map_mul, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    simp [MonoidAlgebra.of_apply, Prod.smul_def]
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    refine ⟨i.natAbs + j.natAbs, MvPolynomial.X 0 ^ (i + (i.natAbs + j.natAbs : ℕ)).toNat *
      MvPolynomial.X 1 ^ (j + (i.natAbs + j.natAbs : ℕ)).toNat, fun k hk => ?_⟩
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, ← hpow, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  | add x y hx hy =>
    obtain ⟨m, p, hp⟩ := hx
    obtain ⟨m', p', hp'⟩ := hy
    refine ⟨m + m', (MvPolynomial.X 0 * MvPolynomial.X 1) ^ m' * p +
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ m * p', fun k hk => ?_⟩
    rw [mul_add, hp k (by omega), hp' k (by omega), ← map_add, mul_add, ← mul_assoc, ← mul_assoc,
      ← pow_add, ← pow_add, show k - (m + m') + m' = k - m by omega,
      show k - (m + m') + m = k - m' by omega]
  | smul r x hx =>
    obtain ⟨m, p, hp⟩ := hx
    refine ⟨m, r • p, fun k hk => ?_⟩
    rw [mul_smul_comm, hp k hk, mul_smul_comm, map_zsmul]

/-- Evaluation of Laurent polynomials at two units of a field that satisfy no polynomial relation
with integer coefficients is injective. -/
theorem laurentEval_injective {F : Type*} [Field F] (a b : Fˣ)
    (h : Function.Injective
      (MvPolynomial.eval₂Hom (Int.castRingHom F) ![(a : F), (b : F)])) :
    Function.Injective (laurentEval a b) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, p, hp⟩ := exists_single_mul_eq_eval₂ x
  have e : (laurentEval a b).comp (MvPolynomial.eval₂Hom (Int.castRingHom _)
      ![of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
        of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))]) =
      MvPolynomial.eval₂Hom (Int.castRingHom F) ![(a : F), (b : F)] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      fin_cases i <;> simp [laurentEval_single, MonoidAlgebra.of_apply]
  have h0 := congrArg (laurentEval a b) (hp m le_rfl)
  rw [map_mul, hx, mul_zero, ← RingHom.comp_apply, e, ← map_zero
    (MvPolynomial.eval₂Hom (Int.castRingHom F) ![(a : F), (b : F)])] at h0
  have h1 := hp m le_rfl
  rw [← h h0, map_zero] at h1
  exact (((Group.isUnit _).map (of ℤ (Multiplicative (ℤ × ℤ)))).mul_right_eq_zero).1 h1

/-- The sign `(-1) ^ j` of the monomial `(i, j)`, times the monomial. -/
noncomputable def signTwist : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+*
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  laurentEval
    ((Group.isUnit (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))).map (of ℤ _)).unit
    (-((Group.isUnit (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))).map (of ℤ _)).unit)

/-- A ring homomorphism out of the Laurent polynomials is determined by its values at the two
variables. -/
theorem laurent_ringHom_ext {R : Type*} [CommRing R]
    {f g : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* R}
    (h₁ : f (of ℤ _ (Multiplicative.ofAdd (1, 0))) = g (of ℤ _ (Multiplicative.ofAdd (1, 0))))
    (h₂ : f (of ℤ _ (Multiplicative.ofAdd (0, 1))) = g (of ℤ _ (Multiplicative.ofAdd (0, 1)))) :
    f = g := by
  have hx : ∀ x : Multiplicative (ℤ × ℤ),
      (f.toMonoidHom.comp (of ℤ _)).toHomUnits x = (g.toMonoidHom.comp (of ℤ _)).toHomUnits x := by
    intro x
    obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    have : (Multiplicative.ofAdd (i, j) : Multiplicative (ℤ × ℤ)) =
        Multiplicative.ofAdd (1, 0) ^ i * Multiplicative.ofAdd (0, 1) ^ j := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      simp
    rw [this, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow]
    congr 2 <;> exact Units.ext (by assumption)
  refine RingHom.ext fun x => ?_
  induction x using MonoidAlgebra.induction_on with
  | of x => exact congrArg Units.val (hx x)
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_zsmul, map_zsmul, hx]

/-- The sign twist is its own inverse. -/
theorem signTwist_signTwist (x : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    signTwist (signTwist x) = x := by
  have h : signTwist.comp signTwist = RingHom.id _ :=
    laurent_ringHom_ext (by simp [signTwist, laurentEval_fst])
      (by simp [signTwist, laurentEval_snd, map_neg])
  exact RingHom.congr_fun h x

/-- The endomorphism `(a, b) ↦ (2 b, -2 a)` of `ℤ × ℤ`. -/
def turnDoubleHom : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
  AddMonoidHom.toMultiplicative
    (((2 : ℤ) • AddMonoidHom.snd ℤ ℤ).prod ((-2 : ℤ) • AddMonoidHom.fst ℤ ℤ))

/-- The endomorphism `(a, b) ↦ (2 b, -2 a)` of `ℤ × ℤ` is injective. -/
theorem turnDoubleHom_injective : Function.Injective turnDoubleHom := by
  intro x y h
  obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨⟨i', j'⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
  simp [turnDoubleHom] at h
  simp [h.1, h.2]

/-- **The parameters of the quantum Lawrence–Krammer representation.** If `q`, `s` satisfy no
polynomial relation with integer coefficients, the evaluation at `s⁻²` and `-q²` is injective on
the Laurent polynomials in two variables. -/
theorem laurentEval_quantum_injective {F : Type*} [Field F] (q s : Fˣ)
    (h : Function.Injective
      (MvPolynomial.eval₂Hom (Int.castRingHom F) ![(q : F), (s : F)])) :
    Function.Injective (laurentEval (s⁻¹ ^ 2) (-q ^ 2)) := by
  have e : laurentEval (s⁻¹ ^ 2) (-q ^ 2) =
      (laurentEval q s).comp ((MonoidAlgebra.mapDomainRingHom ℤ turnDoubleHom).comp signTwist) := by
    apply laurent_ringHom_ext <;>
      simp [signTwist, turnDoubleHom, laurentEval_single,
        MonoidAlgebra.mapDomain_single, map_neg]
  rw [e]
  exact (laurentEval_injective q s h).comp
    ((MonoidAlgebra.mapDomain_injective turnDoubleHom_injective).comp
      (Function.LeftInverse.injective signTwist_signTwist))

end LawrenceKrammer

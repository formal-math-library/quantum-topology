import Canon.Lemmas.Skein.QuantumTorus
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus.Basis

/-!
# The quantum torus in two variables of the proofs and the official one

The proofs define the quantum torus on two invertible generators `L` and `M` with
`L * M = q • (M * L)` as a skew monoid algebra over Laurent polynomials (`Canon.QuantumTorus R q`).
The official quantum torus `Skein.QuantumTorus R q ω` belongs to any lattice with a biadditive form
`ω` and is given by generators and relations. On the lattice `ℤ × ℤ` the two agree in two ways:

* for the form `((a, b), (c, d)) ↦ b * c`, at every unit `q`: then the generator `e (a, b)` is the
  monomial `M ^ a * L ^ b`;
* for the determinant form, when `q = A ^ 2`: then the generator `e (a, b)` is the normalised
  monomial `A ^ (-a * b) • (L ^ a * M ^ b)`.

Both isomorphisms carry the official involution to the involution of the proofs that inverts `L`
and `M`, and the second one carries the official symmetric elements to those of the proofs.

## Main statements

* `Published2.Links.QuantumTorus.monomialEquiv_e`: generators and monomials.
* `Published2.Links.QuantumTorus.monomialEquiv_sigma`: the involutions.
* `Published2.Links.QuantumTorus.weylEquiv_e`: generators and normalised monomials.
* `Published2.Links.QuantumTorus.weylEquiv_threaded`: the symmetric elements.
* `Published2.Links.QuantumTorus.map_symmetricSubalgebra`: the symmetric parts.
-/

noncomputable section

namespace Published2.Links.QuantumTorus

variable {R : Type*} [CommRing R]

section Basis

variable {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} {B : Type*} [Ring B] [Algebra R B]

/-- An algebra with a basis indexed by the lattice that multiplies like the generators of the
official quantum torus is isomorphic to it. -/
def equivOfBasis (b : Module.Basis Λ R B)
    (hmul : ∀ x y, b x * b y = ((q ^ ω x y : Rˣ) : R) • b (x + y)) (hone : b 0 = 1) :
    Skein.QuantumTorus R q ω ≃ₐ[R] B :=
  AlgEquiv.ofBijective (Skein.QuantumTorus.lift b hmul hone) <| by
    have h : (Skein.QuantumTorus.lift b hmul hone).toLinearMap =
        ((Skein.QuantumTorus.basis q ω).equiv b (Equiv.refl Λ)).toLinearMap :=
      Skein.QuantumTorus.linearMap_ext fun a => by
        rw [AlgHom.toLinearMap_apply, Skein.QuantumTorus.lift_e, LinearEquiv.coe_coe,
          ← Skein.QuantumTorus.basis_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [← AlgHom.coe_toLinearMap, h]
    exact ((Skein.QuantumTorus.basis q ω).equiv b (Equiv.refl Λ)).bijective

/-- The isomorphism `equivOfBasis` sends the generators of the quantum torus to the basis. -/
theorem equivOfBasis_e (b : Module.Basis Λ R B)
    (hmul : ∀ x y, b x * b y = ((q ^ ω x y : Rˣ) : R) • b (x + y)) (hone : b 0 = 1) (a : Λ) :
    equivOfBasis b hmul hone (Skein.QuantumTorus.e q ω a) = b a :=
  Skein.QuantumTorus.lift_e _ _ _ a

end Basis

/-- The biadditive form `((a, b), (c, d)) ↦ b * c` on pairs of integers: the power of `q` that
appears when `L ^ b` is moved past `M ^ c`. -/
def shiftForm : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  (AddMonoidHom.mul.comp (AddMonoidHom.snd ℤ ℤ)).compl₂ (AddMonoidHom.fst ℤ ℤ)

/-- The values of `shiftForm`. -/
theorem shiftForm_apply (x y : ℤ × ℤ) : shiftForm x y = x.2 * y.1 := rfl

/-- The official quantum torus of `ℤ × ℤ` with the form `((a, b), (c, d)) ↦ b * c` is isomorphic to
the quantum torus of the proofs, at every unit `q` of every commutative ring. -/
def monomialEquiv (q : Rˣ) : Skein.QuantumTorus R q shiftForm ≃ₐ[R] Canon.QuantumTorus R q :=
  equivOfBasis (Canon.QuantumTorus.monomialBasis q)
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [Prod.mk_add_mk, Canon.QuantumTorus.monomialBasis_apply,
        Canon.QuantumTorus.monomial_mul_monomial, shiftForm_apply])
    ((Canon.QuantumTorus.monomialBasis_apply q 0 0).trans (Canon.QuantumTorus.monomial_zero_zero q))

/-- The official generator `e (a, b)` is the monomial `M ^ a * L ^ b` of the proofs. -/
@[simp] theorem monomialEquiv_e (q : Rˣ) (a b : ℤ) :
    monomialEquiv q (Skein.QuantumTorus.e q shiftForm (a, b)) = Canon.QuantumTorus.monomial q a b :=
  (equivOfBasis_e _ _ _ _).trans (Canon.QuantumTorus.monomialBasis_apply q a b)

/-- The official involution of the quantum torus is the involution of the proofs that inverts both
generators. -/
theorem monomialEquiv_sigma (q : Rˣ) (x : Skein.QuantumTorus R q shiftForm) :
    monomialEquiv q (Skein.QuantumTorus.sigma q shiftForm x) =
      Canon.QuantumTorus.inversion q (monomialEquiv q x) := by
  have h : ((monomialEquiv q).toAlgHom.comp (Skein.QuantumTorus.sigma q shiftForm).toAlgHom) =
      (Canon.QuantumTorus.inversion q).comp (monomialEquiv q).toAlgHom :=
    Skein.QuantumTorus.algHom_ext fun ⟨a, b⟩ => by
      change monomialEquiv q (Skein.QuantumTorus.sigma q shiftForm _) =
        Canon.QuantumTorus.inversion q (monomialEquiv q _)
      rw [Skein.QuantumTorus.sigma_e, Prod.neg_mk, monomialEquiv_e, monomialEquiv_e,
        Canon.QuantumTorus.inversion_monomial]
  exact DFunLike.congr_fun h x

/-- The official quantum torus of `ℤ × ℤ` with the determinant form at a unit `A` is isomorphic to
the quantum torus of the proofs at `A ^ 2`. -/
def weylEquiv (A : Rˣ) : Skein.QuantumTorus R A Skein.detForm ≃ₐ[R] Canon.QuantumTorus R (A ^ 2) :=
  equivOfBasis (Canon.QuantumTorus.weylBasis A)
    (fun x y => by
      simp only [Canon.QuantumTorus.weylBasis_apply, Canon.QuantumTorus.weylMonomial_mul]
      rfl)
    ((Canon.QuantumTorus.weylBasis_apply A 0).trans (Canon.QuantumTorus.weylMonomial_zero A))

/-- The official generator `e (a, b)` is the normalised monomial `A ^ (-a * b) • (L ^ a * M ^ b)` of
the proofs. -/
@[simp] theorem weylEquiv_e (A : Rˣ) (a b : ℤ) :
    weylEquiv A (Skein.QuantumTorus.e A Skein.detForm (a, b)) =
      Canon.QuantumTorus.weylMonomial A a b :=
  (equivOfBasis_e _ _ _ _).trans (Canon.QuantumTorus.weylBasis_apply A (a, b))

/-- Under the isomorphism for the determinant form the monomial `M ^ a * L ^ b` of the proofs is the
official generator `e (b, a)` up to the factor `A ^ (-a * b)`. -/
theorem weylEquiv_smul_e (A : Rˣ) (a b : ℤ) :
    weylEquiv A (((A ^ (-(a * b)) : Rˣ) : R) • Skein.QuantumTorus.e A Skein.detForm (b, a)) =
      Canon.QuantumTorus.monomial (A ^ 2) a b := by
  rw [map_smul, weylEquiv_e, Canon.QuantumTorus.weylMonomial_eq, smul_smul, ← Units.val_mul,
    ← zpow_add, mul_comm b a, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- The official involution of the quantum torus of the determinant form is the involution of the
proofs that inverts both generators. -/
theorem weylEquiv_sigma (A : Rˣ) (x : Skein.QuantumTorus R A Skein.detForm) :
    weylEquiv A (Skein.QuantumTorus.sigma A Skein.detForm x) =
      Canon.QuantumTorus.inversion (A ^ 2) (weylEquiv A x) := by
  have h : ((weylEquiv A).toAlgHom.comp (Skein.QuantumTorus.sigma A Skein.detForm).toAlgHom) =
      (Canon.QuantumTorus.inversion (A ^ 2)).comp (weylEquiv A).toAlgHom :=
    Skein.QuantumTorus.algHom_ext fun ⟨a, b⟩ => by
      change weylEquiv A (Skein.QuantumTorus.sigma A Skein.detForm _) =
        Canon.QuantumTorus.inversion (A ^ 2) (weylEquiv A _)
      rw [Skein.QuantumTorus.sigma_e, Prod.neg_mk, weylEquiv_e, weylEquiv_e,
        Canon.QuantumTorus.inversion_weylMonomial]
  exact DFunLike.congr_fun h x

/-- The official symmetric element `e (a, b) + e (-a, -b)` is the symmetric element of the proofs
with the same exponents. -/
theorem weylEquiv_threaded (A : Rˣ) (a b : ℤ) :
    weylEquiv A (Skein.QuantumTorus.threaded A Skein.detForm (a, b) :
      Skein.QuantumTorus R A Skein.detForm) = Canon.QuantumTorus.symmetricMonomial A a b := by
  rw [Skein.QuantumTorus.coe_threaded, map_add, Prod.neg_mk, weylEquiv_e, weylEquiv_e]
  rfl

/-- The official symmetric part of the quantum torus is the symmetric part of the proofs. -/
theorem map_symmetricSubalgebra (A : Rˣ) :
    (Skein.QuantumTorus.symmetricSubalgebra A Skein.detForm).map (weylEquiv A).toAlgHom =
      (Canon.QuantumTorus.symmetricSubalgebra (A ^ 2) : Subalgebra R _) := by
  ext y
  obtain ⟨x, rfl⟩ := (weylEquiv A).surjective y
  rw [Canon.QuantumTorus.mem_symmetricSubalgebra, ← weylEquiv_sigma, (weylEquiv A).injective.eq_iff,
    ← Skein.QuantumTorus.mem_symmetricSubalgebra]
  exact Subalgebra.mem_map.trans
    ⟨fun ⟨z, hz, h⟩ => (weylEquiv A).injective h ▸ hz, fun h => ⟨x, h, rfl⟩⟩

end Published2.Links.QuantumTorus

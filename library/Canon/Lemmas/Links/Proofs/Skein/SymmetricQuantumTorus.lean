import Canon.Lemmas.Skein.QuantumTorus
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus.Basis

/-!
# The symmetric part of the quantum torus

The library has two definitions of the symmetric part of a quantum torus.
`Skein.QuantumTorus.symmetricSubalgebra q ω` lies in the quantum torus of a lattice with a form `ω`,
and `Canon.QuantumTorus.symmetricSubalgebra q` in the algebra of two invertible generators with
`L * M = q * M * L`. The second algebra is the quantum torus of the lattice `ℤ × ℤ` in two ways: at
the same `q` for the form `((a, b), (c, d)) ↦ b * c`, and at a square root `A` of `q` for the
determinant. In both ways the symmetric parts are the same.

## Main definitions

* `Published.Links.SymmetricQuantumTorus.monomialEquiv`: the isomorphism for the form `b * c`.
* `Published.Links.SymmetricQuantumTorus.weylEquiv`: the isomorphism for the determinant.

## Main results

* `Published.Links.SymmetricQuantumTorus.map_symmetricSubalgebra`,
  `Published.Links.SymmetricQuantumTorus.map_symmetricSubalgebra_detForm`: the symmetric parts
  correspond.
* `Published.Links.SymmetricQuantumTorus.weylEquiv_threaded`: so do the symmetric elements
  `e a + e (-a)`.
-/

noncomputable section

namespace Published.Links.SymmetricQuantumTorus

open Skein (detForm)
open Skein.QuantumTorus (e sigma lift basis threaded)
open Canon.QuantumTorus (monomial monomialBasis inversion weylMonomial weylBasis symmetricMonomial)

variable {R : Type*} [CommRing R]

section Basis

variable {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} {B : Type*} [Ring B]
  [Algebra R B]

/-- An algebra with a basis that multiplies like the generators of a quantum torus is isomorphic to
this quantum torus. -/
def equivOfBasis (b : Module.Basis Λ R B)
    (hmul : ∀ x y, b x * b y = ((q ^ ω x y : Rˣ) : R) • b (x + y)) (hone : b 0 = 1) :
    Skein.QuantumTorus R q ω ≃ₐ[R] B :=
  AlgEquiv.ofBijective (lift b hmul hone) <| by
    have h : (lift b hmul hone).toLinearMap = ((basis q ω).equiv b (Equiv.refl Λ)).toLinearMap := by
      refine (basis q ω).ext fun x => ?_
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Skein.QuantumTorus.basis_apply]
      exact Skein.QuantumTorus.lift_e _ _ _ x
    have h' : ⇑(lift b hmul hone) = (basis q ω).equiv b (Equiv.refl Λ) :=
      funext fun x => LinearMap.congr_fun h x
    rw [h']
    exact LinearEquiv.bijective _

/-- The isomorphism `equivOfBasis` sends the generators to the basis. -/
theorem equivOfBasis_e (b : Module.Basis Λ R B)
    (hmul : ∀ x y, b x * b y = ((q ^ ω x y : Rˣ) : R) • b (x + y)) (hone : b 0 = 1) (x : Λ) :
    equivOfBasis b hmul hone (e q ω x) = b x :=
  Skein.QuantumTorus.lift_e _ _ _ x

/-- An isomorphism that takes one involution to another takes the elements fixed by the first onto
those fixed by the second. -/
theorem map_symmetricSubalgebra_eq_equalizer (φ : Skein.QuantumTorus R q ω ≃ₐ[R] B) (τ : B →ₐ[R] B)
    (h : ∀ x, φ (e q ω (-x)) = τ (φ (e q ω x))) :
    (Skein.QuantumTorus.symmetricSubalgebra q ω).map (φ : Skein.QuantumTorus R q ω →ₐ[R] B) =
      AlgHom.equalizer τ (AlgHom.id R B) := by
  have h' : (φ : Skein.QuantumTorus R q ω →ₐ[R] B).comp (sigma q ω).toAlgHom =
      τ.comp (φ : Skein.QuantumTorus R q ω →ₐ[R] B) :=
    Skein.QuantumTorus.algHom_ext fun x =>
      (congrArg φ (Skein.QuantumTorus.sigma_e x)).trans (h x)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (AlgHom.congr_fun h' x).symm.trans (congrArg φ hx)
  · intro hy
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact ⟨x, φ.injective ((AlgHom.congr_fun h' x).trans hy), rfl⟩

end Basis

section Monomial

variable (q : Rˣ)

/-- The form `((a, b), (c, d)) ↦ b * c` on `ℤ × ℤ`. -/
def mixedForm : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  (AddMonoidHom.mul.comp (AddMonoidHom.snd ℤ ℤ)).compl₂ (AddMonoidHom.fst ℤ ℤ)

/-- The algebra of two invertible generators with `L * M = q * M * L` is the quantum torus of
`ℤ × ℤ` at `q` for the form `mixedForm`: the generator `e (a, b)` is `M ^ a * L ^ b`. -/
def monomialEquiv : Skein.QuantumTorus R q mixedForm ≃ₐ[R] Canon.QuantumTorus R q :=
  equivOfBasis (monomialBasis q)
    (fun x y => by
      obtain ⟨a, b⟩ := x
      obtain ⟨c, d⟩ := y
      simp only [Canon.QuantumTorus.monomialBasis_apply, Prod.mk_add_mk]
      exact Canon.QuantumTorus.monomial_mul_monomial q a b c d)
    ((Canon.QuantumTorus.monomialBasis_apply q 0 0).trans
      (Canon.QuantumTorus.monomial_zero_zero q))

/-- The image of the generators under `monomialEquiv`. -/
theorem monomialEquiv_e (a b : ℤ) : monomialEquiv q (e q mixedForm (a, b)) = monomial q a b :=
  (equivOfBasis_e _ _ _ _).trans (Canon.QuantumTorus.monomialBasis_apply q a b)

/-- The symmetric part `Canon.QuantumTorus.symmetricSubalgebra` is the symmetric part
`Skein.QuantumTorus.symmetricSubalgebra`: for every unit `q`, the isomorphism `monomialEquiv` of the
two quantum tori of rank two carries one to the other. -/
theorem map_symmetricSubalgebra :
    (Skein.QuantumTorus.symmetricSubalgebra q mixedForm).map
        (monomialEquiv q : Skein.QuantumTorus R q mixedForm →ₐ[R] Canon.QuantumTorus R q) =
      Canon.QuantumTorus.symmetricSubalgebra q :=
  map_symmetricSubalgebra_eq_equalizer _ _ fun x => by
    obtain ⟨a, b⟩ := x
    rw [Prod.neg_mk, monomialEquiv_e, monomialEquiv_e, Canon.QuantumTorus.inversion_monomial]

end Monomial

section Determinant

variable (A : Rˣ)

/-- The algebra of two invertible generators with `L * M = A ^ 2 * M * L` is the quantum torus of
`ℤ × ℤ` at `A` for the determinant: the generator `e (a, b)` is `A ^ (-a * b) * L ^ a * M ^ b`. -/
def weylEquiv : Skein.QuantumTorus R A detForm ≃ₐ[R] Canon.QuantumTorus R (A ^ 2) :=
  equivOfBasis (weylBasis A)
    (fun x y => by
      simp only [Canon.QuantumTorus.weylBasis_apply]
      exact Canon.QuantumTorus.weylMonomial_mul A x.1 x.2 y.1 y.2)
    ((Canon.QuantumTorus.weylBasis_apply A 0).trans (Canon.QuantumTorus.weylMonomial_zero A))

/-- The image of the generators under `weylEquiv`. -/
theorem weylEquiv_e (a b : ℤ) : weylEquiv A (e A detForm (a, b)) = weylMonomial A a b :=
  (equivOfBasis_e _ _ _ _).trans (Canon.QuantumTorus.weylBasis_apply A (a, b))

/-- The symmetric part `Canon.QuantumTorus.symmetricSubalgebra` at `A ^ 2` is the symmetric part
`Skein.QuantumTorus.symmetricSubalgebra` for the determinant at `A`: the isomorphism `weylEquiv` of
the two quantum tori carries one to the other. -/
theorem map_symmetricSubalgebra_detForm :
    (Skein.QuantumTorus.symmetricSubalgebra A detForm).map
        (weylEquiv A : Skein.QuantumTorus R A detForm →ₐ[R] Canon.QuantumTorus R (A ^ 2)) =
      Canon.QuantumTorus.symmetricSubalgebra (A ^ 2) :=
  map_symmetricSubalgebra_eq_equalizer _ _ fun x => by
    obtain ⟨a, b⟩ := x
    rw [Prod.neg_mk, weylEquiv_e, weylEquiv_e, Canon.QuantumTorus.inversion_weylMonomial]

/-- The isomorphism `weylEquiv` carries the symmetric element `Skein.QuantumTorus.threaded` at
`(a, b)` to `Canon.QuantumTorus.symmetricMonomial A a b`. -/
theorem weylEquiv_threaded (a b : ℤ) :
    weylEquiv A (threaded A detForm (a, b)) = symmetricMonomial A a b := by
  rw [Skein.QuantumTorus.coe_threaded, map_add, Prod.neg_mk, weylEquiv_e, weylEquiv_e]
  rfl

end Determinant

end Published.Links.SymmetricQuantumTorus

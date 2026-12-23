import Canon.Lemmas.Skein.QuantumTorusRank
import Canon.Published2.QuantumTorus.CenterBasis

/-!
# The basis of a quantum torus over its centre

`Skein.TorusCenter.centerBasis` is the basis, over the centre, of an algebra with a basis `e` over
`R` that multiplies like the monomials of the quantum torus of rank two. Such an algebra is
isomorphic to the quantum torus, and its basis corresponds to the official one.

## Main results

* `Published2.Links.QuantumTorus.torusEquiv_centerBasis`: the bases correspond for all such
  algebras.
* `Published2.Links.QuantumTorus.centerBasis_eq`: the bases of the quantum torus agree.
-/

open Skein

namespace Published2.Links.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {T : Type*} [Ring T] [Algebra R T]
  (e : Module.Basis (ℤ × ℤ) R T)
  (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b))

include hmul in
/-- The basis vector `e 0` is the unit. -/
theorem basis_zero : e 0 = 1 := by
  have h : LinearMap.mulLeft R (e 0) = LinearMap.id := e.ext fun a => by simp [hmul]
  simpa using DFunLike.congr_fun h 1

/-- An algebra with a basis that multiplies like the monomials of the quantum torus is isomorphic to
the quantum torus. -/
noncomputable def torusEquiv : T ≃ₐ[R] Skein.QuantumTorus R q detForm :=
  AlgEquiv.ofLinearEquiv (e.equiv (Skein.QuantumTorus.basis q detForm) (Equiv.refl _))
    (by rw [← basis_zero e hmul]; simp [Skein.QuantumTorus.basis_apply, Skein.QuantumTorus.e_zero])
    ((LinearMap.map_mul_iff _).2 <| e.ext fun a => e.ext fun b => by
      simp [hmul, Skein.QuantumTorus.basis_apply, Skein.QuantumTorus.e_mul_e])

/-- The isomorphism sends the basis to the monomials. -/
theorem torusEquiv_basis (a : ℤ × ℤ) :
    torusEquiv e hmul (e a) = Skein.QuantumTorus.e q detForm a :=
  (e.equiv_apply a (Skein.QuantumTorus.basis q detForm) (Equiv.refl _)).trans
    (Skein.QuantumTorus.basis_apply ..)

variable [IsDomain R] [NeZero (orderOf (q ^ 2))]

/-- **The bases over the centres correspond**: the isomorphism with the quantum torus sends each
vector of the basis over the centre to that of the official basis. -/
theorem torusEquiv_centerBasis (hN : 0 < orderOf (q ^ 2))
    (p : Fin (orderOf (q ^ 2)) × Fin (orderOf (q ^ 2))) :
    torusEquiv e hmul (TorusCenter.centerBasis e q hmul hN p) =
      Published2.QuantumTorus.centerBasis rfl p := by
  simp [TorusCenter.centerBasis, Published2.QuantumTorus.centerBasis, torusEquiv_basis]

/-- **The basis over the centre of the quantum torus** is the official one. -/
theorem centerBasis_eq
    (hmul : ∀ a b, Skein.QuantumTorus.basis q detForm a * Skein.QuantumTorus.basis q detForm b =
      ((q ^ detForm a b : Rˣ) : R) • Skein.QuantumTorus.basis q detForm (a + b))
    (hN : 0 < orderOf (q ^ 2)) :
    TorusCenter.centerBasis (Skein.QuantumTorus.basis q detForm) q hmul hN =
      Published2.QuantumTorus.centerBasis rfl := by
  ext p
  simp [TorusCenter.centerBasis, Published2.QuantumTorus.centerBasis,
    Skein.QuantumTorus.basis_apply]

end Published2.Links.QuantumTorus

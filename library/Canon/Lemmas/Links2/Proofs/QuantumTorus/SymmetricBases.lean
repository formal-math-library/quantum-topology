import Canon.Lemmas.Links2.Proofs.QuantumTorus.TwoVariables
import Canon.Lemmas.Links2.QuantumTorus.SymmetricBasis
import Canon.Published2.QuantumTorus.MonomialBasis

/-!
# The bases of the quantum torus in two variables and of its symmetric part

The isomorphism of the official quantum torus of the determinant form with that of the proofs takes
the official bases to the bases of the proofs: the monomials, the symmetrised monomials with the
unit, and the powers that stand for parallel copies of a simple closed curve.  The proofs index the
last two bases by the exponents in a half-plane, officially they are sets.

## Main results

* `Published2.Links.QuantumTorus.map_weylBasis`: the monomials.
* `Published2.Links.QuantumTorus.symmetricEquiv_threaded`: the symmetrised monomials.
* `Published2.Links.QuantumTorus.symmetricEquiv_curvePower`: the powers.
* `Published2.Links.QuantumTorus.image_symmetricBasis`,
  `Published2.Links.QuantumTorus.image_powerBasis`: the two bases of the symmetric part.
-/

noncomputable section

namespace Published2.Links.QuantumTorus

open Canon.QuantumTorus (UpperExponent)
open Skein (detForm)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The isomorphism `weylEquiv` on the official quantum torus with its distinguished basis. -/
def basedWeylEquiv : Skein.BasedQuantumTorus R A detForm ≃ₐ[R] Canon.QuantumTorus R (A ^ 2) :=
  weylEquiv A

/-- **The basis of monomials.**  The isomorphism takes the official basis of monomials of the
quantum torus to the basis of normalised monomials of the proofs. -/
theorem map_weylBasis :
    (Published2.QuantumTorus.monomialBasis A detForm).map (basedWeylEquiv A).toLinearEquiv =
      Canon.QuantumTorus.weylBasis A := by
  refine Module.Basis.eq_of_apply_eq fun x => ?_
  rw [Module.Basis.map_apply, Canon.QuantumTorus.weylBasis_apply, ← weylEquiv_e]
  exact congrArg (weylEquiv A) (Skein.QuantumTorus.basis_apply x)

/-- The isomorphism of the official quantum torus with that of the proofs, on the symmetric
parts. -/
def symmetricEquiv : Skein.QuantumTorus.symmetricSubalgebra A detForm ≃ₐ[R]
    (Canon.QuantumTorus.symmetricSubalgebra (A ^ 2) : Subalgebra R _) :=
  ((weylEquiv A).subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (map_symmetricSubalgebra A))

/-- The official symmetrised monomials are the symmetric elements of the proofs. -/
@[simp] theorem symmetricEquiv_threaded (v : ℤ × ℤ) :
    symmetricEquiv A (Skein.QuantumTorus.threaded A detForm v) =
      Canon.QuantumTorus.symmetricElement A v :=
  Subtype.ext (weylEquiv_threaded A v.1 v.2)

/-- The official element of parallel copies of a simple closed curve is the power of a symmetric
element in the proofs. -/
theorem symmetricEquiv_curvePower (x : UpperExponent) :
    symmetricEquiv A (Published2.QuantumTorus.curvePower A x.1) =
      Canon.QuantumTorus.powerVector A x := by
  rw [Published2.QuantumTorus.curvePower, map_pow, symmetricEquiv_threaded]
  rfl

/-- **The basis of symmetrised monomials.**  The isomorphism takes the official basis of the unit
and the symmetrised monomials to the set of the vectors of the basis of the proofs. -/
theorem image_symmetricBasis :
    symmetricEquiv A '' Published2.QuantumTorus.symmetricBasis A =
      Set.range (Canon.QuantumTorus.symmetricBasis A) := by
  ext y
  constructor
  · rintro ⟨_, rfl | ⟨v, hv, rfl⟩, rfl⟩
    · exact ⟨.zero, by rw [Canon.QuantumTorus.symmetricBasis_zero, map_one]⟩
    · rw [symmetricEquiv_threaded]
      obtain ⟨x, hx⟩ := UpperExponent.exists_eq_or_eq_neg v
      have h0 : x ≠ .zero := by
        rintro rfl
        exact hv (by simpa [UpperExponent.zero, eq_comm] using hx)
      refine ⟨x, (Canon.QuantumTorus.symmetricElement_upper A h0).symm.trans ?_⟩
      rcases hx with hx | hx <;> rw [hx]
      exact Canon.QuantumTorus.symmetricElement_neg A v
  · rintro ⟨x, rfl⟩
    rcases eq_or_ne x .zero with rfl | h0
    · exact ⟨1, Or.inl rfl, by rw [Canon.QuantumTorus.symmetricBasis_zero, map_one]⟩
    · refine ⟨_, Or.inr ⟨x.1, fun h => h0 (Subtype.ext h), rfl⟩, ?_⟩
      rw [symmetricEquiv_threaded, Canon.QuantumTorus.symmetricElement_upper A h0]

/-- **The basis of parallel copies.**  The isomorphism takes the official basis of the links made of
parallel copies of a simple closed curve to the set of the vectors of the basis of powers of the
proofs. -/
theorem image_powerBasis :
    symmetricEquiv A '' Published2.QuantumTorus.powerBasis A =
      Set.range (Canon.QuantumTorus.powerBasis A) := by
  ext y
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := UpperExponent.exists_eq_or_eq_neg v
    refine ⟨x, ?_⟩
    rw [Canon.QuantumTorus.powerBasis_apply, ← symmetricEquiv_curvePower]
    rcases hx with hx | hx <;> rw [hx]
    rw [Published2.QuantumTorus.curvePower_neg]
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.1, rfl⟩, by
      rw [Canon.QuantumTorus.powerBasis_apply, symmetricEquiv_curvePower]⟩

end Published2.Links.QuantumTorus

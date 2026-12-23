import Canon.Lemmas.Links2.ChekhovFock.Fractions
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Published3.QuantumTrace.WeilPeterssonForm

/-!
# The form on balanced edge weights: the proofs' version and the official one

The proofs on fractions of the balanced Chekhov–Fock algebra restrict the edge form of a labelling of
the sides of triangles by edges to the balanced edge weights. It is the form by which the balanced
Chekhov–Fock algebra multiplies, and for an ideal triangulation of a surface it is the official
Weil–Petersson form. The isomorphism of the proofs from the skew field of fractions of the balanced
Chekhov–Fock algebra onto the official balanced fraction algebra sends fractions to the same
fractions.
-/

namespace Published2.Links.ChekhovFock

variable {F E : Type*} [Fintype F]

/-- The form of the proofs on the balanced edge weights is the one by which the monomials of the
balanced Chekhov–Fock algebra multiply. -/
theorem balancedForm_eq (side : F → Fin 3 → E) :
    Skein.ChekhovFock.balancedForm side = Skein.weilPeterssonForm side :=
  rfl

/-- For an ideal triangulation of a surface the form of the proofs on the balanced edge weights is
the official Weil–Petersson form. -/
theorem balancedForm_side_eq {S : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E) :
    Skein.ChekhovFock.balancedForm T.side = Published3.weilPeterssonForm T :=
  rfl

/-- The isomorphism of the proofs from the skew field of fractions of the balanced Chekhov–Fock
algebra onto the balanced fractions of the Chekhov–Fock algebra sends a fraction `U * V⁻¹` to the
fraction `U * V⁻¹`. -/
theorem balancedFractionEquiv_eq [Finite E] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    (side : F → Fin 3 → E) :
    Skein.ChekhovFock.balancedFractionEquiv ω side =
      Published2.ChekhovFock.fractionEquiv (R := R) ω side := by
  have h : (Skein.ChekhovFock.balancedFractionEquiv (R := R) ω side).toAlgHom =
      (Published2.ChekhovFock.fractionEquiv ω side).toAlgHom :=
    Skein.QuantumTorus.FractionField.algHom_ext_e fun k => Subtype.ext <|
      (Skein.ChekhovFock.coe_balancedFractionEquiv_e ω side k).trans <| Eq.symm <|
        (Published2.ChekhovFock.liftFractions_toFractionField ω side _).trans <|
          congrArg (Skein.QuantumTorus.toFractionField ω (Surface.edgeForm side))
            (Skein.ChekhovFock.coe_balancedEquiv_e ω side k)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

end Published2.Links.ChekhovFock

import Canon.Lemmas.Skein.HiattFlip
import Canon.Published2.QuantumTorus.MultLinear

/-!
# Changes of the monomials of square root fraction algebras

An isometry between the lattices of balanced weights of two tables of sides induces an isomorphism
of the square root fraction algebras.  These algebras are the skew fields of fractions of the
quantum tori of the balanced weights, through `Skein.ChekhovFock.balancedFractionEquiv`, and there
the isomorphism is the official multiplicatively linear homomorphism of the isometry.

## Main statements

* `Published2.Links.QuantumTorus.monomialChange_balancedFractionEquiv`
-/

namespace Published2.Links.QuantumTorus

open Skein ChekhovFock Published2.QuantumTorus

/-- The official multiplicatively linear homomorphism of an isometry `N` of the lattices of balanced
weights of two tables of sides is the isomorphism `Skein.ChekhovFock.monomialChange` of the square
root fraction algebras, for all tables of sides and all isometries. -/
theorem monomialChange_balancedFractionEquiv {F F' E E' : Type*} [Fintype F] [Fintype F'] [Finite E]
    [Finite E'] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E)
    (side' : F' → Fin 3 → E')
    (N : Surface.balancedExponents side' ≃+ Surface.balancedExponents side)
    (hN : ∀ a b, balancedForm side (N a) (N b) = balancedForm side' a b)
    (y : Skein.QuantumTorus.FractionField R ω (balancedForm side')) :
    monomialChange ω side side' N hN (balancedFractionEquiv ω side' y) =
      balancedFractionEquiv ω side
        (multLinearFractionHom N.toAddMonoidHom (fun a b => congrArg (ω ^ ·) (hN a b))
          N.injective y) := by
  have key : (QuantumTorus.FractionField.monomialEquiv N hN).toAlgHom =
      multLinearFractionHom (R := R) (q := ω) (q' := ω) N.toAddMonoidHom
        (fun a b => congrArg (ω ^ ·) (hN a b)) N.injective :=
    QuantumTorus.FractionField.algHom_ext_e fun a => by
      have ha : multLinearHom (R := R) (q := ω) (q' := ω) N.toAddMonoidHom
          (fun a b => congrArg (ω ^ ·) (hN a b)) (QuantumTorus.e ω (balancedForm side') a) =
            QuantumTorus.e ω (balancedForm side) (N a) := QuantumTorus.lift_e _ _ _ a
      refine (QuantumTorus.FractionField.monomialEquiv_e N hN a).trans ?_
      rw [← ha]
      exact (QuantumTorus.FractionField.map_toFractionField _ _ _).symm
  rw [← key]
  simp [monomialChange]

end Published2.Links.QuantumTorus

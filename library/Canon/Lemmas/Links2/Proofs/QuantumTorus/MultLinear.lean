import Canon.Lemmas.Links2.Proofs.QuantumTorus.BasedFraction
import Canon.Published2.QuantumTorus.MultLinear

/-!
# Multiplicatively linear homomorphisms of the quantum tori of matrices

A homomorphism of the lattices `ι → ℤ` and `κ → ℤ` that is compatible with the products of the
quantum tori of two integer matrices gives the homomorphism of algebras `M ^ a ↦ M ^ (H a)`, and an
injective one also gives a homomorphism of the skew fields of fractions. Both homomorphisms of the
proofs are the official ones, for the forms of the matrices; every form on these lattices is the
form of a matrix.

## Main statements

* `Published2.Links.QuantumTorus.basedEquiv_multLinearHom`: the maps of the quantum tori.
* `Published2.Links.QuantumTorus.basedFractionEquiv_multLinearFractionHom`: the maps of the skew
  fields of fractions.
-/

namespace Published2.Links.QuantumTorus

open Published2.QuantumTorus (multLinearHom multLinearFractionHom)

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ] {u v : Rˣ}
  {L : Matrix ι ι ℤ} {L' : Matrix κ κ ℤ} (H : (ι → ℤ) →+ (κ → ℤ))
  (h : ∀ a b, v ^ (H a ⬝ᵥ L'.mulVec (H b)) = u ^ (a ⬝ᵥ L.mulVec b))

/-- The official homomorphism of quantum tori that sends each generator `e a` to `e (H a)` is the
homomorphism `M ^ a ↦ M ^ (H a)` of the proofs. -/
theorem basedEquiv_multLinearHom (x : Skein.QuantumTorus R u (matrixForm L)) :
    basedEquiv v L' (multLinearHom (ω := matrixForm L) (ω' := matrixForm L') H h x) =
      Canon.BasedQuantumTorus.map H h (basedEquiv u L x) := by
  have key : (basedEquiv v L').toAlgHom.comp
      (multLinearHom (R := R) (ω := matrixForm L) (ω' := matrixForm L') H h) =
        (Canon.BasedQuantumTorus.map H h).comp (basedEquiv u L).toAlgHom := by
    refine Skein.QuantumTorus.algHom_ext fun a => ?_
    refine (congrArg (basedEquiv v L') (Skein.QuantumTorus.lift_e _ _ _ a)).trans ?_
    rw [basedEquiv_e]
    refine Eq.symm ((congrArg (Canon.BasedQuantumTorus.map H h) (basedEquiv_e u L a)).trans ?_)
    exact Canon.BasedQuantumTorus.map_monomial H h a
  exact DFunLike.congr_fun key x

/-- The official homomorphism of the skew fields of fractions of two quantum tori that is induced by
an injective homomorphism of the lattices is the one of the proofs. -/
theorem basedFractionEquiv_multLinearFractionHom [IsDomain R] (hH : Function.Injective H)
    (x : Skein.QuantumTorus.FractionField R u (matrixForm L)) :
    basedFractionEquiv v L'
        (multLinearFractionHom (ω := matrixForm L) (ω' := matrixForm L') H h hH x) =
      Canon.BasedQuantumTorus.mapFraction H h hH (basedFractionEquiv u L x) := by
  have key : (basedFractionEquiv v L').toAlgHom.comp
      (multLinearFractionHom (R := R) (ω := matrixForm L) (ω' := matrixForm L') H h hH) =
        (Canon.BasedQuantumTorus.mapFraction H h hH).comp (basedFractionEquiv u L).toAlgHom := by
    refine Skein.QuantumTorus.FractionField.algHom_ext fun t => ?_
    have ht : multLinearFractionHom (ω := matrixForm L) (ω' := matrixForm L') H h hH
        (Skein.QuantumTorus.toFractionField u (matrixForm L) t) =
          Skein.QuantumTorus.toFractionField v (matrixForm L') (multLinearHom H h t) :=
      Skein.QuantumTorus.FractionField.map_toFractionField _ _ t
    refine (congrArg (basedFractionEquiv v L') ht).trans ?_
    rw [basedFractionEquiv_toFractionField, basedEquiv_multLinearHom]
    refine Eq.symm ((congrArg (Canon.BasedQuantumTorus.mapFraction H h hH)
      (basedFractionEquiv_toFractionField u L t)).trans ?_)
    exact Canon.BasedQuantumTorus.liftFraction_toFractionRing _ _ _
  exact DFunLike.congr_fun key x

end Published2.Links.QuantumTorus

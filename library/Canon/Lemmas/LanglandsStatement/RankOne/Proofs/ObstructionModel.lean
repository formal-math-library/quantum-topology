import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.AffineStack.Proofs.PointSelfIntersectionDiscrete
import Canon.Lemmas.DerivedGeometry.Postnikov.BaseLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal

/-!
# The model of the positive deformations of local systems of rank one

The positive deformations of local systems of rank one on a curve are modelled by the
self-intersection of a point of the affine line: it is Postnikov local and contractible over
discrete algebras, as the comparison with local systems needs.

## Main results

* `LanglandsStatement.leftFibrations_isPostnikovLocal_obstructionModel`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- **The self-intersection of a point of the affine line** is a Postnikov local left fibration
with contractible fibres over discrete algebras. -/
theorem leftFibrations_isPostnikovLocal_obstructionModel
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj) :
    SSet.leftFibrations (pathFibreProduct o o).hom ∧ IsPostnikovLocal (pathFibreProduct o o) ∧
      ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
        HigherCat.IsWeakEquivalence
          (CartesianMonoidalCategory.toUnit (algebraFibre (pathFibreProduct o o) B)) :=
  have hid : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.rlp_of_isIso _ (𝟙 _)
  ⟨pathFibreProduct.leftFibrations_hom o o (SSet.leftFibrations.of_rlp_monomorphisms hid)
      (SSet.leftFibrations.of_rlp_monomorphisms hid)
      (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).2,
    (isPostnikovLocal_spec (isEquivalence_toAnimated k) _).pointSelfIntersection
      (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).2 o,
    fun _ hB => isWeakEquivalence_toUnit_algebraFibre_pathFibreProduct_self
      (isEquivalence_toAnimated k) AlgEquiv.refl hid o hB⟩

end LanglandsStatement

end

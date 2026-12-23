import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialIdempotent
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialSteps
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitPairMoves

/-!
# The value of the unit on trivial modifications is idempotent

The steps on a trivial modification have a trivial first step, so over the unit of a Satake
functor their move to the convolution is coCartesian at every algebra.  So the sheaf with the value
of the unit colour on trivial modifications has a class that is its own square.

See more: Gaitsgory's outline for GL(2), on spherical units.

## Main results

* `LanglandsTheory.sheafClass_mul_self_unitImage`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory.UnitAssociative (HasInjectiveTriples HasUnitValues)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (hH : HopfAlgebra.IsReductive k H) (hS : HasUnitValues P S)
  (htriples : HasInjectiveTriples P (UnitAssociative.unitImage S)
    (UnitAssociative.unitImage_proj hS.1))

include hR hR' hW hH hS htriples in
/-- **The value of the unit on trivial modifications is idempotent.** -/
theorem sheafClass_mul_self_unitImage
    (x : (Prestack.QCoh (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) _⦋0⦌)
    (hx : (homVertexEquiv _ _).symm x.1.1.1 =
      trivialValue hχ hG (isCorrespondenceSection_sectionAt (UnitAssociative.unitImage S)
          (UnitAssociative.unitImage_proj hS.1) (colourChain.{u} 0))) :
    Prestack.sheafClass x * Prestack.sheafClass x = Prestack.sheafClass x := by
  refine sheafClass_mul_self_of_trivialValue hχ hG hR hR' hW
    (UnitAssociative.unitImage S) (UnitAssociative.unitImage_proj hS.1)
    (fun i a ha => UnitAssociative.isCoCartesianEdge_inertMove hH hS.1 i a ha) ?_ x hx
  intro a ha Y hY z C hC m hm hstep
  exact UnitAssociative.isCoCartesianEdge_pairMove_unitImage hR hR' hW hH hS htriples a ha hY
    fun e => HeckeAction.firstStepExtends_of_trivialModification z hC m hm (hstep 0) e

end LanglandsTheory

end

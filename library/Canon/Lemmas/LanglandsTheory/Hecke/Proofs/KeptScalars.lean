import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ScalarTransport
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.StepChanges

/-!
# Objects correspond at scalar outputs

Chains over an operation with a scalar output are algebras alone, so over every algebra objects
correspond along every map between two such operations.

## Main results

* `LanglandsTheory.Hecke.objectsCorrespond_scalar`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- Objects correspond along every map between operations with scalar outputs. -/
theorem objectsCorrespond_scalar (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {a b z z' : HeckeActionOperad.{u + 1}} {w : a ⟶ z} {g : b ⟶ z'} (s : Fin z.scalars.card)
    (t : Fin z'.scalars.card)
    (f : (⟨a, z, w, Fin.natAdd _ s.castSucc⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶
      ⟨b, z', g, Fin.natAdd _ t.castSucc⟩) : ObjectsCorrespond χ hχ hG f := fun R _ =>
  isEquivalence_fiber_scalarTransport (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (s := ⟨a, z, w, s⟩) (t := ⟨b, z', g, t⟩) f R

end LanglandsTheory.Hecke

end

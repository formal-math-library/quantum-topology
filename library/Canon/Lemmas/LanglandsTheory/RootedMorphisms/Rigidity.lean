import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Identity
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap

/-!
# The identity pulls relative determinants back to themselves alone

For a connected reductive group an element of a relative determinant has one pullback along a
morphism of chains, so the automorphisms of roots over the identity of a chain are the systems of
signs.

## Main results

* `LanglandsTheory.RootedMorphisms.isRigid_of_isReductive`: pulling back along the identity.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra

namespace LanglandsTheory.RootedMorphisms

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The identity of a chain pulls a relative determinant back to itself alone**, for a connected
reductive group. -/
theorem isRigid_of_isReductive (hH : IsReductive k H) (P : ChainPoint.{u, w} X (hopfGroup k H)) :
    IsRigid P := fun _ h ω _ hω =>
  let ⟨_, _, hp⟩ := exists_runPushMap hH (ChainPoint.Hom.id P) h
  ((hp _ _).1 (ChainPoint.isRunPushed_self h ω)).trans ((hp _ _).1 hω).symm

end LanglandsTheory.RootedMorphisms

end

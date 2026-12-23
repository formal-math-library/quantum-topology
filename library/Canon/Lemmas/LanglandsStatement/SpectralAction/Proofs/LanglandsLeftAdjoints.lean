import Canon.Lemmas.LanglandsTheory.LanglandsFunctorColimits
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.LeftAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint

/-!
# The left adjoint of a Langlands functor

A Langlands functor has a left adjoint, which sends the structure sheaf of the local systems to the
vacuum Poincaré object.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isLeftAdjoint_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **A Langlands functor has a left adjoint.** -/
theorem exists_isLeftAdjoint_of_hasLanglandsLaws {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) :
    ∃ F : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ halfTwisted L, IsLeftAdjoint F c :=
  have hc' := LanglandsTheory.HasLanglandsLaws.preservesSmallColimits hG hS.1.choose hc
  StableHomotopy.exists_isLeftAdjoint hc' (fun _ => inferInstance)
    (isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc hc')

end SatakeTheory.CoarseFunctor

end

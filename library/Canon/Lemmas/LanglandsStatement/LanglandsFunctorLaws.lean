import Canon.Lemmas.LanglandsStatement.LanglandsLaws
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Langlands functors and their laws

For dual groups, a Satake functor and a vacuum coefficient, a functor with the two laws of the
coarse Langlands functor is one.

## Main results

* `LanglandsStatement.IsLanglandsFunctor.hasLanglandsLaws`
* `LanglandsStatement.HasLanglandsLaws.isLanglandsFunctor`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}

/-- A Langlands functor intertwines Hecke functors with evaluations and has `coeff` as global
sections. -/
theorem IsLanglandsFunctor.hasLanglandsLaws (h : IsLanglandsFunctor η S coeff c) :
    HasLanglandsLaws η S coeff c :=
  h.2.2.2.2.2

/-- A functor with these laws is a Langlands functor for dual groups, a Satake functor `S` and a
vacuum coefficient `coeff`. -/
theorem HasLanglandsLaws.isLanglandsFunctor (h : HasLanglandsLaws η S coeff c)
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    (hGd : HopfAlgebra.IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.Pinning k H Λ}
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (hS : IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S) {θ : X.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hc : SatakeTheory.CoarseFunctor.IsVacuumCoefficient P θ coeff) :
    IsLanglandsFunctor η S coeff c :=
  ⟨⟨hG, inferInstance⟩, ⟨hGd, inferInstance⟩, hη, hL, ⟨Λ, _, inferInstance, inferInstance, P, Pd,
    ⟨⟨θ, StatementNotions.isInvertible_of_rank_one hθ⟩, hθω.some⟩, hdual, hS, hc⟩, h⟩

end LanglandsStatement

end

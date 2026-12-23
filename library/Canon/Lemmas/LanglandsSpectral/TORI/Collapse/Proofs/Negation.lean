import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.AutomorphicLift
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.Proofs.ColourCollapseEdge
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.SatakeInitialValue

/-!
# No map of families is the identity on representations on the nose

For the classifying stack of the trivial group in the model with two isomorphic points over every
algebra, and a space with a rational point, a map of families from the Satake family to the
spectral family cannot be the identity on representations: it would lift an edge of representations
that is no restriction of an edge of the spectral family.

## Main results

* `LanglandsSpectral.ColourCollapse.not_comp_keepColours_eq`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsStatement.CentralTwistFixtures

noncomputable section

namespace LanglandsSpectral.ColourCollapse

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (pt : spectrum k ⟶ X) {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X (isomorphicPoints k) ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X (isomorphicPoints k))
    (automorphicFamily.proj k H X) S)

include hS in
/-- The edge of representations has a preimage in the Satake family over the operation. -/
theorem exists_satakeFamily_edge (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    ∃ w : (satakeFamily hχ S) _⦋1⦌,
      (satakeFamily.proj hχ S).app _ w = actingChain ∧
        (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S).app _ w =
          separatingEdge pt := by
  obtain ⟨hp, -⟩ := id hS
  have hz : (automorphicFamily.proj k H X).app _ (S.app _ (separatingEdge pt)) =
      actingChain.{u} ⋙ algebraPart :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋1⦌)) (separatingEdge pt)).trans rfl
  obtain ⟨y, hy, hyk⟩ := exists_keepColours_eq χ hχ actingChain (S.app _ (separatingEdge pt)) hz
    fun s hs h => exists_zero_homotopy_satake hS (ComposableArrows.whiskerLeft
      (actingChain.{u} ⋙ algebraPart) (OrderHom.const (Fin 1) (0 : Fin 2)).monotone.functor) hs (by
        refine Eq.trans ?_ h
        refine congrArg Subtype.val (Eq.trans ?_
          (NatTrans.naturality_apply S (SimplexCategory.δ 1).op (separatingEdge pt)))
        refine congrArg (S.app (op ⦋0⦌)) ?_
        refine Eq.trans ?_ (separatingEdge_source pt).symm
        exact congrArg ((DerivedGeometry.zeroFamily _ _).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨w, hw₁, hw₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (globalAutomorphicFamily.keepColours χ hχ) S) y (separatingEdge pt) hyk
  exact ⟨w, (congrArg ((globalAutomorphicFamily.proj χ hχ).app _) hw₁).trans hy, hw₂⟩

include hS pt in
/-- **No map of families is the identity on representations.** -/
theorem not_comp_keepColours_eq (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (Φ : satakeFamily hχ S ⟶ spectralFamily X (isomorphicPoints k))
    (hΦ : Φ ≫ spectralFamily.proj X (isomorphicPoints k) = satakeFamily.proj hχ S) :
    Φ ≫ spectralFamily.keepColours X (isomorphicPoints k) ≠
      pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S := fun h => by
  obtain ⟨w, hw₁, hw₂⟩ := exists_satakeFamily_edge pt hS χ hχ
  exact not_exists_keepColours_eq pt ⟨Φ.app _ w,
    (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) w).trans hw₁,
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) w).trans hw₂⟩

end LanglandsSpectral.ColourCollapse

end

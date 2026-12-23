import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HalfTwist
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenRestrictions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistWeights

/-!
# Degrees of twisted complexes

Let two constructible complexes restrict to the constant sheaf on an open substack with a point. If
`X⟨d⟩` and `Y⟨e⟩` are isomorphic over the algebraic closure of the `ℓ`-adic numbers, then `d = e`.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_of_twistShift_iso`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (U : OpenPart S) (u : Rˣ)

/-- The restriction to an open substack commutes with twists. -/
private def unitTwistRestrictionIso : unitTwist S F u ⋙ restriction F U R ≅
    restriction F U R ⋙ unitTwist (openSubstack U) F u :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Iso.refl _) (by
    refine ((congrArg (· ≫ _) ((frobeniusPullback _ F R).map_id _)).trans
      (Category.id_comp _)).trans (Eq.trans ?_ (Category.comp_id _).symm)
    ext m : 2
    rfl))) fun φ ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm))

end WebsterWilliamson.Weil

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (U : OpenPart S) (r : SquareRoot E k)

/-- The restriction to an open substack commutes with the twists by units. -/
def unitTwistRestrictionIso {R : Type} [CommRing R] (u : Rˣ) :
    Weil.unitTwist S F u ⋙ Weil.restriction F U R ≅
      Weil.restriction F U R ⋙ Weil.unitTwist (Weil.openSubstack U) F u :=
  NatIso.ofComponents
    (fun _ ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Iso.refl _)
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))))
    fun _ ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The restriction to an open substack commutes with half twists. -/
def sheafTwistRestrictionIso (d : ℤ) : Adic.sheafTwist S F r d ⋙ Adic.restriction F E U ≅
    Adic.restriction F E U ⋙ Adic.sheafTwist (Weil.openSubstack U) F r d :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (adicι S F E) (unitTwistRestrictionIso U (r.1 ^ (-d))))

variable {U} [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]
  {X Y : (Adic.constructibleComplex S F E).FullSubcategory}

/-- If a complex restricts to the constant sheaf, then its twists restrict to twists of the constant
sheaf. -/
theorem nonempty_restriction_latticeTwist_iso
    (e : Nonempty ((Adic.restriction F E U).mapDerivedPlus.obj X.obj ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) (d : ℤ) :
    Nonempty ((Adic.restriction F E U).mapDerivedPlus.obj
        (((Adic.latticeTwist S F r d).obj X)⟦d⟧).obj ≅
      ((Plus.singleFunctor _ 0).obj ((Adic.sheafTwist _ F r d).obj
        (Adic.constantSheaf (Weil.openSubstack U) F E)))⟦d⟧) := by
  obtain ⟨e⟩ := e
  let J := (Adic.restriction F E U).mapDerivedPlus
  let e' := ((Adic.sheafTwist S F r d).mapDerivedPlusComp (Adic.restriction F E U)).symm ≪≫
    NatIso.mapDerivedPlus (sheafTwistRestrictionIso U r d) ≪≫ Functor.mapDerivedPlusComp _ _
  exact ⟨J.mapIso (((Adic.constructibleComplex S F E).ι.commShiftIso d).app _) ≪≫
    (J.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso (e'.app X.obj ≪≫
      (Adic.sheafTwist _ F r d).mapDerivedPlus.mapIso e ≪≫ (singlePlusIso _).app _)⟩

variable {r} {Q : GeometricPoint S F} (hQ : Q.point ∈ U.1 F)

include hQ

/-- The degree of a twist can be read off from the complex over the algebraic closure. -/
theorem eq_of_twistShift_iso
    (hX : Nonempty ((Adic.restriction F E U).mapDerivedPlus.obj X.obj ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))
    (hY : Nonempty ((Adic.restriction F E U).mapDerivedPlus.obj Y.obj ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) {d e : ℤ}
    (i : (Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj X) ≅
      (Adic.twistShift S F r e).obj ((Adic.ofLattice S F E).obj Y)) : d = e := by
  by_contra hd
  let J := (Adic.restriction F E U).mapDerivedPlus
  let L (d : ℤ) (X : (Adic.constructibleComplex S F E).FullSubcategory) :
      (Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj X) ≅
        (Adic.ofLattice S F E).obj (((Adic.latticeTwist S F r d).obj X)⟦d⟧) :=
    (shiftFunctor _ d).mapIso ((Adic.ofLatticeTwistIso S F r d).app X) ≪≫
      ((Adic.ofLattice S F E).commShiftIso d).symm.app _
  obtain ⟨m, hm⟩ := ScalarExtension.exists_pow_smul_id_obj_eq_zero
    ((Adic.constructibleComplex S F E).ι ⋙ J ⋙ Plus.homologyFunctor _ (-d))
      (.ofIso ((L d X).symm ≪≫ i ≪≫ L e Y)) (isZero_homology
        (nonempty_restriction_latticeTwist_iso r hY e) (neg_injective.ne hd))
  obtain ⟨e₁⟩ := nonempty_homology_iso (nonempty_restriction_latticeTwist_iso r hX d) rfl
  obtain ⟨e₂⟩ := nonempty_restriction_constantSheaf_iso (S := S) (F := F) E U
  have h₁ : ℓ ^ m • 𝟙 (Adic.constantSheaf (Weil.openSubstack U) F E) = 0 :=
    (Adic.sheafTwist (Weil.openSubstack U) F r d).map_injective (by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
      exact nsmul_id_eq_zero_of_iso (G := 𝟭 _) e₁ hm)
  exact pow_smul_id_restriction_ne_zero (E := E) hQ m
    (nsmul_id_eq_zero_of_iso (G := 𝟭 _) e₂.symm h₁)

end FurtherNotions.WebsterWilliamson

import Canon.Bridge.Proofs.DerivedGeometry.Laft.PointwiseColimits
import Canon.Bridge.Proofs.DerivedGeometry.ProductPreserving.Colimits
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorPresentable
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.Presentable.Reflective

/-!
# Animated algebras form a presentable quasicategory

Animated algebras are reflective among the functors from the opposite of polynomial algebras to
spaces, and closed there under filtered colimits, since these are sifted and hence commute with
finite products.  So they form a presentable quasicategory.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10.

## Main results

* `LanglandsSpectral.isPresentable_animatedAlgebras`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat DerivedGeometry CoherentNerve.Subdiagram

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k]

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Animated algebras are reflective among all functors to spaces. -/
theorem exists_isLeftAdjoint_animatedAlgebras_ι :
    ∃ L, IsLeftAdjoint L (InfinityCat.fullSubcomplex
      ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u})
      {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}).ι := by
  let P : ULift.{u} (PolynomialAlgebraCat k × PolynomialAlgebraCat k) →
      ProductShape (PolynomialAlgebraCat k) := fun t =>
    ⟨_, _, _, t.down.1.inl t.down.2, t.down.1.inr t.down.2⟩
  let pt : PUnit.{u + 1} → PolynomialAlgebraCat k := fun _ => ⟨0⟩
  have h : {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} =
      ProductPreserving.functors P pt :=
    Set.ext fun F => ⟨fun hF => ⟨fun t => hF.2 _ _, fun _ => hF.1⟩,
      fun hF => ⟨hF.2 PUnit.unit, fun R S => hF.1 ⟨(R, S)⟩⟩⟩
  rw [h]
  let X : SSet.QCat.{u + 1} :=
    ⟨(ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u},
      inferInstance⟩
  let D : SSet.QCat.{u + 1} := ⟨ProductPreserving.part P pt, quasicategory_fullSubcomplex _⟩
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects (C := X) (D := D)
    (ObjectProperty.homMk (ProductPreserving.inclusion P pt))
    fun c => ProductPreserving.exists_isStronglyInitial_underObjects P pt c
  exact ⟨L.hom, hL⟩

/-- Animated algebras are closed under filtered colimits among all functors to spaces. -/
theorem isAccessibleFunctor_animatedAlgebras_ι :
    IsAccessibleFunctor.{u} (InfinityCat.fullSubcomplex
      ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u})
      {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}).ι := by
  refine ⟨_, Cardinal.isRegular_aleph0, fun K hK p c hfil hc => ?_⟩
  have := hfil.1
  have hKs : IsSifted K := isSifted_of_isCardinalFiltered Cardinal.isRegular_aleph0 hfil
  obtain ⟨g, y, hg₀, hg, hev⟩ := exists_isColimitCocone_evalAt (p ≫ animatedAlgebras.ι k)
    fun v => hasColimitsOfShape_kanComplexNerve hK (p ≫ animatedAlgebras.ι k ≫ SSet.evalAt _ v)
      |>.imp fun c => Exists.imp fun z hz => ⟨hz.1.trans (Category.assoc _ _ _).symm, hz.2⟩
  obtain ⟨hg₁, -⟩ := id hg
  have hy : IsProductPreservingAlgebra k (SSet.homOfVertex y) :=
    isProductPreservingAlgebra_of_isColimitCocone k hKs hg₁ hev fun j => by
      rw [hg₀]
      exact (vertex_mem_fullSubcomplex_iff (P := {F | IsProductPreservingAlgebra k
        (SSet.homOfVertex F)}) _).1 (p.app _ j).2
  obtain ⟨d, hd, hdy⟩ := exists_coconeCylinder_eq (p := p ≫ animatedAlgebras.ι k) g y hg₀ hg₁
  subst hd hdy
  exact mapsToColimit_fullSubcomplex_ι (hg.sset) hy hc

/-- **Animated algebras form a presentable quasicategory.** -/
theorem isPresentable_animatedAlgebras : InfinityCat.IsPresentable.{u} (animatedAlgebras k) :=
  IsPresentable.fullSubcomplex_of_isLeftAdjoint
    (isPresentable_functors (CoherentNerve.Subdiagram.small_opIndex _) isPresentable_spaces)
    (exists_isLeftAdjoint_animatedAlgebras_ι k) (isAccessibleFunctor_animatedAlgebras_ι k)

end LanglandsSpectral

end

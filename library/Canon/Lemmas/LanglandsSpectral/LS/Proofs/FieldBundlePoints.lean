import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundlePoints

/-!
# Points over fields as restrictions of the points of all bundles

The points over fields of the stack of local systems can be chosen to be the restriction of the
points of all bundles with connection.  A bundle over a field then has one point, and a morphism
of such bundles one class of an edge, in both readings.

## Main results

* `LanglandsSpectral.exists_fieldBundlePoints`
* `LanglandsSpectral.fieldPoint_eq_bundlePoint`
* `LanglandsSpectral.fieldEdgeClass_comp_eqToHom`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry ClassicalLanglands
open DerivedGeometry InfinityCat LanglandsStatement
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open SSet (hoObj)

noncomputable section

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {BG : Prestack k}

/-- The bundles over fields among all bundles. -/
abbrev fieldBundlesInclusion :
    (fieldBundles X H).FullSubcategory ⥤ (allBundles X H).FullSubcategory :=
  ObjectProperty.ιOfLE fun _ _ => trivial

variable
  {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
  {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
    pullback (localSystems X BG).proj (fieldConstants k)}
  (he : e ≫ pullback.fst _ _ = nerveMap fieldBundlesInclusion ≫ g)

include he

/-- **The point of a bundle over a field is its point among all bundles.** -/
theorem fieldPoint_eq_bundlePoint (A : (fieldBundles X H).FullSubcategory) :
    (e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A) = bundlePoint g A.1 :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) he).trans
    (congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- **The classes of the edges of a morphism of bundles over fields agree.** -/
theorem fieldEdgeClass_comp_eqToHom {A A' : (fieldBundles X H).FullSubcategory} (m : A ⟶ A') :
    SSet.edgeClass ((nerve.edgeMk m).map (e ≫ pullback.fst _ _)) ≫
        eqToHom (congrArg hoObj (fieldPoint_eq_bundlePoint he A')) =
      eqToHom (congrArg hoObj (fieldPoint_eq_bundlePoint he A)) ≫
        bundleMorphismClass g m.hom := by
  refine InfinityCat.edgeClass_comp_eqToHom _ _ ?_ (fieldPoint_eq_bundlePoint he A)
    (fieldPoint_eq_bundlePoint he A')
  exact (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk m).edge) he).trans
    (congrArg (g.app (op ⦋1⦌)) (CategoryTheory.nerveMap_app_mk₁ fieldBundlesInclusion m))

omit he

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]

omit g e in
/-- **The points over fields restricted from the points of all bundles exist**, with the
comparisons of both. -/
theorem exists_fieldBundlePoints [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
      (fa : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        (localSystems X BG).points)
      (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        pullback (localSystems X BG).proj (fieldConstants k)),
      (AreNaturallyEquivalentOver BG.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
        constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _) ∧
        (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
          (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
            (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
            (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
            ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
            ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))) ∧
      IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e ∧
      IsComparedFieldPoints ψ f e ∧
      AreNaturallyEquivalent f.left (e ≫ pullback.fst _ _) ∧
      IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ hρ
        (LanglandsStatement.classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f ∧
      IsComparedBundlePoints ψ ρ hρ fa g ∧
      e ≫ pullback.fst _ _ = nerveMap fieldBundlesInclusion ≫ g := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη
    (ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack hT hG
      exists_generalLinear_loops hη)
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨fa, g, hg⟩ := exists_comparedBundlePoints ψ hψ ρ hρ hρc
  obtain ⟨f, e, hf, hequiv, hcomp, hnat, he⟩ := hg.exists_comparedFieldPoints hψ
  exact ⟨ψ, ρ, hρ, fa, g, f, e, ⟨hψη, hρc, hψ⟩, hequiv, hcomp, hnat, hf, hg, he⟩

end LanglandsSpectral

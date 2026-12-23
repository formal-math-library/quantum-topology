import Canon.Lemmas.LanglandsSpectral.LS.Bridge.DeformationPaths
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategory
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ClassifiedFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedDeformations
import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.ClassifiedCharts
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.UniformSquares

/-!
# Squares of classified deformations along morphisms of bundles

The path of the point of a deformation of an object is the value of the classifying map at the
arrow of the deformation.  So a map of deformations on an open over a morphism of bundles on a
curve gives, through uniform lifts, a square of points whose ends of the step are the paths of
the classified deformations and whose end of the augmentation is the morphism of points.

## Main results

* `LanglandsSpectral.deformationPath_classifiedPoint`
* `LanglandsSpectral.exists_classified_square`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

section Paths

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k) {B : Type (u + 1)} [Category.{u} B]
  (r : B ⥤ CommAlgCat.{u} k) (A : B) {Y : Prestack k}
  (g : (nerve B : SSet.{u + 1}) ⟶ Y.points)
  (hg : g ≫ Y.proj = nerveMap (r ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  {σ : Y.points _⦋0⦌} (hσ : g.app (op ⦋0⦌) (nerveEquiv.symm A) = σ) (hA : r.obj A = K)

/-- **The path of a classified deformation** is the value at its arrow. -/
theorem deformationPath_classifiedPoint {V : ModuleCat.{u} K}
    (x : (ObjectDeformation.forget K r A).Fiber V) :
    deformationPath (classifiedPoint (p := ObjectDeformation.forget K r A)
        (T := constModules K) (D := deformationsOver K Y σ)
        (ObjectDeformation.classify K r A hg hσ hA)
        (ObjectDeformation.classify_comp K r A hg hσ hA) x) =
      InfinityCat.arrowMap x.1.hom ≫ g := by
  let z := classifiedPoint (p := ObjectDeformation.forget K r A)
    (T := constModules K) (D := deformationsOver K Y σ)
    (ObjectDeformation.classify K r A hg hσ hA)
    (ObjectDeformation.classify_comp K r A hg hσ hA) x
  let x₀ : (nerve (ObjectDeformation K r A) : SSet.{u + 1}) _⦋0⦌ := objectVertex x.1
  have e : SSet.const (X := Δ[1]) z ≫
      (pullback.fst _ _ ≫ (Prestack.deformations K Y σ).ι ≫ pullback.fst _ _) =
      SSet.const x₀ ≫ ObjectDeformation.classifyEdges K r A g := by
    have hz : SSet.const (X := Δ[1]) z ≫
        (pullback.fst _ _ : _ ⟶ (deformationsOver K Y σ).left) =
        SSet.const x₀ ≫ ObjectDeformation.classify K r A hg hσ hA :=
      (SSet.const_comp _ _).trans ((congrArg SSet.const
        (fst_app_classifiedPoint (ObjectDeformation.classify K r A hg hσ hA)
          (ObjectDeformation.classify_comp K r A hg hσ hA) x)).trans (SSet.const_comp _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (ObjectDeformation.classify_fst K r A hg hσ hA))))
  rw [deformationPath, deformationEdges, MonoidalClosed.uncurry_eq,
    ← Category.assoc (lift _ _), lift_whiskerLeft, e, ← lift_whiskerLeft, Category.assoc,
    ← MonoidalClosed.uncurry_eq, ObjectDeformation.classifyEdges, MonoidalClosed.uncurry_curry,
    ← Category.assoc (lift _ _)]
  have hβ : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const x₀) ≫ (β_ _ _).hom =
      lift (SSet.const x₀) (𝟙 _) := by
    ext n z <;> rfl
  rw [hβ, ← Category.assoc]
  refine congrArg (· ≫ g) (SSet.yonedaEquiv.injective ?_)
  exact (component_nerveHomotopy _ _).trans
    (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve B))
      (ComposableArrows.mk₁ x.1.hom)).symm

end Paths

section Squares

open AlgebraicGeometry ClassicalLanglands LanglandsStatement
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry.CotangentSpacePoint (pointVertex)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
  {f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {L : (nerve P.FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems X BG).points}
  {cls : FamilyClass ψ hρX f}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {i : U ⟶ X} [IsOpenImmersion i.left]

/-- The path of the deformation classified by a family on an open. -/
abbrev IsPointFamily.classifiedPath {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {S : PointLift A BG ψ hρX}
    {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
      (localSystems U BG).points}
    (hg : IsPointFamily hρXc S i g) {V : ModuleCat.{u} A.toBunPoint.algebra}
    (x : (ObjectDeformation.forget A.toBunPoint.algebra (bundleAlgebras U H)
      (LocalSystemPoint.restrictObj i A)).Fiber V) :
    (Δ[1] : SSet.{u + 1}) ⟶ (localSystems U BG).points :=
  deformationPath (classifiedPoint (p := ObjectDeformation.forget A.toBunPoint.algebra
      (bundleAlgebras U H) (LocalSystemPoint.restrictObj i A))
    (T := constModules A.toBunPoint.algebra)
    (D := deformationsOver A.toBunPoint.algebra (localSystems U BG)
      ((restrictPoints BG i).app _ S.point))
    hg.classify
    (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras U H)
      (LocalSystemPoint.restrictObj i A) hg.proj hg.app_point rfl) x)

/-- **The square of a map of deformations over a morphism of bundles.** -/
theorem exists_classified_square (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras P) ▷ Δ[1] ≫ G)
    (hL₀ : SSet.ι₀ ≫ L = f.left)
    {A A' : P.FullSubcategory} {S : PointLift A.1 BG ψ hρX} {S' : PointLift A'.1 BG ψ hρX}
    (hS : IsUniformLift G L cls A S) (hS' : IsUniformLift G L cls A' S')
    {g g' : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
      (localSystems U BG).points}
    (hg : IsPointFamily hρXc S i g) (hg' : IsPointFamily hρXc S' i g') (m : A ⟶ A')
    {V : ModuleCat.{u} A.1.toBunPoint.algebra} {V' : ModuleCat.{u} A'.1.toBunPoint.algebra}
    (x : (ObjectDeformation.forget A.1.toBunPoint.algebra (bundleAlgebras U H)
      (LocalSystemPoint.restrictObj i A.1)).Fiber V)
    (x' : (ObjectDeformation.forget A'.1.toBunPoint.algebra (bundleAlgebras U H)
      (LocalSystemPoint.restrictObj i A'.1)).Fiber V')
    (t : x.1.obj ⟶ x'.1.obj) (w : t ≫ x'.1.hom = x.1.hom ≫ (propertyRestrict P i).map m) :
    ∃ sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems U BG).points,
      sq ≫ (localSystems U BG).proj = (β_ _ _).hom ≫ bundleSquare m x.1.hom x'.1.hom t w ≫
        nerveMap (bundleAlgebras U H ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k ∧
      SSet.ι₀ ≫ sq = hg.classifiedPath x ∧
      SSet.ι₁ ≫ sq = hg'.classifiedPath x' ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ sq =
        InfinityCat.arrowMap m ≫ (SSet.ι₁ ≫ L) ≫ restrictPoints BG i := by
  obtain ⟨Hsq, h, h₀, h₁, ht⟩ :=
    exists_uniform_square hG₀ hG₁ hL hL₀ hS hS' hg hg' m x.1.hom x'.1.hom t w
  have e₀ : (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ _) ≫ (β_ _ _).hom = squareSide 0 := by
    ext n z <;> rfl
  have e₁ : (SSet.ι₁ : (Δ[1] : SSet.{u + 1}) ⟶ _) ≫ (β_ _ _).hom = squareSide 1 := by
    ext n z <;> rfl
  have eTop : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)))
      (𝟙 (Δ[1] : SSet.{u + 1})) ≫ (β_ _ _).hom = SSet.ι₁ := by
    ext n z <;> rfl
  refine ⟨(β_ _ _).hom ≫ Hsq, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, h]
  · rw [reassoc_of% e₀, h₀]
    exact (deformationPath_classifiedPoint _ _ _ _ hg.proj hg.app_point rfl x).symm
  · rw [reassoc_of% e₁, h₁]
    exact (deformationPath_classifiedPoint _ _ _ _ hg'.proj hg'.app_point rfl x').symm
  · rw [reassoc_of% eTop, ht]

end Squares

end LanglandsSpectral

end

import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ArrowCylinders
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.UniformLifts
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SquareLifts

/-!
# Squares of points between uniform lifts

A morphism of bundles with connection on a curve and a commutative square over its restriction to
an open give a square of points of local systems on the open, over the constant simplicial
algebras, whose sides over the two vertical arrows are those of the families through the uniform
lifts and whose side over the restriction is that of the morphism of points, exactly.

## Main results

* `LanglandsSpectral.exists_uniform_square`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace LanglandsSpectral

/-- A side of the cylinder of a map of arrows is one of the arrows. -/
theorem squareSide_nerveArrowCylinder {D : Type (u + 1)} [Category.{u} D] {a b : Arrow D}
    (t : a ⟶ b) :
    squareSide 0 ≫ nerveArrowCylinder.{u + 1, u} (InfinityCat.arrowMap t) =
      InfinityCat.arrowMap a.hom ∧
      squareSide 1 ≫ nerveArrowCylinder.{u + 1, u} (InfinityCat.arrowMap t) =
        InfinityCat.arrowMap b.hom := by
  have key : ∀ (i : Fin 2) (c : Arrow D),
      (InfinityCat.arrowMap t).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = nerveEquiv.symm c →
        squareSide i ≫ nerveArrowCylinder.{u + 1, u} (InfinityCat.arrowMap t) =
          InfinityCat.arrowMap c.hom := by
    intro i c hc
    show lift _ _ ≫ InfinityCat.arrowMap t ▷ Δ[1] ≫ _ = _
    rw [lift_whiskerRight_assoc, SSet.const_comp, hc]
    refine SSet.yonedaEquiv.injective ?_
    exact (component_nerveHomotopy _ _).trans
      (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D)) (ComposableArrows.mk₁ c.hom)).symm
  exact ⟨key 0 a (InfinityCat.arrowMap_app_zero t), key 1 b (InfinityCat.arrowMap_app_one t)⟩

/-- The end of an arrow, as a constant side of a cylinder. -/
theorem squareSide_one_arrowMap {C : Type (u + 1)} [Category.{u} C] {c c' : C} (h : c ⟶ c')
    {Z : SSet.{u + 1}} (F : (nerve C : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z) :
    squareSide 1 ≫ InfinityCat.arrowMap h ▷ Δ[1] ≫ F =
      lift (SSet.const (nerveEquiv.symm c' : (nerve C : SSet.{u + 1}) _⦋0⦌)) (𝟙 _) ≫ F := by
  rw [lift_whiskerRight_assoc, SSet.const_comp, InfinityCat.arrowMap_app_one]

/-- The two sides of a cylinder over an arrow. -/
theorem squareSide_arrowMap_end {C : Type (u + 1)} [Category.{u} C] {c c' : C} (h : c ⟶ c')
    {Z : SSet.{u + 1}} (F : (nerve C : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z) :
    squareSide 0 ≫ InfinityCat.arrowMap h ▷ Δ[1] ≫ F =
      lift (SSet.const (nerveEquiv.symm c : (nerve C : SSet.{u + 1}) _⦋0⦌)) (𝟙 _) ≫ F := by
  rw [lift_whiskerRight_assoc, SSet.const_comp, InfinityCat.arrowMap_app_zero]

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

/-- The square of a commutative square of bundles on the open over a restricted morphism. -/
abbrev bundleSquare {A A' : P.FullSubcategory} (m : A ⟶ A')
    {c c' : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    (a : c ⟶ (propertyRestrict P i).obj A) (a' : c' ⟶ (propertyRestrict P i).obj A') (t : c ⟶ c')
    (w : t ≫ a' = a ≫ (propertyRestrict P i).map m) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) :=
  nerveArrowCylinder.{u + 1, u} (InfinityCat.arrowMap
    (Arrow.homMk t ((propertyRestrict P i).map m) w : Arrow.mk a ⟶ Arrow.mk a'))

/-- **The square of points.** -/
theorem exists_uniform_square (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras P) ▷ Δ[1] ≫ G)
    (hL₀ : SSet.ι₀ ≫ L = f.left)
    {A A' : P.FullSubcategory} {S : PointLift A.1 BG ψ hρX} {S' : PointLift A'.1 BG ψ hρX}
    (hS : IsUniformLift G L cls A S) (hS' : IsUniformLift G L cls A' S')
    {g g' : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
      (localSystems U BG).points}
    (hg : IsPointFamily hρXc S i g) (hg' : IsPointFamily hρXc S' i g') (m : A ⟶ A')
    {c c' : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    (a : c ⟶ (propertyRestrict P i).obj A) (a' : c' ⟶ (propertyRestrict P i).obj A') (t : c ⟶ c')
    (w : t ≫ a' = a ≫ (propertyRestrict P i).map m) :
    ∃ Hsq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems U BG).points,
      Hsq ≫ (localSystems U BG).proj = bundleSquare m a a' t w ≫
        nerveMap (bundleAlgebras U H ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k ∧
      squareSide 0 ≫ Hsq = InfinityCat.arrowMap a ≫ g ∧
      squareSide 1 ≫ Hsq = InfinityCat.arrowMap a' ≫ g' ∧
      SSet.ι₁ ≫ Hsq = InfinityCat.arrowMap m ≫ (SSet.ι₁ ≫ L) ≫ restrictPoints BG i := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨gA, ΦA, hcA, hΦA, hΦA₀, hΦAb, rfl⟩ := hg
  obtain ⟨gB, ΦB, hcB, hΦB, hΦB₀, hΦBb, rfl⟩ := hg'
  rw [hS.transformation_eq] at hΦA
  rw [hS'.transformation_eq] at hΦB
  rw [hS.path_eq] at hΦAb
  rw [hS'.path_eq] at hΦBb
  obtain ⟨g₀, ε, hε⟩ := exists_uniform_edges (f := f) (G := G) (L := L) (cls := cls) hρXc i
  obtain ⟨δA, hδA⟩ := hε A S hS gA hcA
  obtain ⟨δB, hδB⟩ := hε A' S' hS' gB hcB
  let r := bundleAlgebras U H
  let R := propertyRestrict P i
  let sq := bundleSquare m a a' t w
  let μ : (Δ[1] : SSet.{u + 1}) ⟶ nerve P.FullSubcategory := InfinityCat.arrowMap m
  have e := squareSide_nerveArrowCylinder
    (Arrow.homMk t (R.map m) w : Arrow.mk a ⟶ Arrow.mk a')
  have e₀ : squareSide 0 ≫ sq = InfinityCat.arrowMap a := e.1
  have e₁ : squareSide 1 ≫ sq = InfinityCat.arrowMap a' := e.2
  have eTop : SSet.ι₁ ≫ sq = μ ≫ nerveMap R :=
    (ι₁_nerveArrowCylinder _).trans ((InfinityCat.arrowMap_nerveMap _ _).trans
      (InfinityCat.arrowMap_nerveMap m R).symm)
  have hq : SSet.leftFibrations (localSystems U BG).proj := (localSystems U BG).property
  have hr : nerveMap R ≫ nerveMap r = nerveMap (propertyAlgebras P) := rfl
  have hδ : ∀ {B : P.FullSubcategory} {x : (FamilySpace U BG r) _⦋0⦌} (δ : SSet.Edge g₀ x),
      (indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i B.1))
          (atObject_bundleAlgebras B.1 rfl)).app _ δ.edge =
        (indexFamilies U BG (atObject B) (atObject_propertyAlgebras B)).app _ ε.edge →
      lift (SSet.const (nerveEquiv.symm (R.obj B) : (nerve _ : SSet.{u + 1}) _⦋0⦌)) (𝟙 _) ≫
          δ.edge.1 =
        lift (SSet.const (nerveEquiv.symm B : (nerve P.FullSubcategory : SSet.{u + 1}) _⦋0⦌))
          (𝟙 _) ≫ ε.edge.1 := by
    intro B x δ h
    have h' := congrArg (fun z => lift (SSet.const onePointVertex) (𝟙 _) ≫ z.1) h
    refine Eq.trans ?_ (h'.trans ?_)
    · refine (congrArg (· ≫ δ.edge.1) ?_).trans (Category.assoc _ _ _)
      rw [lift_whiskerRight, SSet.const_comp, nerveMap_app_vertex _ rfl]
      rfl
    · refine ((congrArg (· ≫ ε.edge.1) ?_).trans (Category.assoc _ _ _)).symm
      rw [lift_whiskerRight, SSet.const_comp, nerveMap_app_vertex _ rfl]
      rfl
  -- the square over algebras
  obtain ⟨H₀, hH₀, hH₀v, hH₀s, hH₀t⟩ := exists_square_lift hq
    (fst _ _ ≫ sq ≫ nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) (sq ≫ mapOverVertex g₀)
    (by rw [SSet.ι₀_fst_assoc, Category.assoc]; exact congrArg (sq ≫ ·) (Over.w (familyHom g₀)))
    ![InfinityCat.arrowMap a ▷ Δ[1] ≫ δA.edge.1, InfinityCat.arrowMap a' ▷ Δ[1] ≫ δB.edge.1]
    (μ ▷ Δ[1] ≫ ε.edge.1)
    (Fin.forall_fin_two.2 ⟨by
      show (InfinityCat.arrowMap a ▷ Δ[1] ≫ δA.edge.1) ≫ _ = _
      rw [Category.assoc, δA.edge.2, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        reassoc_of% e₀], by
      show (InfinityCat.arrowMap a' ▷ Δ[1] ≫ δB.edge.1) ≫ _ = _
      rw [Category.assoc, δB.edge.2, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        reassoc_of% e₁]⟩)
    (by
      rw [Category.assoc, ε.edge.2, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        reassoc_of% eTop, reassoc_of% hr])
    (Fin.forall_fin_two.2 ⟨by
      show SSet.ι₀ ≫ InfinityCat.arrowMap a ▷ Δ[1] ≫ δA.edge.1 = _
      rw [SSet.ι₀_comp_assoc, ι₀_mapOverEdge_comp, reassoc_of% e₀], by
      show SSet.ι₀ ≫ InfinityCat.arrowMap a' ▷ Δ[1] ≫ δB.edge.1 = _
      rw [SSet.ι₀_comp_assoc, ι₀_mapOverEdge_comp, reassoc_of% e₁]⟩)
    (by
      rw [SSet.ι₀_comp_assoc, ι₀_mapOverEdge_comp, mapOverVertex_precomp, reassoc_of% eTop])
    (Fin.forall_fin_two.2 ⟨by
      show squareSide 1 ≫ InfinityCat.arrowMap a ▷ Δ[1] ≫ δA.edge.1 = squareSide 0 ≫ _
      rw [squareSide_one_arrowMap, squareSide_arrowMap_end]
      exact hδ δA hδA, by
      show squareSide 1 ≫ InfinityCat.arrowMap a' ▷ Δ[1] ≫ δB.edge.1 = squareSide 1 ≫ _
      rw [squareSide_one_arrowMap, squareSide_one_arrowMap]
      exact hδ δB hδB⟩)
  -- moved to constant simplicial algebras
  obtain ⟨H₁, hH₁, hH₁v, hH₁s, hH₁t⟩ := exists_square_lift hq
    ((sq ≫ nerveMap r) ▷ Δ[1] ≫ G) (SSet.ι₁ ≫ H₀)
    (by
      rw [Category.assoc, hH₀, SSet.ι₁_fst_assoc, SSet.ι₀_comp_assoc, hG₀, Category.assoc]
      rfl)
    ![InfinityCat.arrowMap a ▷ Δ[1] ≫ ΦA, InfinityCat.arrowMap a' ▷ Δ[1] ≫ ΦB]
    (μ ▷ Δ[1] ≫ L ≫ restrictPoints BG i)
    (Fin.forall_fin_two.2 ⟨by
      show (InfinityCat.arrowMap a ▷ Δ[1] ≫ ΦA) ≫ _ = _
      rw [Category.assoc, hΦA, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        reassoc_of% e₀], by
      show (InfinityCat.arrowMap a' ▷ Δ[1] ≫ ΦB) ≫ _ = _
      rw [Category.assoc, hΦB, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        reassoc_of% e₁]⟩)
    (by
      rw [Category.assoc, Category.assoc, restrictPoints_proj, hL, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, reassoc_of% eTop, hr])
    (Fin.forall_fin_two.2 ⟨by
      show SSet.ι₀ ≫ InfinityCat.arrowMap a ▷ Δ[1] ≫ ΦA = squareSide 0 ≫ SSet.ι₁ ≫ H₀
      rw [SSet.ι₀_comp_assoc, hΦA₀, ← SSet.ι₁_comp_assoc, hH₀s 0]
      show _ = SSet.ι₁ ≫ InfinityCat.arrowMap a ▷ Δ[1] ≫ δA.edge.1
      rw [SSet.ι₁_comp_assoc, ι₁_mapOverEdge_comp], by
      show SSet.ι₀ ≫ InfinityCat.arrowMap a' ▷ Δ[1] ≫ ΦB = squareSide 1 ≫ SSet.ι₁ ≫ H₀
      rw [SSet.ι₀_comp_assoc, hΦB₀, ← SSet.ι₁_comp_assoc, hH₀s 1]
      show _ = SSet.ι₁ ≫ InfinityCat.arrowMap a' ▷ Δ[1] ≫ δB.edge.1
      rw [SSet.ι₁_comp_assoc, ι₁_mapOverEdge_comp]⟩)
    (by
      rw [SSet.ι₀_comp_assoc, reassoc_of% hL₀, ← SSet.ι₁_comp_assoc, hH₀t, SSet.ι₁_comp_assoc,
        ι₁_mapOverEdge_comp]
      exact congrArg (μ ≫ ·) ((congrArg (· ≫ restrictPoints BG i)
        (mapOverVertex_vertexOfMap f.left (Over.w f)).symm).trans
          (mapOverVertex_postcomp _ _ (classifiedValue f)).symm))
    (Fin.forall_fin_two.2 ⟨by
      show squareSide 1 ≫ InfinityCat.arrowMap a ▷ Δ[1] ≫ ΦA = squareSide 0 ≫ _
      rw [squareSide_one_arrowMap, squareSide_arrowMap_end, ← Category.assoc]
      exact hΦAb, by
      show squareSide 1 ≫ InfinityCat.arrowMap a' ▷ Δ[1] ≫ ΦB = squareSide 1 ≫ _
      rw [squareSide_one_arrowMap, squareSide_one_arrowMap, ← Category.assoc]
      exact hΦBb⟩)
  refine ⟨SSet.ι₁ ≫ H₁, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hH₁, SSet.ι₁_comp_assoc, hG₁, Category.assoc]
    rfl
  · rw [← SSet.ι₁_comp_assoc, hH₁s 0]
    exact SSet.ι₁_comp_assoc _ _
  · rw [← SSet.ι₁_comp_assoc, hH₁s 1]
    exact SSet.ι₁_comp_assoc _ _
  · rw [← SSet.ι₁_comp_assoc, hH₁t, SSet.ι₁_comp_assoc, Category.assoc]

end LanglandsSpectral

end

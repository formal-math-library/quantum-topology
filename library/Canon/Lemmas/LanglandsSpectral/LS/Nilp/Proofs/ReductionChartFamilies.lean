import Canon.Lemmas.LanglandsSpectral.LS.Nilp.PointedSquares
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.ReductionChartEdges

/-!
# One homotopy between reductions and bundles extending to the point families on opens

The points of reductions over fields, composed with an induced classifying map, and the points of
their bundles are joined by one homotopy over constant simplicial algebras; on every open the
point families through uniform lifts are joined by homotopies that restrict to it at each reduction.

## Main results

* `LanglandsSpectral.exists_reductionChartFamilies`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
open InfinityCat.mappingFibration LanglandsStatement DerivedGeometry.Prestack RightComodule
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace LanglandsSpectral

/-- An end of a square commutes with a vertex of the source. -/
theorem lift_const_comp_whiskerRight {P : SSet.{u}} (x : P _⦋0⦌)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (SSet.const v) (𝟙 Δ[1]) ≫ lift (SSet.const x) (𝟙 Δ[1]) ▷ Δ[1] =
      lift (SSet.const x) (𝟙 Δ[1]) ≫ lift (𝟙 P) (SSet.const v) ▷ Δ[1] := by
  ext n z <;> rfl

/-- Restriction along the source commutes with maps of the target. -/
theorem postcomp_precomp_left {S : SSet.{u}} {N N' W W' : Over S} (g : N' ⟶ N) (h : W ⟶ W') :
    (mappingFibration.postcomp N h).left ≫ (mappingFibration.precomp g W').left =
      (mappingFibration.precomp g W).left ≫ (mappingFibration.postcomp N' h).left :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (MappingSimplex.mk x.base) (Category.assoc _ _ _).symm

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] {π : H →ₐc[k] H'} {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {η' : classifyingPoints k H' ⟶ Z.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  (hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
  {fam : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {fam' : Over.mk (nerveMap (propertyAlgebras (allBundles X H')) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z).obj}
  {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
    (localSystems X BG).points}
  {L' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
    (localSystems X Z).points}

include hμ hρXc in
/-- **The points of reductions and of their bundles are joined by one homotopy that extends to
the point families on every open.** -/
theorem exists_reductionChartFamilies (hη : IsClassifyingStack k H η) {f : Z ⟶ BG}
    (hf : IsInducedClassifyingMap π η' η f)
    (hψ : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ' : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left)
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (hL : L ≫ (localSystems X BG).proj =
      nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G)
    (hL₀ : SSet.ι₀ ≫ L = fam.left)
    (hL' : L' ≫ (localSystems X Z).proj =
      nerveMap (propertyAlgebras (allBundles X H')) ▷ Δ[1] ≫ G)
    (hL'₀ : SSet.ι₀ ≫ L' = fam'.left)
    (cls : FamilyClass ψ hρX fam) (cls' : FamilyClass ψ' hρX fam') :
    ∃ E : (nerve (fieldReductions π X).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (localSystems X BG).points,
      SSet.ι₀ ≫ E = nerveMap (reductionSmall π X) ≫ nerveMap fieldBundlesInclusion ≫
        (SSet.ι₁ ≫ L') ≫ Hom.points (localSystemsMap X f) ∧
      SSet.ι₁ ≫ E = nerveMap (reductionBundle π X) ≫ nerveMap fieldBundlesInclusion ≫
        SSet.ι₁ ≫ L ∧
      E ≫ (localSystems X BG).proj =
        fst _ _ ≫ nerveMap (reductionAlgebras π X) ≫ constantPoints k ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
        [SmoothOfRelativeDimension 1 U.hom] (i : U ⟶ X) [IsOpenImmersion i.left]
        (a : (fieldReductions π X).FullSubcategory)
        (S' : PointLift a.1.small Z ψ' hρX)
        (_ : IsUniformLift G L' cls' (allBundlesObj a.1.small) S')
        (S : PointLift a.1.bundle BG ψ hρX)
        (_ : IsUniformLift G L cls (allBundlesObj a.1.bundle) S)
        (g' : (nerve (LocalSystemPoint U ((Spec (.of H')).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
          (localSystems U Z).points) (_ : IsPointFamily hρXc S' i g')
        (g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
          (localSystems U BG).points) (_ : IsPointFamily hρXc S i g),
        ∃ Hh : (nerve (Reduction π U) : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems U BG).points,
          SSet.ι₀ ≫ Hh =
            nerveMap (Reduction.toSmall π U) ≫ g' ≫ Hom.points (localSystemsMap U f) ∧
          SSet.ι₁ ≫ Hh = nerveMap (Reduction.toBundle π U) ≫ g ∧
          Hh ≫ (localSystems U BG).proj = fst _ _ ≫
            nerveMap ((Reduction.toBundle π U ⋙ bundleAlgebras U H) ⋙
              Functor.const SimplexCategoryᵒᵖ) ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k ∧
          lift (SSet.const (nerveEquiv.symm (a.1.restrictObj i)))
              (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Hh =
            lift (SSet.const (nerveEquiv.symm a)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ E ≫
              restrictPoints BG i := by
  obtain ⟨ε, hε⟩ := exists_chartEdges hμ hρXc (G := G) (L := L) (L' := L') hη hf hψ hψ' cls cls'
  let r := reductionAlgebras π X
  let small := reductionSmall π X ⋙ fieldBundlesInclusion
  let bundle := reductionBundle π X ⋙ fieldBundlesInclusion
  let fX := Hom.points (localSystemsMap X f)
  have hr : nerveMap small ≫ nerveMap (propertyAlgebras (allBundles X H')) =
      nerveMap r :=
    (HigherCat.nerveMap_comp _ _).symm.trans (congrArg nerveMap smallInclusion_algebras)
  -- the cylinder on the curve
  obtain ⟨C, hC, hC₀, hC₁, hCE⟩ := exists_cylinder_of_starts (nerveMap r ▷ Δ[1] ≫ G)
    ((nerveMap small ▷ Δ[1] ≫ L') ≫ fX)
    (nerveMap bundle ▷ Δ[1] ≫ L) ε.edge.1 (localSystems X BG).property
    (by
      rw [Category.assoc, Hom.points_proj, Category.assoc, hL', ← comp_whiskerRight_assoc, hr])
    (by
      rw [Category.assoc, hL, ← comp_whiskerRight_assoc]
      rfl)
    (by
      rw [ε.edge.2, SSet.ι₀_comp_assoc, hG₀])
    (by
      rw [ι₀_mapOverEdge_comp, mapOverVertex_postcomp, mapOverVertex_precomp,
        mapOverVertex_vertexOfMap, Category.assoc]
      exact (((congrArg (SSet.ι₀ ≫ ·) (Category.assoc _ _ _)).trans
        (SSet.ι₀_comp_assoc _ _)).trans
          (congrArg (nerveMap _ ≫ ·) ((reassoc_of% hL'₀) fX))).symm)
    (by
      rw [ι₁_mapOverEdge_comp, mapOverVertex_precomp, mapOverVertex_vertexOfMap,
        SSet.ι₀_comp_assoc, hL₀])
  refine ⟨SSet.ι₁ ▷ Δ[1] ≫ C, ?_, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, hC₀, Category.assoc, SSet.ι₁_comp_assoc, Category.assoc]
    rfl
  · rw [SSet.ι₁_comp_assoc, hC₁, SSet.ι₁_comp_assoc]
    rfl
  · rw [Category.assoc, hC, whiskerRight_fst_assoc, SSet.ι₁_comp_assoc, hG₁]
  intro U _ _ i _ a S' hS' S hS g' hg' g hg
  obtain ⟨g₀', Φ', hc', hΦ', hΦ'₀, hΦ'b, rfl⟩ := hg'
  obtain ⟨g₀, Φ, hc, hΦ, hΦ₀, hΦb, rfl⟩ := hg
  rw [hS'.transformation_eq] at hΦ'
  rw [hS.transformation_eq] at hΦ
  rw [hS'.path_eq] at hΦ'b
  rw [hS.path_eq] at hΦb
  obtain ⟨δ, hδ⟩ := hε i a S' hS' S hS g₀' hc' g₀ hc
  let rU := Reduction.toBundle π U ⋙ bundleAlgebras U H
  let fU := Hom.points (localSystemsMap U f)
  have hrU : nerveMap (Reduction.toSmall π U) ≫ nerveMap (bundleAlgebras U H') = nerveMap rU :=
    (HigherCat.nerveMap_comp _ _).symm.trans (congrArg nerveMap (Reduction.toSmall_toAlgebra π U))
  let xU : (nerve (Reduction π U) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (a.1.restrictObj i)
  let xX : (nerve (fieldReductions π X).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm a
  have hf' : fX ≫ restrictPoints BG i = restrictPoints Z i ≫ fU :=
    postcomp_precomp_left (chartDeRhamMap i) f.hom
  -- the edge over the open at the reduction
  have hδ' : lift (SSet.const xU) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ δ.edge.1 =
      lift (SSet.const xX) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ ε.edge.1 ≫ restrictPoints BG i := by
    have h' := congrArg (fun z => lift (SSet.const onePointVertex) (𝟙 _) ≫ z.1) hδ
    refine Eq.trans ?_ (h'.trans ?_)
    · refine (congrArg (· ≫ δ.edge.1) ?_).trans (Category.assoc _ _ _)
      rw [lift_whiskerRight, SSet.const_comp, nerveMap_app_vertex _ rfl]
      rfl
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ restrictPoints BG i) ?_).trans
        (Category.assoc _ _ _))
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ε.edge.1) ?_)
      rw [lift_whiskerRight, SSet.const_comp, nerveMap_app_vertex _ rfl]
      rfl
  let Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems U BG).points :=
    lift (SSet.const xX) (𝟙 Δ[1]) ▷ Δ[1] ≫ C ≫ restrictPoints BG i
  obtain ⟨D, hD, hD₀, hD₁, -, hDQ⟩ := exists_cylinder_of_starts_at (nerveMap rU ▷ Δ[1] ≫ G)
    ((nerveMap (Reduction.toSmall π U) ▷ Δ[1] ≫ Φ') ≫ fU)
    (nerveMap (Reduction.toBundle π U) ▷ Δ[1] ≫ Φ) δ.edge.1 (localSystems U BG).property
    (by
      rw [Category.assoc, Hom.points_proj, Category.assoc, hΦ', ← comp_whiskerRight_assoc, hrU])
    (by
      rw [Category.assoc, hΦ, ← comp_whiskerRight_assoc]
      rfl)
    (by
      rw [δ.edge.2, SSet.ι₀_comp_assoc, hG₀])
    (by
      rw [ι₀_mapOverEdge_comp, mapOverVertex_postcomp, mapOverVertex_precomp, Category.assoc]
      exact (((congrArg (SSet.ι₀ ≫ ·) (Category.assoc _ _ _)).trans
        (SSet.ι₀_comp_assoc _ _)).trans
          (congrArg (nerveMap _ ≫ ·) ((reassoc_of% hΦ'₀) fU))).symm)
    (by
      rw [ι₁_mapOverEdge_comp, mapOverVertex_precomp, SSet.ι₀_comp_assoc, hΦ₀])
    xU Q
    (by
      rw [Category.assoc, Category.assoc, restrictPoints_proj, hC, whiskerRight_fst_assoc,
        lift_whiskerRight_assoc, lift_whiskerRight_assoc, SSet.const_comp, SSet.const_comp,
        nerveMap_app_vertex _ rfl, nerveMap_app_vertex _ rfl]
      rfl)
    (by
      rw [SSet.ι₀_comp_assoc, reassoc_of% hC₀, Category.assoc, hf',
        lift_whiskerRight_assoc, lift_whiskerRight_assoc, SSet.const_comp, SSet.const_comp,
        nerveMap_app_vertex _ rfl, nerveMap_app_vertex _ rfl]
      exact ((reassoc_of% hΦ'b) fU).symm)
    (by
      rw [SSet.ι₁_comp_assoc, reassoc_of% hC₁,
        lift_whiskerRight_assoc, lift_whiskerRight_assoc, SSet.const_comp, SSet.const_comp,
        nerveMap_app_vertex _ rfl, nerveMap_app_vertex _ rfl]
      exact (Eq.trans hΦb (Category.assoc _ _ _)).symm)
    (by
      rw [hδ', ← hCE]
      exact ((reassoc_of% lift_const_comp_whiskerRight xX (SSet.stdSimplex.obj₀Equiv.symm 0))
        (C ≫ restrictPoints BG i)).symm)
  refine ⟨SSet.ι₁ ▷ Δ[1] ≫ D, ?_, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, hD₀, Category.assoc, SSet.ι₁_comp_assoc, Category.assoc]
  · rw [SSet.ι₁_comp_assoc, hD₁, SSet.ι₁_comp_assoc]
  · rw [Category.assoc, hD, whiskerRight_fst_assoc, SSet.ι₁_comp_assoc, hG₁]
    rfl
  · have e := congrArg
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ ·) hDQ
    simp only [Q, reassoc_of% lift_const_comp_whiskerRight] at e
    simp only [Category.assoc]
    exact e

end LanglandsSpectral

end

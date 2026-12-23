import Canon.Lemmas.DerivedGeometry.CotangentSpacePoint
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.PointedLifts
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.OpenFamilies

/-!
# Maps from the bundles on opens to the points of local systems, through a given point

Let a bundle with connection `A` over `K` on a curve have a point of local systems over the
constant simplicial algebra at `K`, joined to its value under a classifying family.  On every open
`U` a map from the bundles on `U` to the points of local systems over constant simplicial algebras
exists that is a weak equivalence on fibres and sends the inverse image of `A` to the restriction
of the point.  For nested opens the restriction of bundles, changed at the inverse image of `A`,
is compatible with these maps up to a homotopy over the base that is constant there.

## Main definitions

* `LanglandsSpectral.PointLift`: the point with its path from a classified value.
* `LanglandsSpectral.IsPointFamily`: the maps on opens.

## Main results

* `LanglandsSpectral.exists_pointLift_of_path`, `LanglandsSpectral.exists_pointLift`
* `LanglandsSpectral.exists_isPointFamily`
* `LanglandsSpectral.IsPointFamily.isWeakEquivalence_fibrePushforward`
* `LanglandsSpectral.IsPointFamily.exists_restriction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [Field k] {U U' X : Over (Spec (CommRingCat.of k))} (BG : Prestack k)

/-- Restriction of the points of local systems to a smaller scheme. -/
abbrev restrictPoints (i : U ⟶ X) :
    (localSystems X BG).points ⟶ (localSystems U BG).points :=
  (mappingFibration.precomp (chartDeRhamMap i) BG.obj).left

/-- Restrictions along composable maps compose. -/
theorem restrictPoints_comp (j : U' ⟶ U) (i : U ⟶ X) :
    restrictPoints BG i ≫ restrictPoints BG j = restrictPoints BG (j ≫ i) := by
  rw [restrictPoints, restrictPoints, restrictPoints, chartDeRhamMap_comp,
    mappingFibration.precomp_comp']
  rfl

/-- Restriction is over animated algebras. -/
theorem restrictPoints_proj (i : U ⟶ X) :
    restrictPoints BG i ≫ (localSystems U BG).proj = (localSystems X BG).proj :=
  Over.w (mappingFibration.precomp (chartDeRhamMap i) BG.obj)

/-- The vertex of the category with one object. -/
abbrev onePointVertex : (nerve OnePoint.{u} : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm (ULiftHom.objUp (ULift.up (Discrete.mk PUnit.unit)))

/-- The image of a vertex of a nerve. -/
theorem nerveMap_app_vertex {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    {c : C} {d : D} (h : F.obj c = d) :
    (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm c) = nerveEquiv.symm d :=
  ComposableArrows.ext₀ h

/-- A degenerate edge of maps over the base, at a point of the source. -/
theorem lift_σ_mapOver {S Y B : SSet.{u}} {p : S ⟶ B} {q : Y ⟶ B} (y : (mapOver p q) _⦋0⦌)
    (x : S _⦋0⦌) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ ((mapOver p q).σ 0 y).1 =
      SSet.const ((mapOverVertex y).app _ x) := by
  change _ ≫ (S ◁ _) ≫ y.1 = _
  rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
  refine (congrArg (· ≫ y.1) (?_ : _ = SSet.const ((x, SSet.stdSimplex.obj₀Equiv.symm 0) :
    (S ⊗ Δ[0] : SSet.{u}) _⦋0⦌))).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
  · exact CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans
      (Eq.symm (by exact SSet.const_comp _ _)))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact congrArg (y.1.app _) (Prod.ext rfl (SSet.const_app_vertex _ x).symm)

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (BG : Prestack k)
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  (hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))

/-- A value of a classified family at a bundle with a path to a point over the constant simplicial
algebra. -/
structure PointLift where
  /-- The comparison of algebras with constant simplicial algebras. -/
  transformation : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k
  /-- It starts at algebras. -/
  transformation_zero : SSet.ι₀ ≫ transformation = animatedAlgebras.ofAlgebraFunctor k
  /-- It ends at constant simplicial algebras. -/
  transformation_one : SSet.ι₁ ≫ transformation =
    nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k
  /-- It is invertible. -/
  invertible : IsInvertibleTransformation transformation
  /-- The value. -/
  value : (FamilySpace X BG (pointAlgebra A)) _⦋0⦌
  /-- Its sections are joined to the torsors. -/
  valueClass : hoVertex ((sectionsAt X BG _ ρX hρX).app _ value) ⟶
    hoVertex (TorsorValues.point ψ ((atObject A).prod (𝟭 _) ⋙ connectionTorsors k H X)
      (rfl : _ = familyValues (pointAlgebra A) (ReductionPoint.forget X)))
  /-- The path. -/
  path : (Δ[1] : SSet.{u + 1}) ⟶ (localSystems X BG).points
  /-- It lies over the comparison. -/
  path_proj : path ≫ (localSystems X BG).proj =
    lift (SSet.const (nerveEquiv.symm A.toBunPoint.algebra)) (𝟙 _) ≫ transformation
  /-- It starts at the value. -/
  path_zero : path.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
    (mapOverVertex value).app _ onePointVertex

variable {A BG ψ hρX}

/-- The point. -/
abbrev PointLift.point (S : PointLift A BG ψ hρX) : (localSystems X BG).points _⦋0⦌ :=
  S.path.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)

/-- The point lies over the constant simplicial algebra. -/
theorem PointLift.proj_point (S : PointLift A BG ψ hρX) :
    (localSystems X BG).proj.app _ S.point = pointVertex A.toBunPoint.algebra := by
  refine (congrArg (fun φ : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k =>
    φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) S.path_proj).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
    animatedAlgebras k => φ.app (op ⦋0⦌) (nerveEquiv.symm A.toBunPoint.algebra))
      S.transformation_one |>.trans (congrArg
        ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)))
  let K : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm A.toBunPoint.algebra
  exact congrArg (S.transformation.app _) (Prod.ext
    (SSet.const_app_vertex K (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
    (SSet.const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) K).symm)

/-- A path from the value of a classifying family at `A` over the comparison of algebras with
constant simplicial algebras gives a point. -/
theorem exists_pointLift_of_path {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver
      (Spec (.of k))))} (hA : P A)
    (f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj)
    (hf : IsClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X) ψ ρX hρX
      (classicalPointsMap X) (propertyTorsors P) f)
    {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (hG : IsInvertibleTransformation G) (h : (Δ[1] : SSet.{u + 1}) ⟶ (localSystems X BG).points)
    (hh : h ≫ (localSystems X BG).proj =
      lift (SSet.const (nerveEquiv.symm A.toBunPoint.algebra)) (𝟙 _) ≫ G)
    (hh₀ : h.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      f.left.app (op ⦋0⦌) (nerveEquiv.symm (⟨A, hA⟩ : P.FullSubcategory))) :
    ∃ S : PointLift A BG ψ hρX, S.path = h := by
  have := animatedAlgebras.quasicategory k
  let F : OnePoint.{u} ⥤ P.FullSubcategory := atObject ⟨A, hA⟩
  have hF : F ⋙ propertyAlgebras P = pointAlgebra A :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
      simp only [Functor.comp_map, Functor.const_obj_map]
      exact ((propertyAlgebras P).map_id _).trans ((id_eq_eqToHom_comp rfl rfl).trans
        (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  let v : (FamilySpace X BG (propertyAlgebras P)) _⦋0⦌ := vertexOfMap f.left (Over.w f)
  obtain ⟨e⟩ := nonempty_edge_of_isClassifyingFamily (r := propertyAlgebras P)
    (q := ReductionPoint.forget X) _ _ _ (propertyTorsors_forget P) ψ hf
  let e' := (e.map (indexValues X BG F hF)).ofEq
    (square_app_vertex (indexFamilies_sectionsAt X BG ρX hρX F hF)
      v).symm
    (Subtype.ext rfl : _ = TorsorValues.point ψ ((atObject A).prod (𝟭 _) ⋙ connectionTorsors k H X)
      (rfl : _ = familyValues (pointAlgebra A) (ReductionPoint.forget X)))
  have hv : (mapOverVertex ((indexFamilies X BG F hF).app _ v)).app _ onePointVertex =
      f.left.app (op ⦋0⦌) (nerveEquiv.symm (⟨A, hA⟩ : P.FullSubcategory)) := by
    rw [mapOverVertex_precomp, mapOverVertex_vertexOfMap]
    exact congrArg (f.left.app _) (ComposableArrows.ext₀ rfl)
  exact ⟨⟨G, hG₀, hG₁, hG, (indexFamilies X BG F hF).app _ v, edgeHom e', h, hh,
    hh₀.trans hv.symm⟩, rfl⟩

/-- **The value of a classifying family at `A` has such a path.** -/
theorem exists_pointLift {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver
      (Spec (.of k))))} (hA : P A)
    (f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj)
    (hf : IsClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X) ψ ρX hρX
      (classicalPointsMap X) (propertyTorsors P) f) :
    ∃ S : PointLift A BG ψ hρX, S.path.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      f.left.app (op ⦋0⦌) (nerveEquiv.symm (⟨A, hA⟩ : P.FullSubcategory)) := by
  obtain ⟨G, hG₀, hG₁, hG⟩ := areNaturallyEquivalent_ofAlgebraFunctor_const k
  let K : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm A.toBunPoint.algebra
  let x := f.left.app (op ⦋0⦌) (nerveEquiv.symm (⟨A, hA⟩ : P.FullSubcategory))
  have hx : (localSystems X BG).proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app _ K :=
    (congrArg (fun φ : (nerve P.FullSubcategory : SSet.{u + 1}) ⟶ animatedAlgebras k =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, hA⟩)) (Over.w f)).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))
  obtain ⟨L, hL, hL₀⟩ := (localSystems X BG).property.exists_homotopy_lift₀
    ((SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ _) ▷ Δ[1] ≫ G) (SSet.const x)
    (by rw [SSet.ι₀_comp_assoc, hG₀, SSet.const_comp, SSet.const_comp, hx])
  let h := lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) (𝟙 _) ≫ L
  have hh₀ : h.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = x := by
    have e₀ := congrArg (fun φ : (Δ[0] : SSet.{u + 1}) ⟶ (localSystems X BG).points =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hL₀
    rw [SSet.const_app_vertex] at e₀
    refine Eq.trans ?_ e₀
    exact congrArg (L.app _) (Prod.ext (SSet.stdSimplex.obj₀Equiv.injective
      (Subsingleton.elim (α := Fin 1) _ _))
        (SSet.const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).symm)
  obtain ⟨S, hS⟩ := exists_pointLift_of_path hA f hf hG₀ hG₁ hG h
    (by rw [Category.assoc, hL, lift_whiskerRight_assoc, SSet.comp_const]) hh₀
  exact ⟨S, hS ▸ hh₀⟩

variable (hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom]

/-- A map to the points of local systems on an open, obtained from one classifying the bundles
with the restricted value, along a lift of the comparison through the restricted path. -/
def IsPointFamily (S : PointLift A BG ψ hρX) (i : U ⟶ X) [IsOpenImmersion i.left]
    (g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
      (localSystems U BG).points) : Prop :=
  ∃ (g₀ : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌)
    (Φ : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (localSystems U BG).points),
    IsChartFamily A i BG ψ ρX hρX S.value S.valueClass
        (openTransport hρX hρXc i) (openTransport_hom hρX hρXc i) g₀ ∧
      Φ ≫ (localSystems U BG).proj = nerveMap (bundleAlgebras U H) ▷ Δ[1] ≫ S.transformation ∧
      SSet.ι₀ ≫ Φ = mapOverVertex g₀ ∧
      lift (SSet.const (nerveEquiv.symm (LocalSystemPoint.restrictObj i A))) (𝟙 _) ≫ Φ =
        S.path ≫ restrictPoints BG i ∧
      SSet.ι₁ ≫ Φ = g

variable (S : PointLift A BG ψ hρX) (i : U ⟶ X) [IsOpenImmersion i.left]

/-- **The maps exist.** -/
theorem exists_isPointFamily : ∃ g, IsPointFamily hρXc S i g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g₀, hg₀⟩ := exists_isChartFamily (A := A) (i := i) (BG := BG) (ψ := ψ) (σ := S.value)
    (cX := S.valueClass) (hρ := openTransport_hom hρX hρXc i)
    (openTransport_chartDeRhamMap hρX hρXc i)
    (constTriple_openTransport hρX hρXc i)
  let r := bundleAlgebras U H
  let b : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (LocalSystemPoint.restrictObj i A)
  obtain ⟨Φ, hΦ, hΦ₀, hΦb⟩ := exists_pointed_lift (localSystems U BG).property
    (nerveMap r ▷ Δ[1] ≫ S.transformation) b (mapOverVertex g₀)
    (by
      rw [SSet.ι₀_comp_assoc, S.transformation_zero]
      exact Over.w (familyHom g₀))
    (S.path ≫ restrictPoints BG i)
    (by
      rw [Category.assoc, restrictPoints_proj, S.path_proj, lift_whiskerRight_assoc,
        SSet.const_comp, nerveMap_app_vertex r rfl]
      rfl)
    (by
      refine (congrArg ((restrictPoints BG i).app _) S.path_zero).trans ?_
      have h := congrArg (fun x => (mapOverVertex x).app (op ⦋0⦌) onePointVertex) hg₀.1
      rw [mapOverVertex_precomp] at h
      exact ((congrArg (fun φ : (nerve OnePoint.{u} : SSet.{u + 1}) ⟶ (localSystems U BG).points =>
        φ.app (op ⦋0⦌) onePointVertex) (mapOverVertex_postcomp _ _ S.value)).symm.trans
          h.symm).trans (congrArg ((mapOverVertex g₀).app _) (ComposableArrows.ext₀ rfl)))
  exact ⟨SSet.ι₁ ≫ Φ, g₀, Φ, hg₀, hΦ, hΦ₀, hΦb, rfl⟩

variable {hρXc S i} {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) :
    SSet.{u + 1}) ⟶ (localSystems U BG).points} (hg : IsPointFamily hρXc S i g)

include hg in
/-- It lies over constant simplicial algebras. -/
theorem IsPointFamily.proj :
    g ≫ (localSystems U BG).proj = nerveMap (bundleAlgebras U H ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  obtain ⟨g₀, Φ, -, hΦ, -, -, rfl⟩ := hg
  rw [Category.assoc, hΦ, SSet.ι₁_comp_assoc, S.transformation_one]
  rfl

include hg in
/-- It takes the inverse image of `A` to the restriction of the point. -/
theorem IsPointFamily.app_point :
    g.app (op ⦋0⦌) (nerveEquiv.symm (LocalSystemPoint.restrictObj i A)) =
      (restrictPoints BG i).app _ S.point := by
  obtain ⟨g₀, Φ, -, -, -, hΦb, rfl⟩ := hg
  refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u + 1}) ⟶ (localSystems U BG).points =>
    φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) hΦb)
  let b : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (LocalSystemPoint.restrictObj i A)
  exact congrArg (Φ.app _) (Prod.ext
    (SSet.const_app_vertex b (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).symm
    (SSet.const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) b))

include hg in
/-- **It is a weak equivalence on fibres.** -/
theorem IsPointFamily.isWeakEquivalence_fibrePushforward
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
      (P := Over.mk (nerveMap (bundleAlgebras U H))) (F := (localSystems U BG).obj)
      (w := nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k) g hg.proj rfl (a := c)) := by
  have := animatedAlgebras.quasicategory k
  have hgproj := hg.proj
  obtain ⟨g₀, Φ, ⟨-, d, -⟩, hΦ, hΦ₀, -, rfl⟩ := hg
  exact isWeakEquivalence_fibrePushforward_end (W := Over.mk (nerveMap (bundleAlgebras U H)))
    (F := (localSystems U BG).obj) (localSystems U BG).property S.transformation S.invertible Φ hΦ
    S.transformation_zero S.transformation_one hΦ₀ rfl (Over.w (familyHom g₀)) hgproj c
    (isWeakEquivalence_fibrePushforward_of_class hψ (constTriple_openTransport hρX hρXc i) g₀ d c)

variable {U' : Over (Spec (CommRingCat.of k))} [IsSeparated U'.hom]
  [SmoothOfRelativeDimension 1 U'.hom] (j : U' ⟶ U) [IsOpenImmersion (j ≫ i).left]
  {g' : (nerve (LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U' BG).points} (hg' : IsPointFamily hρXc S (j ≫ i) g')

include hg hg' in
/-- **The maps on nested opens are compatible**: once restriction is changed at the inverse image
of `A`, they commute up to a homotopy over the base that is constant there. -/
theorem IsPointFamily.exists_restriction :
    ∃ (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
        LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
      (θ : LocalSystemPoint.restrict U' U j _ ≅ L)
      (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj (j ≫ i) A),
      L ⋙ bundleAlgebras U' H = bundleAlgebras U H ∧
      θ.hom.app (LocalSystemPoint.restrictObj i A) =
        (restrictTransIso j i A).hom ≫ eqToHom hL.symm ∧
      (∀ c, ∃ h, (bundleAlgebras U' H).map (θ.hom.app c) = eqToHom h) ∧
      ∃ Hh : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) :
          SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems U' BG).points,
        SSet.ι₀ ≫ Hh = g ≫ restrictPoints BG j ∧ SSet.ι₁ ≫ Hh = nerveMap L ≫ g' ∧
        Hh ≫ (localSystems U' BG).proj = fst _ _ ≫
          nerveMap (bundleAlgebras U H ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
            animatedAlgebras.ofSimplicialAlgebraFunctor k ∧
        lift (SSet.const (nerveEquiv.symm (LocalSystemPoint.restrictObj i A)))
            (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Hh =
          SSet.const ((restrictPoints BG (j ≫ i)).app _ S.point) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g₀, Φ, hc, hΦ, hΦ₀, hΦb, rfl⟩ := hg
  obtain ⟨g₀', Φ', hc', hΦ', hΦ₀', hΦb', rfl⟩ := hg'
  obtain ⟨L, θ, hL, hr, hθ, hover, e, he⟩ := exists_restriction_chartFamily (A := A) (i := i)
    (BG := BG) (ψ := ψ) (σ := S.value) (cX := S.valueClass)
    (openTransport_chartDeRhamMap hρX hρXc i) j
    (openTransport_comp hρX hρXc i j) (openTransport_chartDeRhamMap hρX hρXc (j ≫ i))
    (constTriple_openTransport hρX hρXc (j ≫ i)) hc hc'
  refine ⟨L, θ, hL, hr, hθ, hover, ?_⟩
  let r := bundleAlgebras U H
  let b : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (LocalSystemPoint.restrictObj i A)
  let h := S.path ≫ restrictPoints BG (j ≫ i)
  have hbase : nerveMap L ▷ (Δ[1] : SSet.{u + 1}) ≫ nerveMap (bundleAlgebras U' H) ▷ Δ[1] =
      nerveMap r ▷ Δ[1] := by
    rw [← comp_whiskerRight]
    exact congrArg (fun E => nerveMap E ▷ (Δ[1] : SSet.{u + 1})) hr
  have hb : (nerveMap L).app (op ⦋0⦌) b =
      nerveEquiv.symm (LocalSystemPoint.restrictObj (j ≫ i) A) := nerveMap_app_vertex L hL
  obtain ⟨E', hE', hE'₀, hE'₁, hE'b⟩ := exists_pointed_homotopy (localSystems U' BG).property
    (nerveMap r ▷ Δ[1] ≫ S.transformation) b h (Φ ≫ restrictPoints BG j)
    (nerveMap L ▷ Δ[1] ≫ Φ') e.edge.1
    (by rw [Category.assoc, restrictPoints_proj, hΦ])
    (by rw [Category.assoc, hΦ', reassoc_of% hbase])
    (by rw [reassoc_of% hΦb, restrictPoints_comp])
    (by rw [lift_whiskerRight_assoc, SSet.const_comp, hb, hΦb'])
    (by
      rw [SSet.ι₀_comp_assoc, S.transformation_zero]
      exact e.edge.2)
    (by
      exact (ι₀_mapOverEdge_comp e).trans ((mapOverVertex_postcomp _ _ g₀).trans
        ((congrArg (· ≫ restrictPoints BG j) hΦ₀.symm).trans (Category.assoc _ _ _))))
    (by
      rw [ι₁_mapOverEdge_comp, mapOverVertex_precomp, SSet.ι₀_comp_assoc, hΦ₀'])
    (by
      have h' := congrArg (fun x => lift (SSet.const onePointVertex) (𝟙 _) ≫ x.1) he
      rw [lift_σ_mapOver] at h'
      refine Eq.trans ?_ (h'.trans ?_)
      · refine (congrArg (· ≫ e.edge.1) ?_).trans (Category.assoc _ _ _)
        rw [lift_whiskerRight, SSet.const_comp, nerveMap_app_vertex _ rfl]
        rfl
      · exact congrArg SSet.const ((congrArg (fun φ : (nerve OnePoint.{u} : SSet.{u + 1}) ⟶
          (localSystems U' BG).points => φ.app (op ⦋0⦌) onePointVertex)
            (mapOverVertex_postcomp _ _ S.value)).trans
              (congrArg ((restrictPoints BG (j ≫ i)).app _) S.path_zero).symm))
  refine ⟨E', ?_, ?_, ?_, hE'b⟩
  · rw [hE'₀, Category.assoc]
  · rw [hE'₁, SSet.ι₁_comp_assoc]
  · rw [hE', SSet.ι₁_comp_assoc, S.transformation_one]
    rfl

end LanglandsSpectral

end

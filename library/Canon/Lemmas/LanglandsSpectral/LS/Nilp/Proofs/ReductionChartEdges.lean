import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InductionClasses
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.PushedFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldBundlePoints

/-!
# Edges between the families of reductions and of their bundles, on the curve and on opens

The image of the family of the reductions and the family of the bundles are joined by one edge;
on every open the images of the families through uniform lifts are joined by edges that restrict
at each reduction to that edge.

## Main results

* `LanglandsSpectral.exists_chartEdges`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
open InfinityCat.mappingFibration LanglandsStatement DerivedGeometry.Prestack RightComodule
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace LanglandsSpectral

/-- A composition with maps over the base moves past a precomposition and past another
composition that commutes with it. -/
theorem postcomp_precomp_postcomp_app {T S S' A A' B B' : SSet.{u}} {p : S ⟶ T} {p' : S' ⟶ T}
    {qA : A ⟶ T} {qA' : A' ⟶ T} {qB : B ⟶ T} {qB' : B' ⟶ T} (j : S' ⟶ S) (hj : j ≫ p = p')
    (f : A ⟶ A') (hf : f ≫ qA' = qA) (g' : A' ⟶ B') (hg' : g' ≫ qB' = qA') (g : A ⟶ B)
    (hg : g ≫ qB = qA) (f' : B ⟶ B') (hf' : f' ≫ qB' = qB) (h : f ≫ g' = g ≫ f') {n}
    (v : (mapOver p qA).obj n) :
    (mapOver.postcomp p' g' hg').app n
        ((mapOver.precomp j hj qA').app n ((mapOver.postcomp p f hf).app n v)) =
      (mapOver.postcomp p' f' hf').app n
        ((mapOver.postcomp p' g hg).app n ((mapOver.precomp j hj qA).app n v)) := by
  refine Subtype.ext ?_
  show ((j ▷ _) ≫ v.1 ≫ f) ≫ g' = (((j ▷ _) ≫ v.1) ≫ g) ≫ f'
  simp only [Category.assoc, h]

/-- Compositions with maps of the target and restrictions along maps of the source commute. -/
theorem mappingFibration_precomp_postcomp {S : SSet.{u}} {N N' W W' : Over S} (g : N' ⟶ N)
    (f : W ⟶ W') :
    mappingFibration.postcomp N f ≫ mappingFibration.precomp g W' =
      mappingFibration.precomp g W ≫ mappingFibration.postcomp N' f :=
  Over.OverMorphism.ext <| NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg (MappingSimplex.mk _) (Category.assoc _ _ _).symm

/-- A product of functors on nerves is a composite of products with identities. -/
theorem nerveMap_id_prod_comp_prod_id {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
    [Category.{u} D] [Category.{u} D'] (G : C' ⥤ C) (J : D' ⥤ D) :
    nerveMap ((𝟭 C').prod J) ≫ nerveMap (G.prod (𝟭 D)) = nerveMap (G.prod J) :=
  rfl

/-- Images of points of torsors under a map of prestacks are points for the composite map. -/
theorem pushValues_point {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {K : Type (u + 1)} [Category.{u} K] {D : K ⥤ CommAlgCat.{u} k} {Z BG : Prestack k}
    (φ : Z.obj ⟶ BG.obj) (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj)
    (G : K ⥤ LocallyTrivialTorsor k H) (h : G ⋙ LocallyTrivialTorsor.forget k H = D) :
    (pushValues D φ).app _ (TorsorValues.point ψ G h) = TorsorValues.point (ψ ≫ φ) G h :=
  Subtype.ext rfl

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

variable (π X) in
/-- The bundle of a reduction over a field, among all bundles. -/
abbrev bundleInclusion :
    (fieldReductions π X).FullSubcategory ⥤ (allBundles X H).FullSubcategory :=
  reductionBundle π X ⋙ fieldBundlesInclusion

variable (π X) in
/-- The smaller bundle of a reduction over a field, among all bundles. -/
abbrev smallInclusion :
    (fieldReductions π X).FullSubcategory ⥤ (allBundles X H').FullSubcategory :=
  reductionSmall π X ⋙ fieldBundlesInclusion

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] in
/-- The field under a smaller bundle among all bundles. -/
theorem smallInclusion_algebras :
    (reductionSmall π X ⋙ fieldBundlesInclusion) ⋙ propertyAlgebras (allBundles X H') =
      reductionAlgebras π X :=
  reductionSmall_algebras π X

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] in
/-- The field under a bundle among all bundles. -/
theorem bundleInclusion_algebras :
    (reductionBundle π X ⋙ fieldBundlesInclusion) ⋙ propertyAlgebras (allBundles X H) =
      reductionAlgebras π X :=
  rfl

/-- An equation between the image of an edge and classes moves along a square to the edge with
prescribed ends. -/
theorem map_edgeHom_ofEq_comp_of_square {M S M' S' : SSet.{u}} {Φ : M ⟶ S} {Φ' : M' ⟶ S'}
    {P : M ⟶ M'} {Q : S ⟶ S'} (sq : P ≫ Φ' = Φ ≫ Q) {x y : M _⦋0⦌} (ε : SSet.Edge x y)
    {t : S _⦋0⦌} (a : hoVertex (Φ.app _ x) ⟶ hoVertex t) (b : hoVertex (Φ.app _ y) ⟶ hoVertex t)
    (h : (hoMap Φ).map (edgeHom ε) ≫ b = a) {t' : S' _⦋0⦌} (ht : Q.app _ t = t')
    {x' y' : M' _⦋0⦌} (ex : P.app _ x = x') (ey : P.app _ y = y')
    (a' : hoVertex (Φ'.app _ x') ⟶ hoVertex t') (b' : hoVertex (Φ'.app _ y') ⟶ hoVertex t')
    (ha : HEq a' ((hoMap Q).map a)) (hb : HEq b' ((hoMap Q).map b)) :
    (hoMap Φ').map (edgeHom ((ε.map P).ofEq ex ey)) ≫ b' = a' := by
  subst ex ey
  exact map_edgeHom_comp_of_square sq ε a b h ht a' b' ha hb

/-- An object followed by a functor is its value. -/
theorem atObject_comp {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) {c : C}
    {d : D} (h : F.obj c = d) : atObject c ⋙ F = atObject d := by
  subst h
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] in
/-- The reduction as a family over the point. -/
theorem atObject_reductionAlgebras (a : (fieldReductions π X).FullSubcategory) :
    atObject a ⋙ reductionAlgebras π X = pointAlgebra a.1.bundle :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((reductionAlgebras π X).map_id a).trans ((id_eq_eqToHom_comp rfl rfl).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm))

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] in
/-- The restricted reduction as a family over the point. -/
theorem atObject_restrictObj_algebras {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
    [SmoothOfRelativeDimension 1 U.hom]
    (i : U ⟶ X) (a : Reduction π X) :
    atObject (a.restrictObj i) ⋙ Reduction.toBundle π U ⋙ bundleAlgebras U H =
      pointAlgebra a.bundle :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Reduction.toBundle π U ⋙ bundleAlgebras U H).map_id _).trans
      ((id_eq_eqToHom_comp rfl rfl).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))

variable {f : Z ⟶ BG}
  {K₁ : (ClassicalPrestack.torsors k H').animatedPoints.left ⊗ Δ[1] ⟶ BG.obj.left}
  (hK₀ : SSet.ι₀ ≫ K₁ = (ψ' ≫ f.hom).left)
  (hK₁ : SSet.ι₁ ≫ K₁ =
    (ClassicalPrestack.animatedPointsMap (inducedTorsors π hμ) ≫ ψ).left)
  (hK : K₁ ≫ BG.obj.hom = fst _ _ ≫ (ClassicalPrestack.torsors k H').animatedPoints.hom)

/-- The torsors of the bundles of reductions over fields. -/
abbrev fieldBundleTorsors :
    (fieldReductions π X).FullSubcategory × ReductionPoint X ⥤ LocallyTrivialTorsor k H :=
  (bundleInclusion π X).prod (𝟭 _) ⋙ propertyTorsors (allBundles X H)

/-- The torsors of the smaller bundles of reductions over fields. -/
abbrev fieldSmallTorsors :
    (fieldReductions π X).FullSubcategory × ReductionPoint X ⥤ LocallyTrivialTorsor k H' :=
  (smallInclusion π X).prod (𝟭 _) ⋙ propertyTorsors (allBundles X H')

/-- The torsors of reductions over fields map to the induced ones. -/
abbrev fieldToInduced : fieldBundleTorsors (π := π) (X := X) ⟶
    fieldSmallTorsors (π := π) (X := X) ⋙ inducedFunctor π hμ :=
  Functor.whiskerLeft ((fieldReductions π X).ι.prod (𝟭 (ReductionPoint X)))
    (Reduction.toInduced hμ)

omit [Algebra.FiniteType k H] [Algebra.Smooth k H] in
/-- The torsors of smaller bundles lie over the values. -/
theorem fieldSmallTorsors_forget :
    fieldSmallTorsors (π := π) (X := X) ⋙ LocallyTrivialTorsor.forget k H' =
      familyValues (reductionAlgebras π X) (ReductionPoint.forget X) :=
  congrArg (fun F => F.prod (ReductionPoint.forget X) ⋙
    MonoidalCategory.tensor (CommAlgCat.{u} k)) smallInclusion_algebras

/-- The torsors of reductions map over the identity to the induced ones. -/
theorem isOverId_fieldToInduced :
    TorsorValues.IsOverId (D := familyValues (reductionAlgebras π X) (ReductionPoint.forget X))
      (G₁ := fieldSmallTorsors (π := π) (X := X) ⋙ inducedFunctor π hμ)
      rfl (fieldSmallTorsors_forget (π := π) (X := X)) (fieldToInduced (π := π) (X := X) hμ) :=
  fun _ => rfl

/-- The relation that determines the edge between the families of reductions and bundles. -/
def IsInductionEdge (cls : FamilyClass ψ hρX fam) (cls' : FamilyClass ψ' hρX fam')
    (ε : SSet.Edge
      ((pushFamilies X f (reductionAlgebras π X)).app _
        ((indexFamilies X Z (smallInclusion π X) smallInclusion_algebras).app _
          (classifiedValue fam')))
      ((indexFamilies X BG (bundleInclusion π X) bundleInclusion_algebras).app _
        (classifiedValue fam))) : Prop :=
  ∀ (a : hoVertex ((sectionsAt X BG (reductionAlgebras π X) ρX hρX).app _
        ((pushFamilies X f (reductionAlgebras π X)).app _
          ((indexFamilies X Z (smallInclusion π X) smallInclusion_algebras).app _
            (classifiedValue fam')))) ⟶
      hoVertex (TorsorValues.point (ψ' ≫ f.hom) (fieldSmallTorsors (π := π) (X := X))
        (fieldSmallTorsors_forget (π := π) (X := X))))
    (b : hoVertex ((sectionsAt X BG (reductionAlgebras π X) ρX hρX).app _
        ((indexFamilies X BG (bundleInclusion π X) bundleInclusion_algebras).app _
          (classifiedValue fam))) ⟶
      hoVertex (TorsorValues.point ψ (fieldBundleTorsors (π := π) (X := X)) rfl)),
    HEq a ((hoMap (indexValues X Z (smallInclusion π X) smallInclusion_algebras ≫
      pushSectionValues X f (reductionAlgebras π X))).map cls') →
    HEq b ((hoMap (indexValues X BG (bundleInclusion π X)
      bundleInclusion_algebras)).map cls) →
    (hoMap (sectionsAt X BG (reductionAlgebras π X) ρX hρX)).map (edgeHom ε) ≫ b =
      a ≫ inductionClass hμ hK₀ hK₁ hK (fieldBundleTorsors (π := π) (X := X))
        (fieldSmallTorsors (π := π) (X := X)) (isOverId_fieldToInduced (π := π) (X := X) hμ)

include hρXc in
/-- **The edge exists.** -/
theorem exists_isInductionEdge (cls : FamilyClass ψ hρX fam) (cls' : FamilyClass ψ' hρX fam') :
    ∃ ε, IsInductionEdge (π := π) hμ hK₀ hK₁ hK cls cls' ε := by
  have := animatedAlgebras.quasicategory k
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  let r := reductionAlgebras π X
  let v' := (indexFamilies X Z (smallInclusion π X) smallInclusion_algebras).app _
    (classifiedValue fam')
  have sa : (sectionsAt X BG r ρX hρX).app _ ((pushFamilies X f r).app _ v') =
      (indexValues X Z (smallInclusion π X) smallInclusion_algebras ≫
        pushSectionValues X f r).app _
          ((sectionsAt X Z _ ρX hρX).app _ (classifiedValue fam')) :=
    (square_app_vertex (pushFamilies_sectionsAt X f r ρX hρX) v').trans
      (congrArg ((pushSectionValues X f r).app _) (square_app_vertex
        (indexFamilies_sectionsAt X Z ρX hρX (smallInclusion π X) smallInclusion_algebras)
        (classifiedValue fam')))
  have ta : TorsorValues.point (ψ' ≫ f.hom) (fieldSmallTorsors (π := π) (X := X))
      (fieldSmallTorsors_forget (π := π) (X := X)) =
      (indexValues X Z (smallInclusion π X) smallInclusion_algebras ≫
        pushSectionValues X f r).app _ (TorsorValues.point ψ'
          (propertyTorsors (allBundles X H')) (propertyTorsors_forget _)) :=
    Subtype.ext rfl
  have sb := square_app_vertex
    (indexFamilies_sectionsAt X BG ρX hρX (bundleInclusion π X)
        bundleInclusion_algebras)
    (classifiedValue fam)
  have tb : TorsorValues.point ψ (fieldBundleTorsors (π := π) (X := X)) rfl =
      (indexValues X BG (bundleInclusion π X)
        bundleInclusion_algebras).app _ (TorsorValues.point ψ
        (propertyTorsors (allBundles X H)) (propertyTorsors_forget _)) :=
    Subtype.ext rfl
  let W := indexValues X Z (smallInclusion π X) smallInclusion_algebras ≫
    pushSectionValues X f r
  have sa' : hoVertex ((sectionsAt X BG r ρX hρX).app _ ((pushFamilies X f r).app _ v')) =
      (hoMap W).obj (hoVertex ((sectionsAt X Z _ ρX hρX).app _ (classifiedValue fam'))) :=
    congrArg hoVertex sa
  have ta' : hoVertex (TorsorValues.point (ψ' ≫ f.hom) (fieldSmallTorsors (π := π) (X := X))
      (fieldSmallTorsors_forget (π := π) (X := X))) =
      (hoMap W).obj (hoVertex (TorsorValues.point ψ'
        (propertyTorsors (allBundles X H')) (propertyTorsors_forget _))) :=
    congrArg hoVertex ta
  obtain ⟨a, ha⟩ := exists_heq_hom sa' ta' ((hoMap W).map cls')
  obtain ⟨b, hb⟩ := exists_heq_hom (congrArg hoVertex sb) (congrArg hoVertex tb)
    ((hoMap (indexValues X BG (bundleInclusion π X)
        bundleInclusion_algebras)).map cls)
  obtain ⟨ε, hε⟩ := exists_edge_map_comp_eq (isWeakEquivalence_sectionsAt BG r ρX hρX hρXc)
    (x := (pushFamilies X f r).app _ v')
    (y := (indexFamilies X BG (bundleInclusion π X)
        bundleInclusion_algebras).app _ (classifiedValue fam))
    (a ≫ inductionClass hμ hK₀ hK₁ hK (fieldBundleTorsors (π := π) (X := X))
      (fieldSmallTorsors (π := π) (X := X)) (isOverId_fieldToInduced (π := π) (X := X) hμ)) b
  refine ⟨ε, fun a₁ b₁ ha₁ hb₁ => ?_⟩
  obtain rfl : a₁ = a := eq_of_heq (ha₁.trans ha.symm)
  obtain rfl : b₁ = b := eq_of_heq (hb₁.trans hb.symm)
  exact hε

variable {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] (i : U ⟶ X)

/-- The classical points of the open at a reduction over a field, as points of the curve. -/
abbrev reductionPoints (a : (fieldReductions π X).FullSubcategory) :
    OnePoint.{u} × ReductionPoint U ⥤ (fieldReductions π X).FullSubcategory × ReductionPoint X :=
  (atObject a).prod (ReductionPoint.map i)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- They lie over the values. -/
theorem reductionPoints_values (a : (fieldReductions π X).FullSubcategory) :
    reductionPoints i a ⋙ familyValues (reductionAlgebras π X) (ReductionPoint.forget X) =
      familyValues (pointAlgebra a.1.bundle) (ReductionPoint.forget U) :=
  congrArg (fun E : OnePoint.{u} ⥤ CommAlgCat.{u} k => familyValues E (ReductionPoint.forget U))
    (atObject_reductionAlgebras a)

omit [Algebra.FiniteType k H'] [Algebra.Smooth k H] [IsSeparated U.hom]
    [SmoothOfRelativeDimension 1 U.hom] in
/-- The torsors of a reduction at the points of the open are images. -/
theorem reductionPoints_bundleTorsors (a : (fieldReductions π X).FullSubcategory) :
    reductionPoints i a ⋙ fieldBundleTorsors (π := π) (X := X) = imageTorsors a.1.bundle i :=
  rfl

omit [Algebra.FiniteType k H] [Algebra.Smooth k H] [IsSeparated U.hom]
    [SmoothOfRelativeDimension 1 U.hom] in
/-- So are those of the smaller bundle. -/
theorem reductionPoints_smallTorsors (a : (fieldReductions π X).FullSubcategory) :
    reductionPoints i a ⋙ fieldSmallTorsors (π := π) (X := X) = imageTorsors a.1.small i :=
  rfl

/-- The map to the induced torsors at the points of the open. -/
abbrev imageToInduced (a : (fieldReductions π X).FullSubcategory) :
    imageTorsors a.1.bundle i ⟶ imageTorsors a.1.small i ⋙ inducedFunctor π hμ :=
  Functor.whiskerLeft (reductionPoints i a) (fieldToInduced (π := π) (X := X) hμ)

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- It is over the identity. -/
theorem isOverId_imageToInduced (a : (fieldReductions π X).FullSubcategory) :
    TorsorValues.IsOverId (D := familyValues (pointAlgebra a.1.bundle) (ReductionPoint.forget U))
      (G₁ := imageTorsors a.1.small i ⋙ inducedFunctor π hμ) (imageTorsors_forget a.1.bundle i)
      (imageTorsors_forget a.1.small i) (imageToInduced hμ i a) :=
  fun _ => rfl

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- **The relation of the edge at a reduction, restricted to the open.** -/
theorem map_isInductionEdge [IsOpenImmersion i.left] {cls : FamilyClass ψ hρX fam}
    {cls' : FamilyClass ψ' hρX fam'} {ε}
    (hε : IsInductionEdge (π := π) hμ hK₀ hK₁ hK cls cls' ε)
    (a : (fieldReductions π X).FullSubcategory)
    {S' : PointLift ((smallInclusion π X).obj a).1 Z ψ' hρX}
    (hS' : IsUniformLift G L' cls' ((smallInclusion π X).obj a) S')
    {S : PointLift ((bundleInclusion π X).obj a).1 BG ψ hρX}
    (hS : IsUniformLift G L cls ((bundleInclusion π X).obj a) S) :
    ∃ εi : SSet.Edge
        ((pushFamilies U f (pointAlgebra a.1.bundle)).app _
          ((restrictFamilies Z (pointAlgebra a.1.bundle) i).app _ S'.value))
        ((restrictFamilies BG (pointAlgebra a.1.bundle) i).app _ S.value),
      εi.edge = (restrictFamilies BG (pointAlgebra a.1.bundle) i).app _
          ((indexFamilies X BG (atObject a) (atObject_reductionAlgebras a)).app _ ε.edge) ∧
      ∀ (p : hoVertex ((sectionsAt U BG (pointAlgebra a.1.bundle) (openTransport hρX hρXc i)
            (openTransport_hom hρX hρXc i)).app _
            ((pushFamilies U f (pointAlgebra a.1.bundle)).app _
              ((restrictFamilies Z (pointAlgebra a.1.bundle) i).app _ S'.value))) ⟶
          hoVertex (TorsorValues.point (ψ' ≫ f.hom) (imageTorsors a.1.small i)
            (imageTorsors_forget a.1.small i)))
        (b : hoVertex ((sectionsAt U BG (pointAlgebra a.1.bundle) (openTransport hρX hρXc i)
            (openTransport_hom hρX hρXc i)).app _
              ((restrictFamilies BG (pointAlgebra a.1.bundle) i).app _ S.value)) ⟶
          hoVertex (TorsorValues.point ψ (imageTorsors a.1.bundle i)
            (imageTorsors_forget a.1.bundle i))),
        HEq p ((hoMap (restrictValues Z (pointAlgebra a.1.bundle) i ≫
          pushSectionValues U f (pointAlgebra a.1.bundle))).map S'.valueClass) →
        HEq b ((hoMap (restrictValues BG (pointAlgebra a.1.bundle) i)).map S.valueClass) →
        (hoMap (sectionsAt U BG (pointAlgebra a.1.bundle) (openTransport hρX hρXc i)
            (openTransport_hom hρX hρXc i))).map (edgeHom εi) ≫ b =
          p ≫ inductionClass hμ hK₀ hK₁ hK (imageTorsors a.1.bundle i)
            (imageTorsors a.1.small i)
        (h' := imageTorsors_forget a.1.small i) (isOverId_imageToInduced hμ i a) := by
  have := animatedAlgebras.quasicategory k
  let rpt := pointAlgebra a.1.bundle
  let rX := reductionAlgebras π X
  let ha := atObject_reductionAlgebras (π := π) a
  let A' := (smallInclusion π X).obj a
  let A := (bundleInclusion π X).obj a
  have hA' : atObject a ⋙ (smallInclusion π X) = atObject A' :=
    atObject_comp _ rfl
  have hA : atObject a ⋙ (bundleInclusion π X) = atObject A :=
    atObject_comp _ rfl
  let P := indexFamilies X BG (atObject a) ha ≫ restrictFamilies BG rpt i
  let Q := indexValues X BG (atObject a) ha ≫ restrictValues BG rpt i
  let ρU := openTransport hρX hρXc i
  let hρU := openTransport_hom hρX hρXc i
  have sq : P ≫ sectionsAt U BG rpt ρU hρU = sectionsAt X BG rX ρX hρX ≫ Q := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictFamilies_sectionsAt BG rpt ρX
      hρX i (openTransport_chartDeRhamMap hρX hρXc i))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ restrictValues BG rpt i)
      (indexFamilies_sectionsAt X BG ρX hρX (atObject a) ha)).trans (Category.assoc _ _ _))
  let fX' := (indexFamilies X Z (smallInclusion π X) smallInclusion_algebras).app _
    (classifiedValue fam')
  let fX := (indexFamilies X BG (bundleInclusion π X)
        bundleInclusion_algebras).app _ (classifiedValue fam)
  have hS'v : S'.value = (indexFamilies X Z (atObject a) ha).app _ fX' :=
    hS'.value_eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (indexFamilies_indexFamilies (U := X) Z _ (smallInclusion π X) smallInclusion_algebras
        (atObject a) ha (atObject A') (atObject_propertyAlgebras A') hA') _)
          (classifiedValue fam')).symm
  have hSv : S.value = (indexFamilies X BG (atObject a) ha).app _ fX :=
    hS.value_eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (indexFamilies_indexFamilies (U := X) BG _ (bundleInclusion π X)
        bundleInclusion_algebras
        (atObject a) ha (atObject A) (atObject_propertyAlgebras A) hA) _)
          (classifiedValue fam)).symm
  have e₀ : P.app _ ((pushFamilies X f rX).app _ fX') =
      (pushFamilies U f rpt).app _ ((restrictFamilies Z rpt i).app _ S'.value) :=
    (postcomp_precomp_postcomp_app (nerveMap (atObject a))
      (TorsorValues.nerveMap_index_comp (atObject a) ha) (Hom.points (localSystemsMap X f))
      (Over.w (localSystemsMap X f).hom)
      (mappingFibration.precomp (chartDeRhamMap i) BG.obj).left
      (Over.w (mappingFibration.precomp (chartDeRhamMap i) BG.obj))
      (mappingFibration.precomp (chartDeRhamMap i) Z.obj).left
      (Over.w (mappingFibration.precomp (chartDeRhamMap i) Z.obj))
      (Hom.points (localSystemsMap U f)) (Over.w (localSystemsMap U f).hom)
      (congrArg CommaMorphism.left (mappingFibration_precomp_postcomp (chartDeRhamMap i) f.hom))
      fX').trans (congrArg (fun v => (pushFamilies U f rpt).app _
        ((restrictFamilies Z rpt i).app _ v)) hS'v.symm)
  have e₁ : P.app _ fX = (restrictFamilies BG rpt i).app _ S.value := by
    rw [hSv]
    rfl
  refine ⟨(ε.map P).ofEq e₀ e₁, rfl, fun p b hp hb => ?_⟩
  let Wx := indexValues X Z (smallInclusion π X) smallInclusion_algebras ≫
    pushSectionValues X f rX
  have sa : hoVertex ((sectionsAt X BG rX ρX hρX).app _ ((pushFamilies X f rX).app _ fX')) =
      (hoMap Wx).obj (hoVertex ((sectionsAt X Z _ ρX hρX).app _ (classifiedValue fam'))) :=
    congrArg hoVertex ((square_app_vertex (pushFamilies_sectionsAt X f rX ρX hρX) fX').trans
      (congrArg ((pushSectionValues X f rX).app _) (square_app_vertex
        (indexFamilies_sectionsAt X Z ρX hρX (smallInclusion π X) smallInclusion_algebras)
        (classifiedValue fam'))))
  have ta : hoVertex (TorsorValues.point (ψ' ≫ f.hom) (fieldSmallTorsors (π := π) (X := X))
      (fieldSmallTorsors_forget (π := π) (X := X))) =
      (hoMap Wx).obj (hoVertex (TorsorValues.point ψ'
        (propertyTorsors (allBundles X H')) (propertyTorsors_forget _))) :=
    congrArg hoVertex (Subtype.ext rfl)
  obtain ⟨aX, haX⟩ := exists_heq_hom sa ta ((hoMap Wx).map cls')
  let Wb := indexValues X BG (bundleInclusion π X)
        bundleInclusion_algebras
  have sb : hoVertex ((sectionsAt X BG rX ρX hρX).app _ fX) =
      (hoMap Wb).obj (hoVertex ((sectionsAt X BG _ ρX hρX).app _ (classifiedValue fam))) :=
    congrArg hoVertex (square_app_vertex
      (indexFamilies_sectionsAt X BG ρX hρX (bundleInclusion π X)
        bundleInclusion_algebras)
      (classifiedValue fam))
  have tb : hoVertex (TorsorValues.point ψ (fieldBundleTorsors (π := π) (X := X)) rfl) =
      (hoMap Wb).obj (hoVertex (TorsorValues.point ψ
        (propertyTorsors (allBundles X H)) (propertyTorsors_forget _))) :=
    congrArg hoVertex (Subtype.ext rfl)
  obtain ⟨bX, hbX⟩ := exists_heq_hom sb tb ((hoMap Wb).map cls)
  let indX := inductionClass hμ hK₀ hK₁ hK (fieldBundleTorsors (π := π) (X := X))
    (fieldSmallTorsors (π := π) (X := X)) (h' := fieldSmallTorsors_forget (π := π) (X := X))
    (isOverId_fieldToInduced (π := π) (X := X) hμ)
  have key : (hoMap (sectionsAt X BG rX ρX hρX)).map (edgeHom ε) ≫ bX = aX ≫ indX :=
    hε aX bX haX hbX
  have hQi : Q = mapOver.precomp (nerveMap (reductionPoints i a))
      (TorsorValues.nerveMap_index_comp (reductionPoints i a) (reductionPoints_values i a))
      BG.obj.hom :=
    (precomp_comp _ _ _ _ _).trans
      (precomp_congr (nerveMap_id_prod_comp_prod_id (atObject a) (ReductionPoint.map i)) _ _)
  have tQ : Q.app _ (TorsorValues.point ψ (fieldBundleTorsors (π := π) (X := X)) rfl) =
      TorsorValues.point ψ (imageTorsors a.1.bundle i) (imageTorsors_forget a.1.bundle i) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hQi _) _).trans (TorsorValues.precomp_point ψ
      (reductionPoints i a) (reductionPoints_values i a) (fieldBundleTorsors (π := π) (X := X))
      rfl (imageTorsors_forget a.1.bundle i))
  have tQ' : Q.app _ (TorsorValues.point (ψ' ≫ f.hom) (fieldSmallTorsors (π := π) (X := X))
      (fieldSmallTorsors_forget (π := π) (X := X))) =
      TorsorValues.point (ψ' ≫ f.hom) (imageTorsors a.1.small i)
        (imageTorsors_forget a.1.small i) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hQi _) _).trans (TorsorValues.precomp_point
      (ψ' ≫ f.hom) (reductionPoints i a) (reductionPoints_values i a)
      (fieldSmallTorsors (π := π) (X := X)) (fieldSmallTorsors_forget (π := π) (X := X))
      (imageTorsors_forget a.1.small i))
  have hind : HEq ((hoMap Q).map indX) (inductionClass hμ hK₀ hK₁ hK (imageTorsors a.1.bundle i)
      (imageTorsors a.1.small i)
        (h' := imageTorsors_forget a.1.small i) (isOverId_imageToInduced hμ i a)) :=
    (hoMap_map_heq hQi indX).trans (map_inductionClass hμ hK₀ hK₁ hK (reductionPoints i a)
      (reductionPoints_values i a) (isOverId_fieldToInduced (π := π) (X := X) hμ)
      (isOverId_imageToInduced hμ i a) (reductionPoints_bundleTorsors i a)
      (reductionPoints_smallTorsors i a) fun _ => HEq.rfl)
  -- the classes of the lifts
  let A₀' := indexValues X Z (atObject A') (atObject_propertyAlgebras A')
  let Ri' := restrictValues Z rpt i ≫ pushSectionValues U f rpt
  have hv' : (sectionsAt X Z rpt ρX hρX).app _ S'.value =
      A₀'.app _ ((sectionsAt X Z _ ρX hρX).app _ (classifiedValue fam')) := by
    rw [hS'.value_eq]
    exact square_app_vertex (indexFamilies_sectionsAt X Z ρX hρX (atObject A')
      (atObject_propertyAlgebras A')) _
  have hWQ : Wx ≫ Q = A₀' ≫ Ri' :=
    (show Wx ≫ Q = (indexValues X Z (smallInclusion π X) smallInclusion_algebras ≫
      indexValues X Z (atObject a) ha) ≫ Ri' from rfl).trans (congrArg (· ≫ Ri')
        (indexValues_indexValues (U := X) Z _ (smallInclusion π X) smallInclusion_algebras
          (atObject a) ha (atObject A') (atObject_propertyAlgebras A') hA'))
  have hp' : HEq p ((hoMap (A₀' ≫ Ri')).map cls') :=
    hp.trans (hoMap_map_comp_heq A₀' Ri' hv' (Subtype.ext rfl) cls' hS'.valueClass_heq)
  have hpQ : HEq ((hoMap Q).map aX) p :=
    (map_heq_map_of_heq (hoMap Q) sa ta haX).trans
      ((Functor.hcongr_hom (hoMap_comp Wx Q).symm cls').trans
        ((hoMap_map_heq hWQ cls').trans hp'.symm))
  let A₀ := indexValues X BG (atObject A) (atObject_propertyAlgebras A)
  let Ri := restrictValues BG rpt i
  have hv : (sectionsAt X BG rpt ρX hρX).app _ S.value =
      A₀.app _ ((sectionsAt X BG _ ρX hρX).app _ (classifiedValue fam)) := by
    rw [hS.value_eq]
    exact square_app_vertex (indexFamilies_sectionsAt X BG ρX hρX (atObject A)
      (atObject_propertyAlgebras A)) _
  have hWQb : Wb ≫ Q = A₀ ≫ Ri :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ri)
      (indexValues_indexValues (U := X) BG _ (bundleInclusion π X)
        bundleInclusion_algebras
        (atObject a) ha (atObject A) (atObject_propertyAlgebras A) hA))
  have hbQ : HEq ((hoMap Q).map bX) b :=
    (map_heq_map_of_heq (hoMap Q) sb tb hbX).trans
      ((Functor.hcongr_hom (hoMap_comp Wb Q).symm cls).trans ((hoMap_map_heq hWQb cls).trans
        (hb.trans (hoMap_map_comp_heq A₀ Ri hv (Subtype.ext rfl) cls hS.valueClass_heq)).symm))
  have sP : (sectionsAt U BG rpt ρU hρU).app _ (P.app _ ((pushFamilies X f rX).app _ fX')) =
      Q.app _ ((sectionsAt X BG rX ρX hρX).app _ ((pushFamilies X f rX).app _ fX')) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq _) _
  refine map_edgeHom_ofEq_comp_of_square sq ε (aX ≫ indX) bX key tQ e₀ e₁ _ b ?_ hbQ.symm
  refine HEq.trans ?_ (heq_of_eq ((hoMap Q).map_comp aX indX).symm)
  exact heq_comp (congrArg hoVertex ((congrArg ((sectionsAt U BG rpt ρU hρU).app _) e₀.symm).trans
    sP)) (congrArg hoVertex tQ'.symm) (congrArg hoVertex tQ.symm) hpQ.symm hind.symm

/-- The torsors of the bundle of a restricted reduction at the points. -/
abbrev restrictedPoints (a : (fieldReductions π X).FullSubcategory) :
    OnePoint.{u} × ReductionPoint U ⥤ Reduction π U × ReductionPoint U :=
  (atObject (a.1.restrictObj i)).prod (𝟭 _)

/-- The map to the induced torsors at the restricted reduction. -/
abbrev inverseToInduced (a : (fieldReductions π X).FullSubcategory) :
    inverseTorsors a.1.bundle i ⟶ inverseTorsors a.1.small i ⋙ inducedFunctor π hμ :=
  Functor.whiskerLeft (restrictedPoints i a) (Reduction.toInduced (π := π) (X := U) hμ)

/-- It is over the identity. -/
theorem isOverId_inverseToInduced (a : (fieldReductions π X).FullSubcategory) :
    TorsorValues.IsOverId (D := familyValues (pointAlgebra a.1.bundle) (ReductionPoint.forget U))
      (G₁ := inverseTorsors a.1.small i ⋙ inducedFunctor π hμ)
      (inverseTorsors_forget a.1.bundle i) (inverseTorsors_forget a.1.small i)
      (inverseToInduced hμ i a) :=
  fun _ => rfl

omit [Algebra.FiniteType k H] [Algebra.Smooth k H] in
/-- The torsors of the smaller bundles of reductions on the open lie over the values. -/
theorem smallTorsors_forget :
    Reduction.smallTorsors π U ⋙ LocallyTrivialTorsor.forget k H' =
      familyValues (Reduction.toBundle π U ⋙ bundleAlgebras U H) (ReductionPoint.forget U) :=
  congrArg (fun F => F.prod (ReductionPoint.forget U) ⋙
    MonoidalCategory.tensor (CommAlgCat.{u} k)) (Reduction.toSmall_toAlgebra π U)

/-- The torsors of the reductions on the open map over the identity to the induced ones. -/
theorem isOverId_toInduced :
    TorsorValues.IsOverId
      (D := familyValues (Reduction.toBundle π U ⋙ bundleAlgebras U H) (ReductionPoint.forget U))
      (G₀ := Reduction.bundleTorsors π U) (G₁ := Reduction.smallTorsors π U ⋙ inducedFunctor π hμ)
      rfl (smallTorsors_forget (π := π) (U := U)) (Reduction.toInduced hμ) :=
  fun _ => rfl

set_option maxHeartbeats 1000000 in
include hK₀ hK₁ hK in
/-- **An edge on the open with the image of the edge at a reduction.** -/
theorem exists_edge_at_reduction [IsOpenImmersion i.left]
    (a : (fieldReductions π X).FullSubcategory)
    (S' : PointLift ((smallInclusion π X).obj a).1 Z ψ' hρX)
    (S : PointLift ((bundleInclusion π X).obj a).1 BG ψ hρX)
    (εi : SSet.Edge
        ((pushFamilies U f (pointAlgebra a.1.bundle)).app _
          ((restrictFamilies Z (pointAlgebra a.1.bundle) i).app _ S'.value))
        ((restrictFamilies BG (pointAlgebra a.1.bundle) i).app _ S.value))
    (hεi : ∀ (p : hoVertex ((sectionsAt U BG (pointAlgebra a.1.bundle) (openTransport hρX hρXc i)
            (openTransport_hom hρX hρXc i)).app _
            ((pushFamilies U f (pointAlgebra a.1.bundle)).app _
              ((restrictFamilies Z (pointAlgebra a.1.bundle) i).app _ S'.value))) ⟶
          hoVertex (TorsorValues.point (ψ' ≫ f.hom) (imageTorsors a.1.small i)
            (imageTorsors_forget a.1.small i)))
        (b : hoVertex ((sectionsAt U BG (pointAlgebra a.1.bundle) (openTransport hρX hρXc i)
            (openTransport_hom hρX hρXc i)).app _
              ((restrictFamilies BG (pointAlgebra a.1.bundle) i).app _ S.value)) ⟶
          hoVertex (TorsorValues.point ψ (imageTorsors a.1.bundle i)
            (imageTorsors_forget a.1.bundle i))),
        HEq p ((hoMap (restrictValues Z (pointAlgebra a.1.bundle) i ≫
          pushSectionValues U f (pointAlgebra a.1.bundle))).map S'.valueClass) →
        HEq b ((hoMap (restrictValues BG (pointAlgebra a.1.bundle) i)).map S.valueClass) →
        (hoMap (sectionsAt U BG (pointAlgebra a.1.bundle) (openTransport hρX hρXc i)
            (openTransport_hom hρX hρXc i))).map (edgeHom εi) ≫ b =
          p ≫ inductionClass hμ hK₀ hK₁ hK (imageTorsors a.1.bundle i)
            (imageTorsors a.1.small i) (h' := imageTorsors_forget a.1.small i)
            (isOverId_imageToInduced hμ i a))
    (g₀' : (FamilySpace U Z (bundleAlgebras U H')) _⦋0⦌)
    (hg' : IsChartFamily ((smallInclusion π X).obj a).1 i Z ψ' ρX hρX S'.value S'.valueClass
      (openTransport hρX hρXc i) (openTransport_hom hρX hρXc i) g₀')
    (g₀ : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌)
    (hg : IsChartFamily ((bundleInclusion π X).obj a).1 i BG ψ ρX hρX S.value S.valueClass
      (openTransport hρX hρXc i) (openTransport_hom hρX hρXc i) g₀) :
    ∃ δ : SSet.Edge
        ((pushFamilies U f (Reduction.toBundle π U ⋙ bundleAlgebras U H)).app _
          ((indexFamilies U Z (Reduction.toSmall π U) (Reduction.toSmall_toAlgebra π U)).app _
            g₀'))
        ((indexFamilies U BG (Reduction.toBundle π U) rfl).app _ g₀),
      (indexFamilies U BG (atObject (a.1.restrictObj i))
          (atObject_restrictObj_algebras i a.1)).app _ δ.edge = εi.edge := by
  have := animatedAlgebras.quasicategory k
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  let rpt := pointAlgebra a.1.bundle
  let rU := Reduction.toBundle π U ⋙ bundleAlgebras U H
  let ρ := openTransport hρX hρXc i
  let hρ := openTransport_hom hρX hρXc i
  have hρc := constTriple_openTransport hρX hρXc i
  let x := a.1.restrictObj i
  have hx : atObject x ⋙ rU = rpt := atObject_restrictObj_algebras i a.1
  have : Fibration (indexFamilies U BG (atObject x) hx) :=
    (localSystems U BG).property.fibration_precomp (nerveMap (atObject x))
      (TorsorValues.nerveMap_index_comp (atObject x) hx)
  let A := ((bundleInclusion π X).obj a).1
  let A' := ((smallInclusion π X).obj a).1
  have hb := atObject_bundleAlgebras A (B := LocalSystemPoint.restrictObj i A) rfl
  have hb' := atObject_bundleAlgebras A' (B := LocalSystemPoint.restrictObj i A') rfl
  have hxA : atObject x ⋙ Reduction.toBundle π U = atObject (LocalSystemPoint.restrictObj i A) :=
    atObject_comp _ rfl
  have hxA' : atObject x ⋙ Reduction.toSmall π U = atObject (LocalSystemPoint.restrictObj i A') :=
    atObject_comp _ rfl
  obtain ⟨hgy', d₀', hd₀'⟩ := hg'
  obtain ⟨hgy, d₀, hd₀⟩ := hg
  -- the classes at the point
  have sA' := square_app_vertex (restrictFamilies_sectionsAt Z rpt ρX hρX i
    (openTransport_chartDeRhamMap hρX hρXc i) (hρ' := hρ)) S'.value
  have sA := square_app_vertex (restrictFamilies_sectionsAt BG rpt ρX hρX i
    (openTransport_chartDeRhamMap hρX hρXc i) (hρ' := hρ)) S.value
  have tA' := (TorsorValues.precomp_point ψ' ((𝟭 OnePoint.{u}).prod (ReductionPoint.map i))
    rfl ((atObject A').prod (𝟭 _) ⋙ connectionTorsors k H' X)
    (rfl : _ = familyValues rpt (ReductionPoint.forget X)) (imageTorsors_forget A' i)).symm
  obtain ⟨a₀', ha₀'⟩ := exists_heq_hom (congrArg hoVertex sA') (congrArg hoVertex tA')
    ((hoMap (restrictValues Z rpt i)).map S'.valueClass)
  obtain ⟨a₀, ha₀⟩ := exists_heq_hom (congrArg hoVertex sA)
    (congrArg hoVertex (TorsorValues.precomp_point ψ ((𝟭 OnePoint.{u}).prod (ReductionPoint.map i))
      rfl ((atObject A).prod (𝟭 _) ⋙ connectionTorsors k H X)
      (rfl : _ = familyValues rpt (ReductionPoint.forget X)) (imageTorsors_forget A i)).symm)
    ((hoMap (restrictValues BG rpt i)).map S.valueClass)
  let push := pushSectionValues U f rpt
  let v' := (restrictFamilies Z rpt i).app _ S'.value
  have sp : hoVertex ((sectionsAt U BG rpt ρ hρ).app _ ((pushFamilies U f rpt).app _ v')) =
      (hoMap push).obj (hoVertex ((sectionsAt U Z rpt ρ hρ).app _ v')) :=
    congrArg hoVertex (square_app_vertex (pushFamilies_sectionsAt U f rpt ρ hρ) v')
  have tp : hoVertex (TorsorValues.point (ψ' ≫ f.hom) (imageTorsors a.1.small i)
      (imageTorsors_forget a.1.small i)) = (hoMap push).obj (hoVertex (TorsorValues.point ψ'
        (imageTorsors A' i) (imageTorsors_forget A' i))) :=
    congrArg hoVertex
      (pushValues_point f.hom ψ' (imageTorsors A' i) (imageTorsors_forget A' i)).symm
  obtain ⟨p, hp⟩ := exists_heq_hom sp tp ((hoMap push).map a₀')
  have hrel := hεi p a₀ (hp.trans (hoMap_map_comp_heq (restrictValues Z rpt i) push sA'
    tA' S'.valueClass ha₀')) ha₀
  let ar := arrowClassOf ψ (isOverId_restrictAtObject A i)
  let ar' := arrowClassOf (ψ' ≫ f.hom) (isOverId_restrictAtObject A' i)
  let indI := inductionClass hμ hK₀ hK₁ hK (inverseTorsors a.1.bundle i)
    (inverseTorsors a.1.small i) (h' := inverseTorsors_forget a.1.small i)
    (isOverId_inverseToInduced hμ i a)
  have hnat : ar' ≫ indI = inductionClass hμ hK₀ hK₁ hK (imageTorsors a.1.bundle i)
      (imageTorsors a.1.small i) (h' := imageTorsors_forget a.1.small i)
      (isOverId_imageToInduced hμ i a) ≫ ar := by
    refine inductionClass_natural hμ hK₀ hK₁ hK (isOverId_imageToInduced hμ i a)
      (isOverId_inverseToInduced hμ i a) (isOverId_restrictAtObject A i)
      (isOverId_restrictAtObject A' i) fun z => ?_
    rw [restrictAtObject_app, restrictAtObject_app]
    exact Reduction.inverseTorsorApp_comp_toInduced i hμ a.1 z.2
  -- the classes on the open
  let Wu := indexValues U Z (Reduction.toSmall π U) (Reduction.toSmall_toAlgebra π U) ≫
    pushSectionValues U f rU
  let gP := (indexFamilies U Z (Reduction.toSmall π U) (Reduction.toSmall_toAlgebra π U)).app _ g₀'
  have su : hoVertex ((sectionsAt U BG rU ρ hρ).app _ ((pushFamilies U f rU).app _ gP)) =
      (hoMap Wu).obj (hoVertex ((sectionsAt U Z _ ρ hρ).app _ g₀')) :=
    congrArg hoVertex ((square_app_vertex (pushFamilies_sectionsAt U f rU ρ hρ) gP).trans
      (congrArg ((pushSectionValues U f rU).app _) (square_app_vertex (indexFamilies_sectionsAt U Z
        ρ hρ (Reduction.toSmall π U) (Reduction.toSmall_toAlgebra π U)) g₀')))
  have tu : hoVertex (TorsorValues.point (ψ' ≫ f.hom) (Reduction.smallTorsors π U)
      (smallTorsors_forget (π := π) (U := U))) =
      (hoMap Wu).obj (hoVertex (TorsorValues.point ψ' (connectionTorsors k H' U)
        connectionTorsors_forget)) :=
    congrArg hoVertex (Subtype.ext rfl)
  obtain ⟨aU, haU⟩ := exists_heq_hom su tu ((hoMap Wu).map d₀')
  let Wb := indexValues U BG (Reduction.toBundle π U) (rfl : _ = rU)
  have sb : hoVertex ((sectionsAt U BG rU ρ hρ).app _
      ((indexFamilies U BG (Reduction.toBundle π U) rfl).app _ g₀)) =
      (hoMap Wb).obj (hoVertex ((sectionsAt U BG _ ρ hρ).app _ g₀)) :=
    congrArg hoVertex (square_app_vertex (indexFamilies_sectionsAt U BG ρ hρ
      (Reduction.toBundle π U) (rfl : _ = rU)) g₀)
  have tb : hoVertex (TorsorValues.point ψ (Reduction.bundleTorsors π U)
      (rfl : _ = familyValues rU (ReductionPoint.forget U))) =
      (hoMap Wb).obj (hoVertex (TorsorValues.point ψ (connectionTorsors k H U)
        connectionTorsors_forget)) :=
    congrArg hoVertex (Subtype.ext rfl)
  obtain ⟨bU, hbU⟩ := exists_heq_hom sb tb ((hoMap Wb).map d₀)
  let indU := inductionClass hμ hK₀ hK₁ hK (Reduction.bundleTorsors π U)
    (Reduction.smallTorsors π U) (h' := smallTorsors_forget (π := π) (U := U))
    (isOverId_toInduced (π := π) (U := U) hμ)
  let Q := indexValues U BG (atObject x) hx
  have h₀ : (indexFamilies U BG (atObject x) hx).app _ ((pushFamilies U f rU).app _ gP) =
      (pushFamilies U f rpt).app _ v' :=
    congrArg ((pushFamilies U f rpt).app _) ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (indexFamilies_indexFamilies (U := U) Z _ (Reduction.toSmall π U)
        (Reduction.toSmall_toAlgebra π U) (atObject x) hx
        (atObject (LocalSystemPoint.restrictObj i A')) hb' hxA') _) g₀').trans hgy')
  have h₁ : (indexFamilies U BG (atObject x) hx).app _
      ((indexFamilies U BG (Reduction.toBundle π U) rfl).app _ g₀) =
      (restrictFamilies BG rpt i).app _ S.value :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (indexFamilies_indexFamilies (U := U) BG _ (Reduction.toBundle π U) (rfl : _ = rU)
        (atObject x) hx (atObject (LocalSystemPoint.restrictObj i A)) hb hxA) _) g₀).trans hgy
  have hxv : restrictedPoints i a ⋙ familyValues rU (ReductionPoint.forget U) =
      familyValues rpt (ReductionPoint.forget U) :=
    congrArg (fun E : OnePoint.{u} ⥤ _ => familyValues E (ReductionPoint.forget U)) hx
  have hQi : Q = mapOver.precomp (nerveMap (restrictedPoints i a))
      (TorsorValues.nerveMap_index_comp (restrictedPoints i a) hxv) BG.obj.hom := rfl
  have hind : HEq ((hoMap Q).map indU) indI :=
    (hoMap_map_heq hQi indU).trans (map_inductionClass hμ hK₀ hK₁ hK (restrictedPoints i a)
      hxv (isOverId_toInduced (π := π) (U := U) hμ) (isOverId_inverseToInduced hμ i a) rfl rfl
      fun _ => HEq.rfl)
  let Ix' := indexValues U Z (atObject (LocalSystemPoint.restrictObj i A')) hb'
  have hWQ : Wu ≫ Q = Ix' ≫ push :=
    (show Wu ≫ Q = (indexValues U Z (Reduction.toSmall π U) (Reduction.toSmall_toAlgebra π U) ≫
      indexValues U Z (atObject x) hx) ≫ push from rfl).trans (congrArg (· ≫ push)
        (indexValues_indexValues (U := U) Z _ (Reduction.toSmall π U)
          (Reduction.toSmall_toAlgebra π U) (atObject x) hx
          (atObject (LocalSystemPoint.restrictObj i A')) hb' hxA'))
  have hx' : hoVertex (Ix'.app _ ((sectionsAt U Z _ ρ hρ).app _ g₀')) =
      hoVertex ((sectionsAt U Z rpt ρ hρ).app _ v') :=
    congrArg hoVertex ((square_app_vertex (indexFamilies_sectionsAt U Z ρ hρ _ hb') g₀').symm.trans
      (congrArg _ hgy'))
  have hy' : hoVertex (Ix'.app _ (TorsorValues.point ψ' (connectionTorsors k H' U)
      connectionTorsors_forget)) = hoVertex (TorsorValues.point ψ' (inverseTorsors A' i)
        (inverseTorsors_forget A' i)) :=
    congrArg hoVertex (TorsorValues.precomp_point ψ'
      ((atObject (LocalSystemPoint.restrictObj i A')).prod (𝟭 (ReductionPoint U)))
      (D := familyValues (bundleAlgebras U H') (ReductionPoint.forget U))
      (D' := familyValues rpt (ReductionPoint.forget U))
      (congrArg (fun E : OnePoint.{u} ⥤ _ => familyValues E (ReductionPoint.forget U)) hb' :)
      (connectionTorsors k H' U) connectionTorsors_forget (inverseTorsors_forget A' i))
  have tQ' : hoVertex (Q.app _ (TorsorValues.point (ψ' ≫ f.hom) (Reduction.smallTorsors π U)
      (smallTorsors_forget (π := π) (U := U)))) =
      hoVertex (TorsorValues.point (ψ' ≫ f.hom) (inverseTorsors a.1.small i)
        (inverseTorsors_forget a.1.small i)) :=
    congrArg hoVertex (TorsorValues.precomp_point (ψ' ≫ f.hom) (restrictedPoints i a) hxv
      (Reduction.smallTorsors π U) (smallTorsors_forget (π := π) (U := U))
      (inverseTorsors_forget a.1.small i))
  have sQ : hoVertex (Q.app _ ((sectionsAt U BG rU ρ hρ).app _
      ((pushFamilies U f rU).app _ gP))) =
      hoVertex ((sectionsAt U BG rpt ρ hρ).app _ ((pushFamilies U f rpt).app _ v')) :=
    congrArg hoVertex ((square_app_vertex (indexFamilies_sectionsAt U BG ρ hρ _ hx) _).symm.trans
      (congrArg _ h₀))
  have hsmall : HEq ((hoMap Q).map aU) (p ≫ ar') := by
    refine (map_heq_map_of_heq (hoMap Q) su tu haU).trans ((Functor.hcongr_hom
      (hoMap_comp Wu Q).symm d₀').trans ((hoMap_map_heq hWQ d₀').trans
        ((Functor.hcongr_hom (hoMap_comp Ix' push) d₀').trans
          ((map_heq_map_of_heq (hoMap push) hx' hy' (hd₀' a₀' ha₀')).trans ?_))))
    refine (heq_of_eq ((hoMap push).map_comp _ _)).trans
      (heq_comp sp.symm tp.symm (congrArg hoVertex
        (pushValues_point f.hom ψ' (inverseTorsors A' i) (inverseTorsors_forget A' i))) hp.symm ?_)
    exact map_arrowClassOf_pushValues f.hom ψ' (isOverId_restrictAtObject A' i)
  refine exists_edge_with_image
    (Φ := sectionsAt U BG rU ρ hρ) (Φ₂ := sectionsAt U BG rpt ρ hρ)
    (P := indexFamilies U BG (atObject x) hx) (P₂ := 𝟙 _) (Q := Q) (Q₂ := 𝟙 _)
    (indexFamilies_sectionsAt U BG ρ hρ _ hx)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (isWeakEquivalence_sectionsAt BG _ ρ hρ hρc)
    (isWeakEquivalence_sectionsAt BG _ ρ hρ hρc) h₀ h₁ εi
    (s := TorsorValues.point ψ (Reduction.bundleTorsors π U)
      (rfl : _ = familyValues rU (ReductionPoint.forget U)))
    (t := TorsorValues.point ψ (inverseTorsors a.1.bundle i) (inverseTorsors_forget a.1.bundle i))
    (aU ≫ indU) bU (p ≫ ar' ≫ indI) (a₀ ≫ ar) ?_ (Subtype.ext rfl) ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ar) hrel).trans
      ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) hnat.symm)))
  · refine HEq.trans ?_ (hoMap_id_map_heq (p ≫ ar' ≫ indI)).symm
    refine (heq_of_eq ((hoMap Q).map_comp aU indU)).trans
      ((heq_comp sQ tQ' (congrArg hoVertex (Subtype.ext rfl)) hsmall hind).trans ?_)
    exact heq_of_eq (Category.assoc _ _ _)
  · refine HEq.trans ?_ (hoMap_id_map_heq (a₀ ≫ ar)).symm
    refine (map_heq_map_of_heq (hoMap Q) sb tb hbU).trans ((Functor.hcongr_hom
      (hoMap_comp Wb Q).symm d₀).trans ((hoMap_map_heq (indexValues_indexValues (U := U) BG _
        (Reduction.toBundle π U) (rfl : _ = rU) (atObject x) hx
        (atObject (LocalSystemPoint.restrictObj i A)) hb hxA) d₀).trans (hd₀ a₀ ha₀)))

include hμ in
/-- **One edge between the families, and edges over it on every open.** -/
theorem exists_chartEdges (hη : IsClassifyingStack k H η) {f : Z ⟶ BG}
    (hf : IsInducedClassifyingMap π η' η f)
    (hψ : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ' : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left)
    (cls : FamilyClass ψ hρX fam) (cls' : FamilyClass ψ' hρX fam') :
    ∃ ε : SSet.Edge
        ((pushFamilies X f (reductionAlgebras π X)).app _
          ((indexFamilies X Z (reductionSmall π X ⋙ fieldBundlesInclusion)
            smallInclusion_algebras).app _
            (classifiedValue fam')))
        ((indexFamilies X BG (reductionBundle π X ⋙ fieldBundlesInclusion)
          bundleInclusion_algebras).app _ (classifiedValue fam)),
      ∀ {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
        [SmoothOfRelativeDimension 1 U.hom] (i : U ⟶ X) [IsOpenImmersion i.left]
        (a : (fieldReductions π X).FullSubcategory)
        (S' : PointLift a.1.small Z ψ' hρX)
        (_ : IsUniformLift G L' cls' (allBundlesObj a.1.small) S')
        (S : PointLift a.1.bundle BG ψ hρX)
        (_ : IsUniformLift G L cls (allBundlesObj a.1.bundle) S)
        (g₀' : (FamilySpace U Z (bundleAlgebras U H')) _⦋0⦌)
        (_ : IsChartFamily a.1.small i Z ψ' ρX hρX S'.value S'.valueClass
          (openTransport hρX hρXc i) (openTransport_hom hρX hρXc i) g₀')
        (g₀ : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌)
        (_ : IsChartFamily a.1.bundle i BG ψ ρX hρX S.value S.valueClass
          (openTransport hρX hρXc i) (openTransport_hom hρX hρXc i) g₀),
        ∃ δ : SSet.Edge
            ((pushFamilies U f (Reduction.toBundle π U ⋙ bundleAlgebras U H)).app _
              ((indexFamilies U Z (Reduction.toSmall π U) (Reduction.toSmall_toAlgebra π U)).app _
                g₀'))
            ((indexFamilies U BG (Reduction.toBundle π U) rfl).app _ g₀),
          (indexFamilies U BG (atObject (a.1.restrictObj i))
              (atObject_restrictObj_algebras i a.1)).app _ δ.edge =
            (restrictFamilies BG (pointAlgebra a.1.bundle) i).app _
              ((indexFamilies X BG (atObject a) (atObject_reductionAlgebras a)).app _ ε.edge) := by
  have := animatedAlgebras.quasicategory k
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨K₁, hK₀, hK₁, hK, -⟩ :=
    (areNaturallyEquivalentOver_inducedTorsors hμ hη hf hψ hψ').exists_invertibleTransformation
  have hK' : K₁ ≫ BG.obj.hom =
      fst _ _ ≫ (ClassicalPrestack.torsors k H').animatedPoints.hom :=
    hK.trans (congrArg (fst _ _ ≫ ·) (Over.w (ψ' ≫ f.hom)))
  obtain ⟨ε, hε⟩ := exists_isInductionEdge (π := π) hμ hρXc hK₀ hK₁ hK' cls cls'
  refine ⟨ε, fun {U} _ _ i _ a S' hS' S hS g₀' hg' g₀ hg => ?_⟩
  obtain ⟨εi, hedge, hrel⟩ := map_isInductionEdge hμ hρXc hK₀ hK₁ hK' i hε a hS' hS
  obtain ⟨δ, hδ⟩ := exists_edge_at_reduction hμ hρXc hK₀ hK₁ hK' i a S' S εi hrel g₀' hg' g₀ hg
  exact ⟨δ, hδ.trans hedge⟩

end LanglandsSpectral

end

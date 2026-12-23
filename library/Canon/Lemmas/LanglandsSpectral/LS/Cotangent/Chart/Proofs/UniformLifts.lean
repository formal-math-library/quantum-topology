import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.ChartFamilies

/-!
# Lifts at all bundles of one classified family

Let a family of bundles with connection be classified, with a chosen class of paths from its
sections to their torsors and a chosen homotopy to points over constant simplicial algebras.  The
lifts at the bundles that these give have classes that agree along morphisms.  On an open, the
families through these lifts are joined to one family of all bundles on the open by edges that
restrict at each bundle to the one edge at the whole family.

## Main definitions

* `LanglandsSpectral.IsUniformLift`

## Main results

* `LanglandsSpectral.exists_isUniformLift`
* `LanglandsSpectral.exists_uniform_edges`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace LanglandsSpectral

section Categories

variable {D : Type*} [Category D] {u v w u' v' w' : D}

/-- Equal composites with inverses, up to equalities of the ends. -/
theorem heq_comp_inv {f : u ⟶ w} {g : v ⟶ w} {f' : u' ⟶ w'} {g' : v' ⟶ w'} [IsIso g] [IsIso g']
    (hu : u = u') (hv : v = v') (hw : w = w') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ inv g) (f' ≫ inv g') := by
  subst hu hv hw
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

end Categories

/-- **An edge with a prescribed image**, when the classes at its ends agree with those of a given
edge. -/
theorem exists_edge_with_image {M S M' S' N R : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex S]
    [SSet.KanComplex M'] [SSet.KanComplex S'] [SSet.KanComplex N] [SSet.KanComplex R]
    {Φ : M ⟶ S} {Φ' : M' ⟶ S'} {P : M ⟶ M'} {Q : S ⟶ S'} [Fibration P] {Φ₂ : N ⟶ R}
    {P₂ : N ⟶ M'} {Q₂ : R ⟶ S'} (sq : P ≫ Φ' = Φ ≫ Q) (sq₂ : P₂ ≫ Φ' = Φ₂ ≫ Q₂)
    (hΦ : HigherCat.IsWeakEquivalence Φ) (hΦ' : HigherCat.IsWeakEquivalence Φ')
    {x x' : M _⦋0⦌} {y y' : N _⦋0⦌} (h : P.app _ x = P₂.app _ y) (h' : P.app _ x' = P₂.app _ y')
    (ε : SSet.Edge y y') {s : S _⦋0⦌} {t : R _⦋0⦌} (d : hoVertex (Φ.app _ x) ⟶ hoVertex s)
    (d' : hoVertex (Φ.app _ x') ⟶ hoVertex s) (a : hoVertex (Φ₂.app _ y) ⟶ hoVertex t)
    (a' : hoVertex (Φ₂.app _ y') ⟶ hoVertex t) (hε : (hoMap Φ₂).map (edgeHom ε) ≫ a' = a)
    (hs : Q.app _ s = Q₂.app _ t) (hd : HEq ((hoMap Q).map d) ((hoMap Q₂).map a))
    (hd' : HEq ((hoMap Q).map d') ((hoMap Q₂).map a')) :
    ∃ δ : SSet.Edge x x', P.app _ δ.edge = P₂.app _ ε.edge := by
  have := isEquivalence_hoMap hΦ
  have := isEquivalence_hoMap hΦ'
  have : SSet.InnerFibration P :=
    ⟨fun _ _ i hi => (SSet.modelCategoryQuillen.fibration_iff P).1 inferInstance i
      (SSet.innerHornInclusions_le_J _ hi)⟩
  have := isIso_hom d'
  have := isIso_hom a'
  let γ : hoVertex (Φ.app _ x) ⟶ hoVertex (Φ.app _ x') := d ≫ inv d'
  obtain ⟨δ, hδ⟩ := (hoMap Φ).map_surjective (X := hoVertex x) (Y := hoVertex x') γ
  let e' : SSet.Edge (P.app _ x) (P.app _ x') := (ε.map P₂).ofEq h.symm h'.symm
  have he' : HEq (edgeHom e') ((hoMap P₂).map (edgeHom ε)) := edgeHom_heq e' (ε.map P₂) rfl
  let γ₂ : hoVertex (Φ₂.app _ y) ⟶ hoVertex (Φ₂.app _ y') := a ≫ inv a'
  have hγ : HEq ((hoMap Q).map γ) ((hoMap Q₂).map γ₂) := by
    simp only [γ, γ₂, Functor.map_comp, Functor.map_inv]
    refine heq_comp_inv ?_ ?_ (congrArg hoVertex hs) hd hd'
    · exact congrArg hoVertex ((square_app_vertex sq x).symm.trans
        ((congrArg (Φ'.app _) h).trans (square_app_vertex sq₂ y)))
    · exact congrArg hoVertex ((square_app_vertex sq x').symm.trans
        ((congrArg (Φ'.app _) h').trans (square_app_vertex sq₂ y')))
  have hγ₂ : (hoMap Φ₂).map (edgeHom ε) = γ₂ := (IsIso.eq_comp_inv a').2 hε
  have hQ : HEq ((hoMap Q).map ((hoMap Φ).map δ))
      ((hoMap Q₂).map ((hoMap Φ₂).map (edgeHom ε))) :=
    (heq_of_eq (congrArg (hoMap Q).map hδ)).trans
      (hγ.trans (heq_of_eq (congrArg (hoMap Q₂).map hγ₂).symm))
  have hP : (hoMap P).map δ = edgeHom e' := (hoMap Φ').map_injective (eq_of_heq (
    (Functor.hcongr_hom (square_hoMap sq) δ).trans (hQ.trans
      ((Functor.hcongr_hom (square_hoMap sq₂) (edgeHom ε)).symm.trans
        (map_heq_map_of_heq (hoMap Φ') (congrArg hoVertex h.symm) (congrArg hoVertex h'.symm)
          he'.symm)))))
  obtain ⟨e, -, he⟩ := InfinityCat.exists_homMk_eq_and_map_eq P δ e' hP
  exact ⟨e, he⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
  (f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- A bundle of the property as a family over the point. -/
theorem atObject_propertyAlgebras (A : P.FullSubcategory) :
    atObject A ⋙ propertyAlgebras P = pointAlgebra A.1 :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
    simp only [Functor.comp_map, Functor.const_obj_map]
    exact ((propertyAlgebras P).map_id _).trans ((id_eq_eqToHom_comp rfl rfl).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm))

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] in
/-- The point of torsors restricted along the index. -/
theorem point_indexValues {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
    {r : C ⥤ CommAlgCat.{u} k} {r' : C' ⥤ CommAlgCat.{u} k} (F : C' ⥤ C) (hF : F ⋙ r = r')
    (T : C × ReductionPoint X ⥤ LocallyTrivialTorsor k H)
    (hT : T ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget X))
    (hT' : (F.prod (𝟭 _) ⋙ T) ⋙ LocallyTrivialTorsor.forget k H =
      familyValues r' (ReductionPoint.forget X)) :
    TorsorValues.point ψ (F.prod (𝟭 _) ⋙ T) hT' =
      (indexValues X BG F hF).app _ (TorsorValues.point ψ T hT) :=
  Subtype.ext rfl

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] in
/-- The point of torsors restricted to a smaller curve. -/
theorem point_restrictValues {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)
    {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
    (T : C × ReductionPoint X ⥤ LocallyTrivialTorsor k H)
    (hT : T ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget X))
    (hT' : ((𝟭 C).prod (ReductionPoint.map j) ⋙ T) ⋙ LocallyTrivialTorsor.forget k H =
      familyValues r (ReductionPoint.forget U)) :
    TorsorValues.point ψ ((𝟭 C).prod (ReductionPoint.map j) ⋙ T) hT' =
      (restrictValues BG r j).app _ (TorsorValues.point ψ T hT) :=
  Subtype.ext rfl

/-- A family as a point of the space of families. -/
abbrev classifiedValue : (FamilySpace X BG (propertyAlgebras P)) _⦋0⦌ :=
  vertexOfMap f.left (Over.w f)

variable (ψ hρX) in
/-- Classes of paths from the sections of a family to the torsors of its bundles. -/
abbrev FamilyClass : Type (u + 1) :=
  hoVertex ((sectionsAt X BG (propertyAlgebras P) ρX hρX).app _ (classifiedValue f)) ⟶
    hoVertex (TorsorValues.point ψ (propertyTorsors P) (propertyTorsors_forget P))

variable {f}

/-- A lift at a bundle is given by the family with its class and its homotopy to points over
constant simplicial algebras. -/
structure IsUniformLift (G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (L : (nerve P.FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems X BG).points)
    (cls : FamilyClass ψ hρX f) (A : P.FullSubcategory) (S : PointLift A.1 BG ψ hρX) : Prop where
  /-- The comparison of algebras is that of the homotopy. -/
  transformation_eq : S.transformation = G
  /-- The value is that of the family. -/
  value_eq : S.value = (indexFamilies X BG (atObject A) (atObject_propertyAlgebras A)).app _
    (classifiedValue f)
  /-- The class is that of the family. -/
  valueClass_heq : HEq S.valueClass
    ((hoMap (indexValues X BG (atObject A) (atObject_propertyAlgebras A))).map cls)
  /-- The path is that of the homotopy. -/
  path_eq : S.path = lift (SSet.const
    (nerveEquiv.symm A : (nerve P.FullSubcategory : SSet.{u + 1}) _⦋0⦌)) (𝟙 _) ≫ L

variable {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {L : (nerve P.FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶ (localSystems X BG).points}

/-- **Uniform lifts exist**, with the points of the end of the homotopy. -/
theorem exists_isUniformLift
    (hf : IsClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X) ψ ρX hρX
      (classicalPointsMap X) (propertyTorsors P) f)
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (hG : IsInvertibleTransformation G)
    (hL : L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras P) ▷ Δ[1] ≫ G)
    (hL₀ : SSet.ι₀ ≫ L = f.left) :
    ∃ cls : FamilyClass ψ hρX f, ∀ A : P.FullSubcategory, ∃ S : PointLift A.1 BG ψ hρX,
      IsUniformLift G L cls A S ∧
        S.point = (SSet.ι₁ ≫ L).app (op ⦋0⦌)
          (nerveEquiv.symm A : (nerve P.FullSubcategory : SSet.{u + 1}) _⦋0⦌) := by
  obtain ⟨e⟩ := nonempty_edge_of_isClassifyingFamily (r := propertyAlgebras P)
    (q := ReductionPoint.forget X) _ _ _ (propertyTorsors_forget P) ψ hf
  refine ⟨edgeHom e, fun A => ?_⟩
  let a : (nerve P.FullSubcategory : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm A
  have hpt : ∀ (i : Fin 2),
      (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ L).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm i) =
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ L).app (op ⦋0⦌) a :=
    fun i =>
    congrArg (L.app _) (Prod.ext
      (SSet.const_app_vertex a (SSet.stdSimplex.obj₀Equiv.symm i))
      (SSet.const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm i) a).symm)
  let v := (indexFamilies X BG (atObject A) (atObject_propertyAlgebras A)).app _ (classifiedValue f)
  have hs : hoVertex ((sectionsAt X BG (pointAlgebra A.1) ρX hρX).app _ v) =
      hoVertex ((indexValues X BG (atObject A) (atObject_propertyAlgebras A)).app _
        ((sectionsAt X BG (propertyAlgebras P) ρX hρX).app _ (classifiedValue f))) :=
    congrArg hoVertex (square_app_vertex
      (indexFamilies_sectionsAt X BG ρX hρX (atObject A) (atObject_propertyAlgebras A)) _)
  have ht : TorsorValues.point ψ ((atObject A.1).prod (𝟭 _) ⋙ connectionTorsors k H X)
      (rfl : _ = familyValues (pointAlgebra A.1) (ReductionPoint.forget X)) =
      (indexValues X BG (atObject A) (atObject_propertyAlgebras A)).app _
        (TorsorValues.point ψ (propertyTorsors P) (propertyTorsors_forget P)) := Subtype.ext rfl
  obtain ⟨c, hc⟩ := exists_heq_hom hs (congrArg hoVertex ht)
    ((hoMap (indexValues X BG (atObject A) (atObject_propertyAlgebras A))).map (edgeHom e))
  refine ⟨⟨G, hG₀, hG₁, hG, v, c, lift (SSet.const a) (𝟙 _) ≫ L, ?_, ?_⟩,
    ⟨rfl, rfl, hc, rfl⟩, hpt 1⟩
  · rw [Category.assoc, hL, lift_whiskerRight_assoc]
    exact congrArg (fun x => lift x (𝟙 (Δ[1] : SSet.{u + 1})) ≫ G)
      ((SSet.const_comp _ _).trans (congrArg SSet.const (nerveMap_app_vertex _ rfl)))
  · refine ((hpt 0).trans (congrArg
      (fun φ : (nerve P.FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points =>
        φ.app (op ⦋0⦌) a) hL₀)).trans ?_
    rw [mapOverVertex_precomp, mapOverVertex_vertexOfMap]
    exact congrArg (f.left.app _) (ComposableArrows.ext₀ rfl)

variable {cls : FamilyClass ψ hρX f}
  (hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  (i : U ⟶ X) [IsOpenImmersion i.left]

variable (P) in
/-- The inverse images of the bundles of the property. -/
abbrev propertyRestrict :
    P.FullSubcategory ⥤ LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) :=
  P.ι ⋙ LocalSystemPoint.restrict U X i _

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsOpenImmersion i.left] in
/-- Their algebras. -/
theorem propertyRestrict_algebras :
    propertyRestrict P i ⋙ bundleAlgebras U H = propertyAlgebras P :=
  rfl

variable (P) in
/-- The torsors of the inverse images of the bundles of the property. -/
abbrev restrictedTorsors : P.FullSubcategory × ReductionPoint U ⥤ LocallyTrivialTorsor k H :=
  (propertyRestrict P i).prod (𝟭 _) ⋙ connectionTorsors k H U

variable (P) in
/-- The torsors of the bundles of the property at the points of the open. -/
abbrev openTorsors : P.FullSubcategory × ReductionPoint U ⥤ LocallyTrivialTorsor k H :=
  (𝟭 _).prod (ReductionPoint.map i) ⋙ propertyTorsors P

/-- The edge at one lift. -/
theorem exists_edge_at_lift (g₀ : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌)
    (d : hoVertex ((sectionsAt U BG (bundleAlgebras U H) (openTransport hρX hρXc i)
        (openTransport_hom hρX hρXc i)).app _ g₀) ⟶
      hoVertex (TorsorValues.point ψ (connectionTorsors k H U) connectionTorsors_forget))
    (ε : SSet.Edge
      ((indexFamilies U BG (propertyRestrict P i) (propertyRestrict_algebras i)).app _ g₀)
      ((restrictFamilies BG (propertyAlgebras P) i).app _ (classifiedValue f)))
    {hTi : restrictedTorsors P i ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (propertyAlgebras P) (ReductionPoint.forget U)}
    {hGi : openTorsors P i ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (propertyAlgebras P) (ReductionPoint.forget U)}
    {η : openTorsors P i ⟶ restrictedTorsors P i} (hη : TorsorValues.IsOverId hGi hTi η)
    (hη₀ : η = Functor.whiskerLeft (P.ι.prod (𝟭 _)) (restrictAlong i))
    (a : hoVertex ((sectionsAt U BG (propertyAlgebras P) (openTransport hρX hρXc i)
        (openTransport_hom hρX hρXc i)).app _
          ((indexFamilies U BG (propertyRestrict P i) (propertyRestrict_algebras i)).app _ g₀)) ⟶
      hoVertex (TorsorValues.point ψ (restrictedTorsors P i) hTi))
    (ha : HEq a ((hoMap (indexValues U BG (propertyRestrict P i)
      (propertyRestrict_algebras i))).map d))
    (a' : hoVertex ((sectionsAt U BG (propertyAlgebras P) (openTransport hρX hρXc i)
        (openTransport_hom hρX hρXc i)).app _
          ((restrictFamilies BG (propertyAlgebras P) i).app _ (classifiedValue f))) ⟶
      hoVertex (TorsorValues.point ψ (openTorsors P i) hGi))
    (ha' : HEq a' ((hoMap (restrictValues BG (propertyAlgebras P) i)).map cls))
    (hε : (hoMap (sectionsAt U BG (propertyAlgebras P) (openTransport hρX hρXc i)
        (openTransport_hom hρX hρXc i))).map (edgeHom ε) ≫ a' ≫ arrowClassOf ψ hη = a)
    (A : P.FullSubcategory) (S : PointLift A.1 BG ψ hρX) (hS : IsUniformLift G L cls A S)
    (g : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌)
    (hg : IsChartFamily A.1 i BG ψ ρX hρX S.value S.valueClass
      (openTransport hρX hρXc i) (openTransport_hom hρX hρXc i) g) :
    ∃ δ : SSet.Edge g₀ g,
      (indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i A.1))
          (atObject_bundleAlgebras A.1 rfl)).app _ δ.edge =
        (indexFamilies U BG (atObject A) (atObject_propertyAlgebras A)).app _ ε.edge := by
  have := animatedAlgebras.quasicategory k
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  subst hη₀
  let ρ := openTransport hρX hρXc i
  let hρ := openTransport_hom hρX hρXc i
  have hρc := constTriple_openTransport hρX hρXc i
  let R := propertyRestrict P i
  let r := propertyAlgebras P
  have hR : R ⋙ bundleAlgebras U H = r := propertyRestrict_algebras i
  let s : (ValueSpace U BG (bundleAlgebras U H)) _⦋0⦌ :=
    TorsorValues.point ψ (connectionTorsors k H U) connectionTorsors_forget
  let Gi := openTorsors P i
  let Ti := restrictedTorsors P i
  let η : Gi ⟶ Ti := Functor.whiskerLeft (P.ι.prod (𝟭 _)) (restrictAlong i)
  let b := a' ≫ arrowClassOf ψ hη
  have s₁ := square_app_vertex
    (restrictFamilies_sectionsAt BG r ρX hρX i (openTransport_chartDeRhamMap hρX hρXc i)
      (hρ' := hρ)) (classifiedValue f)
  have s₂ := square_app_vertex (indexFamilies_sectionsAt U BG ρ hρ R hR) g₀
  have t₁ : TorsorValues.point ψ Gi hGi = (restrictValues BG r i).app _
      (TorsorValues.point ψ (propertyTorsors P) (propertyTorsors_forget P)) :=
    point_restrictValues i _ _ _
  have t₂ : TorsorValues.point ψ Ti hTi = (indexValues U BG R hR).app _ s :=
    point_indexValues R hR _ _ _
  obtain ⟨hgy, dA, hdA⟩ := hg
  have hb := atObject_bundleAlgebras A.1 (B := LocalSystemPoint.restrictObj i A.1) rfl
  have hA := atObject_propertyAlgebras A
  have hAR : atObject A ⋙ R = atObject (LocalSystemPoint.restrictObj i A.1) :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      (R.map_id A).trans ((id_eq_eqToHom_comp rfl rfl).trans
        (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  have : Fibration (indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i A.1)) hb) :=
    (localSystems U BG).property.fibration_precomp
      (nerveMap (atObject (LocalSystemPoint.restrictObj i A.1)))
      (TorsorValues.nerveMap_index_comp (atObject (LocalSystemPoint.restrictObj i A.1)) hb)
  have h₀ : (indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i A.1)) hb).app _ g₀ =
      (indexFamilies U BG (atObject A) hA).app _ ((indexFamilies U BG R hR).app _ g₀) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (indexFamilies_indexFamilies (U := U) BG (bundleAlgebras U H) R hR (atObject A) hA
        (atObject (LocalSystemPoint.restrictObj i A.1)) hb hAR) _) g₀).symm
  have h₁ : (indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i A.1)) hb).app _ g =
      (indexFamilies U BG (atObject A) hA).app _
        ((restrictFamilies BG r i).app _ (classifiedValue f)) := by
    rw [hgy, hS.value_eq]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (restrictFamilies_indexFamilies BG r i (atObject A) hA) _) (classifiedValue f)).symm
  have hTA : ((atObject A).prod (𝟭 _) ⋙ Ti) ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A.1) (ReductionPoint.forget U) :=
    (congrArg ((atObject A).prod (𝟭 _) ⋙ ·) hTi).trans
      (congrArg (fun E : OnePoint.{u} ⥤ _ => familyValues E (ReductionPoint.forget U)) hA)
  have hT : TorsorValues.point ψ ((atObject A).prod (𝟭 _) ⋙ Ti) hTA =
      TorsorValues.point ψ (inverseTorsors A.1 i) (inverseTorsors_forget A.1 i) :=
    point_congr (congrArg
      (fun E : OnePoint.{u} ⥤ _ => E.prod (𝟭 _) ⋙ connectionTorsors k H U) hAR)
  have vT : (indexValues U BG (atObject A) hA).app _ (TorsorValues.point ψ Ti hTi) =
      TorsorValues.point ψ (inverseTorsors A.1 i) (inverseTorsors_forget A.1 i) :=
    (point_indexValues (atObject A) hA _ hTi hTA).symm.trans hT
  have hs : (indexValues U BG (atObject (LocalSystemPoint.restrictObj i A.1)) hb).app _ s =
      (indexValues U BG (atObject A) hA).app _ (TorsorValues.point ψ Ti hTi) :=
    (point_indexValues _ hb _ _ _).symm.trans vT.symm
  refine exists_edge_with_image
    (Φ := sectionsAt U BG (bundleAlgebras U H) ρ hρ) (Φ₂ := sectionsAt U BG r ρ hρ)
    (P := indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i A.1)) hb)
    (P₂ := indexFamilies U BG (atObject A) hA)
    (indexFamilies_sectionsAt U BG ρ hρ _ hb)
    (indexFamilies_sectionsAt U BG ρ hρ _ hA)
    (isWeakEquivalence_sectionsAt BG _ ρ hρ hρc)
    (isWeakEquivalence_sectionsAt BG _ ρ hρ hρc) h₀ h₁ ε d dA a b hε hs ?_ ?_
  · exact ((map_heq_map_of_heq (hoMap (indexValues U BG (atObject A) hA)) (congrArg hoVertex s₂)
      (congrArg hoVertex t₂) ha).trans (Functor.hcongr_hom ((hoMap_comp _ _).symm.trans
        (congrArg hoMap (indexValues_indexValues (U := U) BG (bundleAlgebras U H) R hR (atObject A)
          hA (atObject (LocalSystemPoint.restrictObj i A.1)) hb hAR))) d)).symm
  have sA := square_app_vertex (restrictFamilies_sectionsAt BG (pointAlgebra A.1) ρX hρX i
    (openTransport_chartDeRhamMap hρX hρXc i) (hρ' := hρ)) S.value
  have tA : TorsorValues.point ψ (imageTorsors A.1 i) (imageTorsors_forget A.1 i) =
      (restrictValues BG (pointAlgebra A.1) i).app _ (TorsorValues.point ψ
        ((atObject A.1).prod (𝟭 _) ⋙ connectionTorsors k H X)
        (rfl : _ = familyValues (pointAlgebra A.1) (ReductionPoint.forget X))) :=
    Subtype.ext rfl
  obtain ⟨a₀, ha₀⟩ := exists_heq_hom (congrArg hoVertex sA) (congrArg hoVertex tA)
    ((hoMap (restrictValues BG (pointAlgebra A.1) i)).map S.valueClass)
  refine (hdA a₀ ha₀).trans ((heq_of_eq ((hoMap (indexValues U BG (atObject A) hA)).map_comp a'
    (arrowClassOf ψ hη))).trans ?_).symm
  have sX := square_app_vertex
    (indexFamilies_sectionsAt X BG ρX hρX (atObject A) hA) (classifiedValue f)
  have vA : (indexValues U BG (atObject A) hA).app _
      ((sectionsAt U BG r ρ hρ).app _ ((restrictFamilies BG r i).app _ (classifiedValue f))) =
        (sectionsAt U BG (pointAlgebra A.1) ρ hρ).app _
          ((restrictFamilies BG (pointAlgebra A.1) i).app _ S.value) := by
    rw [hS.value_eq]
    refine (square_app_vertex (indexFamilies_sectionsAt U BG ρ hρ (atObject A) hA) _).symm.trans
      (congrArg _ ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (restrictFamilies_indexFamilies BG r i (atObject A) hA) _) (classifiedValue f)
  have vG : (indexValues U BG (atObject A) hA).app _ (TorsorValues.point ψ Gi hGi) =
      TorsorValues.point ψ (imageTorsors A.1 i) (imageTorsors_forget A.1 i) :=
    (point_indexValues (atObject A) hA _ hGi (imageTorsors_forget A.1 i)).symm.trans
      (point_congr rfl)
  refine heq_comp (congrArg hoVertex vA) (congrArg hoVertex vG) (congrArg hoVertex vT) ?_ ?_
  · refine (map_heq_map_of_heq (hoMap (indexValues U BG (atObject A) hA)) (congrArg hoVertex s₁)
      (congrArg hoVertex t₁) ha').trans ((Functor.hcongr_hom (((hoMap_comp _ _).symm.trans
        (congrArg hoMap (restrictValues_indexValues BG r i (atObject A) hA))).trans
          (hoMap_comp _ _)) cls).trans (HEq.trans ?_ ha₀.symm))
    have tX : (indexValues X BG (atObject A) hA).app _
        (TorsorValues.point ψ (propertyTorsors P) (propertyTorsors_forget P)) =
          TorsorValues.point ψ ((atObject A.1).prod (𝟭 _) ⋙ connectionTorsors k H X)
            (rfl : _ = familyValues (pointAlgebra A.1) (ReductionPoint.forget X)) :=
      Subtype.ext rfl
    have vX : (indexValues X BG (atObject A) hA).app _
        ((sectionsAt X BG r ρX hρX).app _ (classifiedValue f)) =
          (sectionsAt X BG (pointAlgebra A.1) ρX hρX).app _ S.value := by
      rw [hS.value_eq]
      exact sX.symm
    exact map_heq_map_of_heq (hoMap (restrictValues BG (pointAlgebra A.1) i))
      (congrArg hoVertex vX) (congrArg hoVertex tX) hS.valueClass_heq.symm
  · refine (map_arrowClassOf ψ ((atObject A).prod (𝟭 _))
      (D' := familyValues (pointAlgebra A.1) (ReductionPoint.forget U))
      (D := familyValues r (ReductionPoint.forget U))
      (congrArg (fun E : OnePoint.{u} ⥤ _ => familyValues E (ReductionPoint.forget U)) hA :)
      hη rfl rfl).trans ?_
    refine arrowClassOf_heq ψ _ _ rfl ?_ fun z => ?_
    · exact congrArg (fun E : OnePoint.{u} ⥤ _ => E.prod (𝟭 _) ⋙ connectionTorsors k H U) hAR
    · rw [restrictAtObject_app]
      rfl


/-- **One family of all bundles on the open and one edge to the restricted family**, through
which every family at a uniform lift goes. -/
theorem exists_uniform_edges :
    ∃ (g₀ : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌)
      (ε : SSet.Edge
        ((indexFamilies U BG (propertyRestrict P i) (propertyRestrict_algebras i)).app _ g₀)
        ((restrictFamilies BG (propertyAlgebras P) i).app _ (classifiedValue f))),
      ∀ (A : P.FullSubcategory) (S : PointLift A.1 BG ψ hρX), IsUniformLift G L cls A S →
        ∀ g, IsChartFamily A.1 i BG ψ ρX hρX S.value S.valueClass
          (openTransport hρX hρXc i) (openTransport_hom hρX hρXc i) g →
          ∃ δ : SSet.Edge g₀ g,
            (indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i A.1))
                (atObject_bundleAlgebras A.1 rfl)).app _ δ.edge =
              (indexFamilies U BG (atObject A) (atObject_propertyAlgebras A)).app _ ε.edge := by
  have := animatedAlgebras.quasicategory k
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  let ρ := openTransport hρX hρXc i
  let hρ := openTransport_hom hρX hρXc i
  have hρc := constTriple_openTransport hρX hρXc i
  let R := propertyRestrict P i
  let r := propertyAlgebras P
  have hR : R ⋙ bundleAlgebras U H = r := propertyRestrict_algebras i
  -- the family on the open
  let s : (ValueSpace U BG (bundleAlgebras U H)) _⦋0⦌ :=
    TorsorValues.point ψ (connectionTorsors k H U) connectionTorsors_forget
  have hΦ := isWeakEquivalence_sectionsAt BG (bundleAlgebras U H) ρ hρ hρc
  obtain ⟨z, hz⟩ := hΦ.bijective_mapπ₀.2 (SSet.π₀.mk s)
  obtain ⟨g₀, rfl⟩ := SSet.π₀.mk_surjective z
  rw [SSet.mapπ₀_mk] at hz
  obtain ⟨d⟩ := π₀_mk_eq_iff_nonempty_hom.1 hz
  -- the classes over the bundles of the property
  let Gi : P.FullSubcategory × ReductionPoint U ⥤ LocallyTrivialTorsor k H :=
    (𝟭 _).prod (ReductionPoint.map i) ⋙ propertyTorsors P
  let Ti : P.FullSubcategory × ReductionPoint U ⥤ LocallyTrivialTorsor k H :=
    R.prod (𝟭 _) ⋙ connectionTorsors k H U
  have hGi : Gi ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U) := rfl
  have hTi : Ti ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U) := rfl
  let η : Gi ⟶ Ti := Functor.whiskerLeft (P.ι.prod (𝟭 _)) (restrictAlong i)
  have hη : TorsorValues.IsOverId hGi hTi η :=
    (isOverId_restrictAlong i rfl rfl).whiskerLeft (P.ι.prod (𝟭 _)) hGi hTi
  have s₁ := square_app_vertex
    (restrictFamilies_sectionsAt BG r ρX hρX i (openTransport_chartDeRhamMap hρX hρXc i)
      (hρ' := hρ)) (classifiedValue f)
  have s₂ := square_app_vertex (indexFamilies_sectionsAt U BG ρ hρ R hR) g₀
  have t₁ : TorsorValues.point ψ Gi hGi = (restrictValues BG r i).app _
      (TorsorValues.point ψ (propertyTorsors P) (propertyTorsors_forget P)) :=
    point_restrictValues i _ _ _
  have t₂ : TorsorValues.point ψ Ti hTi = (indexValues U BG R hR).app _ s :=
    point_indexValues R hR _ _ _
  obtain ⟨a', ha'⟩ := exists_heq_hom (congrArg hoVertex s₁) (congrArg hoVertex t₁)
    ((hoMap (restrictValues BG r i)).map cls)
  obtain ⟨a, ha⟩ := exists_heq_hom (congrArg hoVertex s₂) (congrArg hoVertex t₂)
    ((hoMap (indexValues U BG R hR)).map d)
  let b := a' ≫ arrowClassOf ψ hη
  have := isIso_hom b
  let γ : hoVertex ((sectionsAt U BG r ρ hρ).app _ ((indexFamilies U BG R hR).app _ g₀)) ⟶
      hoVertex ((sectionsAt U BG r ρ hρ).app _
        ((restrictFamilies BG r i).app _ (classifiedValue f))) := a ≫ inv b
  have := isEquivalence_hoMap (isWeakEquivalence_sectionsAt BG r ρ hρ hρc)
  obtain ⟨m, hm⟩ := (hoMap (sectionsAt U BG r ρ hρ)).map_surjective
    (X := hoVertex ((indexFamilies U BG R hR).app _ g₀))
    (Y := hoVertex ((restrictFamilies BG r i).app _ (classifiedValue f))) γ
  obtain ⟨ε, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  have hε : (hoMap (sectionsAt U BG r ρ hρ)).map (edgeHom ε) ≫ b = a :=
    (congrArg (· ≫ b) hm).trans ((Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (IsIso.inv_hom_id b)).trans (Category.comp_id _)))
  exact ⟨g₀, ε, fun A S hS g hg =>
    exists_edge_at_lift hρXc i g₀ d ε hη rfl a ha a' ha' hε A S hS g hg⟩

end LanglandsSpectral

end

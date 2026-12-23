import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.UniversalMapFullyFaithful
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuotientStackAtlas
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassicalPointsClasses
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductDetection

/-!
# The points of a quotient of a scheme in its stack

For a smooth affine group acting on the points of a scheme, a fibred model of the quotient stack
has as fibre over the trivial torsor the stack of the scheme.  So the map from the points of the
quotient prestack is bijective on classes of maps of points: maps of torsors lift uniquely, and
maps over the identity torsor are maps of points of the scheme.

## Main results

* `LanglandsSpectral.isUniversalMapTo_schemeFibreMap`: the fibre is the stack of the scheme.
* `LanglandsSpectral.isFullyFaithful_quotientFibreMap`: it contains the points of the functor.
* `LanglandsSpectral.exists_homotopyHom_imageEdge_eq_quotient`,
  `LanglandsSpectral.imageEdge_injective_quotient`: bijectivity on classes.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : ActedFunctor (affineGroupFunctor k H)}
  {BG W : DerivedGeometry.Prestack k} [Quasicategory BG.obj.left]
  (η : classifyingPoints k H ⟶ BG.obj)
  (φ : W.obj ⟶ BG.obj)

/-- The fibre of a model of the quotient stack over the trivial torsor, over animated algebras. -/
abbrev modelFibre (hφ : leftFibrations φ.left) : DerivedGeometry.Prestack k :=
  ⟨Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
      sliceEnd (torsorVertex H η) ≫ BG.obj.hom),
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) φ.left _ hφ)
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
        (leftFibrations_sliceEnd _) BG.property)⟩

variable {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W.obj}
  (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left) (hφ : leftFibrations φ.left)
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (α : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- The points of the scheme in the fibre. -/
abbrev schemeFibreMap : (schemeOrdinaryPoints k).obj X ⟶ (modelFibre η φ hφ).obj :=
  ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.inv) ≫
    quotientFibreMap η η' φ hfac

omit [CharZero k] in
/-- An isomorphism of functors of points is one of their points over animated algebras. -/
theorem isIso_animatedPointsMap_ofFunctorMap :
    IsIso (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.inv)) :=
  ⟨ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.hom),
    by
      change ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap
        (α.inv ≫ α.hom)) = _
      rw [α.inv_hom_id]; rfl,
    by
      change ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap
        (α.hom ≫ α.inv)) = _
      rw [α.hom_inv_id]; rfl⟩

variable [Algebra.Smooth k H] (hη : IsClassifyingStack k H η)
  (hη' : IsUniversalMapTo IsDerivedStack η')

include hη hη' in
/-- **The fibre over the trivial torsor is the stack of the scheme.** -/
theorem isUniversalMapTo_schemeFibreMap :
    IsUniversalMapTo IsDerivedStack (schemeFibreMap η φ hfac hφ α) := by
  have huniv := isUniversalMapTo_quotientFibreMap η φ hfac hη.2.1 hη' hφ
    (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_torsorVertex
      (isEquivalence_toAnimated (k := k)) η hη.2.1 V hV)
    (fun R => isInitialOver_torsorArrows_of_finiteType hη R)
  let ψ : (schemeOrdinaryPoints k).obj X ⟶ (ClassicalPrestack.ofFunctor A.space).animatedPoints :=
    ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.inv)
  have : IsIso ψ := isIso_animatedPointsMap_ofFunctorMap (k := k) α
  exact ⟨huniv.1, huniv.2.1, fun V hV hPV =>
    (isLocalAlong_of_isIso hV ψ).comp (huniv.2.2 V hV hPV)⟩

include hφ hη hη' in
/-- **The fibre contains the points of the functor fully faithfully.** -/
theorem isFullyFaithful_quotientFibreMap (α : A.space ≅ (Scheme.schemePoints
    (CommRingCat.of k)).obj X) :
    InfinityCat.IsFullyFaithful (quotientFibreMap η η' φ hfac).left := by
  have := animatedAlgebras.quasicategory k
  let P := modelFibre η φ hφ
  let G := animatedAlgebras.ofAlgebraFunctor k
  let ηP := schemeFibreMap η φ hfac hφ α
  have : Quasicategory P.obj.left := quasicategory_of_leftFibrations P.property
  have hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints ηP) :=
    isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated (k := k)) ηP
      (isUniversalMapTo_schemeFibreMap η φ hfac hφ α hη hη')
  have : Quasicategory (classicalPoints P.obj).left := hcl.2.1
  have : Quasicategory (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) :=
    hcl.1
  have : Quasicategory (pullback P.obj.hom G : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (MorphismProperty.pullback_snd
      (P := leftHornInclusions.rlp) P.obj.hom G P.property)
  let i := (isPullback_fibreProduct P.obj.hom G).isoPullback
  have : Quasicategory (DerivedGeometry.fibreProduct P.obj.hom G : SSet.{u + 1}) :=
    ‹Quasicategory (classicalPoints P.obj).left›
  have hi := InfinityCat.isFullyFaithful_comp_of_quasicategory
    (InfinityCat.IsEquivalence.isFullyFaithful_mapSpace (isEquivalence_of_isIso i.hom))
    (InfinityCat.isFullyFaithful_pullback_fst P.property
      (DerivedGeometry.isFullyFaithful_ofAlgebraFunctor k))
  have hP := InfinityCat.isFullyFaithful_comp_of_quasicategory
    (InfinityCat.IsEquivalence.isFullyFaithful_mapSpace hcl) hi
  have e : schemeOnClassicalPoints ηP ≫ i.hom ≫ pullback.fst P.obj.hom G = ηP.left := by
    refine (congrArg (schemeOnClassicalPoints ηP ≫ ·)
      (IsPullback.isoPullback_hom_fst _)).trans ?_
    rfl
  replace hP : InfinityCat.IsFullyFaithful ηP.left :=
    (congrArg InfinityCat.IsFullyFaithful e).mp hP
  have := isIso_animatedPointsMap_ofFunctorMap (k := k) α
  let ψ := (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.inv)).left
  have : IsIso ψ := (Over.forget _).map_isIso
    (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.inv))
  have : Quasicategory (ClassicalPrestack.ofFunctor A.space).animatedPoints.left :=
    inferInstanceAs (Quasicategory (nerve (ClassicalPrestack.ofFunctor A.space).obj))
  have : Quasicategory (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X)).animatedPoints.left := hcl.1
  have h := InfinityCat.isFullyFaithful_comp_of_quasicategory
    (InfinityCat.IsEquivalence.isFullyFaithful_mapSpace (isEquivalence_of_isIso (inv ψ))) hP
  rwa [show inv ψ ≫ ηP.left = (quotientFibreMap η η' φ hfac).left from
    (IsIso.inv_comp_eq ψ).2 rfl] at h

omit [Algebra.Smooth k H] [CharZero k] [Quasicategory BG.obj.left] in
include hfac in
/-- The image of a map of points in the classifying stack. -/
theorem app_imageEdge {b b' : A.QuotientPoint} (m : b ⟶ b') :
    φ.left.app _ (imageEdge (P := ClassicalPrestack.quotient A) η' m).edge =
      (imageEdge (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η
        (A.torsorFunctor.map m)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋1⦌)) (nerve.edgeMk m).edge).trans
    (congrArg (η.left.app (op ⦋1⦌))
      (show (nerveMap A.torsorFunctor).app (op ⦋1⦌) (nerve.edgeMk m).edge =
        (nerve.edgeMk (A.torsorFunctor.map m)).edge from
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

omit [Algebra.Smooth k H] [CharZero k] [Quasicategory BG.obj.left] in
include hfac in
/-- The image of a point in the classifying stack. -/
theorem app_imagePoint (b : A.QuotientPoint) :
    φ.left.app _ (imagePoint (P := ClassicalPrestack.quotient A) η' b) =
      imagePoint (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η
        (A.torsorFunctor.obj b) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋0⦌)) (nerveEquiv.symm b)).trans
    (congrArg (η.left.app (op ⦋0⦌))
      (show (nerveMap A.torsorFunctor).app (op ⦋0⦌) (nerveEquiv.symm b) =
        nerveEquiv.symm (A.torsorFunctor.obj b) from ComposableArrows.ext₀ rfl))

omit [Quasicategory BG.obj.left] in
include hη in
/-- The classifying map is fully faithful. -/
theorem isFullyFaithful_classifyingMap : InfinityCat.IsFullyFaithful η.left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations BG.property
  exact isFullyFaithful_of_hasUniversalLoops η (isEquivalence_toAnimated (k := k)) BG.property
    (hasUniversalLoops_of_isInitialOver_torsorArrows η
      (fun R => isInitialOver_torsorArrows_of_finiteType hη R))

omit [Quasicategory BG.obj.left] in
include hfac hη in
/-- **The points of the quotient map faithfully to its stack.** -/
theorem imageEdge_injective_quotient [Quasicategory W.obj.left] {b b' : A.QuotientPoint}
    (m m' : b ⟶ b')
    (he : homotopyHom (imageEdge (P := ClassicalPrestack.quotient A) η' m) =
      homotopyHom (imageEdge (P := ClassicalPrestack.quotient A) η' m')) : m = m' := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations BG.property
  have key : ∀ n : b ⟶ b', homotopyHom
      (((imageEdge (P := ClassicalPrestack.quotient A) η' n).map φ.left).ofEq
        (app_imagePoint η φ hfac b) (app_imagePoint η φ hfac b')) =
      homotopyHom (imageEdge (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η
        (A.torsorFunctor.map n)) := fun n =>
    congrArg homotopyHom (SSet.Edge.ext (app_imageEdge η φ hfac n))
  have hmap : ∀ {x y : W.obj.left _⦋0⦌} {x' y' : BG.obj.left _⦋0⦌} (f g : SSet.Edge x y)
      (hx : φ.left.app _ x = x') (hy : φ.left.app _ y = y'), homotopyHom f = homotopyHom g →
      homotopyHom ((f.map φ.left).ofEq hx hy) = homotopyHom ((g.map φ.left).ofEq hx hy) := by
    intro x y x' y' f g hx hy h
    subst hx hy
    exact congrArg (Truncated.mapHomotopyCategory ((truncation 2).map φ.left)).map h
  have ht : A.torsorFunctor.map m = A.torsorFunctor.map m' :=
    imageEdge_injective (P := ClassicalPrestack.classifying (affineGroupFunctor k H))
      (isFullyFaithful_classifyingMap η hη) _ _
      ((key m).symm.trans ((hmap _ _ _ _ he).trans (key m')))
  exact ActedFunctor.QuotientPoint.Hom.ext
    (congrArg (fun (F : A.torsorFunctor.obj b ⟶ A.torsorFunctor.obj b') => F.base) ht)
    (congrArg (fun (F : A.torsorFunctor.obj b ⟶ A.torsorFunctor.obj b') => F.elem) ht)

omit [Quasicategory BG.obj.left] in
include hfac hφ hη hη' in
/-- **The points of the quotient of a scheme map fully to its stack.** -/
theorem exists_homotopyHom_imageEdge_eq_quotient (α : A.space ≅ (Scheme.schemePoints
    (CommRingCat.of k)).obj X) [Quasicategory W.obj.left] {b b' : A.QuotientPoint}
    (e : SSet.Edge (imagePoint (P := ClassicalPrestack.quotient A) η' b)
      (imagePoint (P := ClassicalPrestack.quotient A) η' b')) :
    ∃ m : b ⟶ b',
      homotopyHom (imageEdge (P := ClassicalPrestack.quotient A) η' m) = homotopyHom e := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations BG.property
  let v := torsorVertex H η
  let σ := sliceEnd v
  -- the map of trivial torsors, lifted to a map of points
  let e₀ := (e.map φ.left).ofEq (app_imagePoint η φ hfac b) (app_imagePoint η φ hfac b')
  obtain ⟨m₀, hm₀⟩ := exists_homotopyHom_imageEdge_eq
    (P := ClassicalPrestack.classifying (affineGroupFunctor k H))
    (isFullyFaithful_classifyingMap η hη) e₀
  let b₁ : A.QuotientPoint :=
    ⟨b'.base, A.act b'.base m₀.elem (A.space.map m₀.base b.point)⟩
  let m₁ : b ⟶ b₁ := ⟨m₀.base, m₀.elem, rfl⟩
  have hm₁ : φ.left.app _ (imageEdge (P := ClassicalPrestack.quotient A) η' m₁).edge =
      (imageEdge (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η m₀).edge :=
    app_imageEdge η φ hfac m₁
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff
    (imageEdge (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η m₀)
    (SSet.Edge.id _) e₀).2 ((congrArg (_ ≫ ·)
      (SSet.Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans hm₀))
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hφ.exists_triangle
    (imageEdge (P := ClassicalPrestack.quotient A) η' m₁).edge e.edge t.simplex
    ((imageEdge (P := ClassicalPrestack.quotient A) η' m₁).src_eq.trans e.src_eq.symm)
    (t.d₂.trans hm₁.symm) t.d₁
  let d : SSet.Edge (imagePoint (P := ClassicalPrestack.quotient A) η' b₁)
      (imagePoint (P := ClassicalPrestack.quotient A) η' b') :=
    SSet.Edge.mk (W.obj.left.δ 0 τ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
        ((congrArg (W.obj.left.δ 0) hτ₂).trans
          (imageEdge (P := ClassicalPrestack.quotient A) η' m₁).tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
        ((congrArg (W.obj.left.δ 0) hτ₁).trans e.tgt_eq))
  have hφd : φ.left.app _ d.edge = (SSet.Edge.id (imagePoint
      (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η
        (A.torsorFunctor.obj b'))).edge :=
    (δ_naturality_apply φ.left 0 τ).trans ((congrArg (BG.obj.left.δ 0) hτ).trans t.d₀)
  -- the vertical part is a map of points of the scheme
  let y₁ : A.space.Elements := A.space.elementsMk b'.base b₁.point
  let y' : A.space.Elements := A.space.elementsMk b'.base b'.point
  let F := quotientFibreMap η η' φ hfac
  have : Quasicategory (pullback φ.left σ : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (modelFibre η φ hφ).property
  have : Quasicategory (Over.mk (pullback.snd φ.left σ ≫ σ ≫ BG.obj.hom)).left :=
    quasicategory_of_leftFibrations (modelFibre η φ hφ).property
  let w := (torsorSlice H η).app (op ⦋0⦌)
    (nerveEquiv.symm (⟨b'.base, (1 : (affineGroupFunctor k H).obj b'.base)⟩ : Translation k H))
  have hFfst : F.left ≫ pullback.fst φ.left σ = nerveMap A.atlasFunctor ≫ η'.left :=
    pullback.lift_fst _ _ _
  have hFsnd : F.left ≫ pullback.snd φ.left σ = nerveMap A.unitPoint ≫ torsorSlice H η :=
    pullback.lift_snd _ _ _
  have hF₁ : ∀ y : A.space.Elements,
      (pullback.fst φ.left σ).app _ (imagePoint (P := ClassicalPrestack.ofFunctor A.space) F y) =
        imagePoint (P := ClassicalPrestack.quotient A) η' (A.atlasFunctor.obj y) := fun y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hFfst (op ⦋0⦌))
      (nerveEquiv.symm y)).trans (congrArg (η'.left.app (op ⦋0⦌))
        (show (nerveMap A.atlasFunctor).app (op ⦋0⦌) (nerveEquiv.symm y) =
          nerveEquiv.symm (A.atlasFunctor.obj y) from ComposableArrows.ext₀ rfl))
  have hF₂ : ∀ y : A.space.Elements,
      (pullback.snd φ.left σ).app _ (imagePoint (P := ClassicalPrestack.ofFunctor A.space) F y) =
        (torsorSlice H η).app (op ⦋0⦌) (nerveEquiv.symm (A.unitPoint.obj y)) := fun y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hFsnd (op ⦋0⦌))
      (nerveEquiv.symm y)).trans (congrArg ((torsorSlice H η).app (op ⦋0⦌))
        (show (nerveMap A.unitPoint).app (op ⦋0⦌) (nerveEquiv.symm y) =
          nerveEquiv.symm (A.unitPoint.obj y) from ComposableArrows.ext₀ rfl))
  have hσw : σ.app _ w = imagePoint
      (P := ClassicalPrestack.classifying (affineGroupFunctor k H)) η
        (A.torsorFunctor.obj b') :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (torsorSlice_sliceEnd H η) (op ⦋0⦌)) _).trans
      (congrArg (η.left.app (op ⦋0⦌))
        (show (nerveMap (Translation.forgetPoint k H)).app (op ⦋0⦌) (nerveEquiv.symm _) =
          nerveEquiv.symm (A.torsorFunctor.obj b') from ComposableArrows.ext₀ rfl))
  obtain ⟨E, hE, -⟩ := SSet.exists_pullback_edge_components φ.left σ
    (v := imagePoint (P := ClassicalPrestack.ofFunctor A.space) F y₁)
    (w := imagePoint (P := ClassicalPrestack.ofFunctor A.space) F y')
    (d.ofEq (hF₁ y₁).symm (hF₁ y').symm) ((SSet.Edge.id w).ofEq (hF₂ y₁).symm (hF₂ y').symm)
    (hφd.trans ((σ_naturality_apply σ 0 w).trans (congrArg (BG.obj.left.σ 0) hσw)).symm)
  obtain ⟨μ, hμ⟩ := exists_homotopyHom_imageEdge_eq (P := ClassicalPrestack.ofFunctor A.space)
    (η := F) (isFullyFaithful_quotientFibreMap η φ hfac hφ hη hη' α) E
  have hEd : (E.map (pullback.fst φ.left σ)).ofEq (hF₁ y₁) (hF₁ y') = d := SSet.Edge.ext hE
  have hμ' : ((imageEdge (P := ClassicalPrestack.ofFunctor A.space) F μ).map
      (pullback.fst φ.left σ)).ofEq (hF₁ y₁) (hF₁ y') =
        imageEdge (P := ClassicalPrestack.quotient A) η' (A.atlasFunctor.map μ) := SSet.Edge.ext <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app hFfst (op ⦋1⦌))
      (nerve.edgeMk μ).edge).trans (congrArg (η'.left.app (op ⦋1⦌))
        (show (nerveMap A.atlasFunctor).app (op ⦋1⦌) (nerve.edgeMk μ).edge =
          (nerve.edgeMk (A.atlasFunctor.map μ)).edge from
          ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hmap : ∀ {x y : (pullback φ.left σ : SSet.{u + 1}) _⦋0⦌} {x' y' : W.obj.left _⦋0⦌}
      (f g : SSet.Edge x y) (hx : (pullback.fst φ.left σ).app _ x = x')
      (hy : (pullback.fst φ.left σ).app _ y = y'), homotopyHom f = homotopyHom g →
      homotopyHom ((f.map (pullback.fst φ.left σ)).ofEq hx hy) =
        homotopyHom ((g.map (pullback.fst φ.left σ)).ofEq hx hy) := by
    intro x y x' y' f g hx hy h
    subst hx hy
    exact congrArg (Truncated.mapHomotopyCategory
      ((truncation 2).map (pullback.fst φ.left σ))).map h
  have hd : homotopyHom (imageEdge (P := ClassicalPrestack.quotient A) η'
      (A.atlasFunctor.map μ)) = homotopyHom d :=
    (congrArg homotopyHom hμ').symm.trans
      ((hmap _ _ (hF₁ y₁) (hF₁ y') hμ).trans (congrArg homotopyHom hEd))
  refine ⟨m₁ ≫ A.atlasFunctor.map μ, ?_⟩
  refine (homotopyHom_imageEdge_comp (P := ClassicalPrestack.quotient A) η' m₁
    (A.atlasFunctor.map μ)).trans ((congrArg (_ ≫ ·) hd).trans ?_)
  exact (TwoCells.nonempty_compStruct_iff _ d e).1
    ⟨SSet.Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩

end LanglandsSpectral

end

import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.DiagramClasses
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionModelsMoore
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Diagrams of extensions as resolved diagrams of dg algebras

A natural family of exact models of the extensions of a diagram of simplicial modules makes the
diagram of extensions, among animated algebras, naturally equivalent to the resolved diagram of
the models.

## Main results

* `LanglandsSpectral.areNaturallyEquivalent_productDiagrams`.
* `LanglandsSpectral.areNaturallyEquivalent_extensionsDiagram_resolvedDiagram`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {J : Type} [SmallCategory J]

/-- A small diagram of strict diagrams, among animated algebras. -/
abbrev productDiagramMap (F : J ⥤ ProductDiagram k) :
    nerve (AsSmall.{u + 1} J) ⟶ animatedAlgebras k :=
  nerveMap (AsSmall.down ⋙ F ⋙ AsSmall.up) ≫ nerveOfAsSmall _ ≫ ProductDiagram.toAnimated k

/-- A diagram followed by two functors, on the nerves of small categories. -/
theorem nerveMap_asSmall_comp_comp {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] (S : J ⥤ A) (F : A ⥤ B) (G : B ⥤ C) {Z : SSet.{u + 1}} (c : nerve C ⟶ Z) :
    (nerveMap (AsSmall.down.{0, 0, u + 1} ⋙ S ⋙ AsSmall.up) ≫ nerveOfAsSmall _) ≫
        nerveMap F ≫ nerveMap G ≫ c =
      nerveMap (AsSmall.down ⋙ (S ⋙ F ⋙ G) ⋙ AsSmall.up) ≫ nerveOfAsSmall _ ≫ c :=
  rfl

/-- **Pointwise homotopy equivalences give natural equivalences.** -/
theorem areNaturallyEquivalent_productDiagrams {F F' : J ⥤ ProductDiagram k} (α : F ⟶ F')
    (hα : ∀ j, ProductDiagram.weakEquivalences k (α.app j)) :
    AreNaturallyEquivalent (productDiagramMap F) (productDiagramMap F') := by
  have := animatedAlgebras.quasicategory k
  let β : AsSmall.down ⋙ F ⋙ AsSmall.up ⟶ AsSmall.down ⋙ F' ⋙ AsSmall.up :=
    Functor.whiskerLeft AsSmall.down (Functor.whiskerRight α AsSmall.up)
  refine ⟨nerveHomotopy β ≫ nerveOfAsSmall _ ≫ ProductDiagram.toAnimated k, ?_, ?_, fun v => ?_⟩
  · rw [← Category.assoc, ι₀_nerveHomotopy]
  · rw [← Category.assoc, ι₁_nerveHomotopy]
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
    have := isIso_diagramClasses_map _ (hα (AsSmall.down.obj j))
    refine isInvertibleEdge_of_edge_eq ?_
      ((isInvertibleEdge_iff_isIso_class
        ((nerve.edgeMk (α.app (AsSmall.down.obj j))).map (ProductDiagram.toAnimated k))).2 this)
    refine Eq.symm ?_
    show SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
      nerveHomotopy β ≫ nerveOfAsSmall _ ≫ ProductDiagram.toAnimated k) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
    exact congrArg ((ProductDiagram.toAnimated k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Semifree algebras, by their diagrams of points. -/
def semifreeDiagrams : SemifreeObj k ⥤ ProductDiagram k :=
  ObjectProperty.lift _ (semifreePoints k) fun X =>
    ⟨takesToPoint_cyclePoints X.1, takesToProduct_cyclePoints X.1⟩

variable [Algebra ℚ k]

/-- A resolved diagram is the diagram of the points of the resolutions. -/
theorem resolvedDiagram_eq (D : J ⥤ CommDGAlgCat.{u} k) :
    resolvedDiagram D = productDiagramMap (resolvedFunctor D ⋙ semifreeDiagrams) := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
  refine (cancel_mono (animatedAlgebras.ι k)).1 ?_
  ext d x
  let y : (nerve (SemifreeObj k) : SSet.{u + 1}).obj d :=
    (x : ComposableArrows (AsSmall.{u + 1} J) d.unop.len) ⋙ AsSmall.down ⋙ resolvedFunctor D
  refine (congrArg (fun φ => φ.app d y) (ofNerve_toAnimated_ι (k := k))).trans ?_
  exact (congrArg (fun φ => φ.app d (y ⋙ semifreeDiagrams))
    (diagramToAnimated_ι (k := k))).symm

/-- Tuples of cycles are maps out of polynomial algebras. -/
def tuplesToPoints (R : CommDGAlgCat.{u} k) :
    (simplicialPoints k).obj (cycleAlgebra R) ⟶ cyclePoints R where
  app a := ObjectProperty.homMk
    { app := fun l => ↾fun v : Fin a.unop.arity → (cycleAlgebra R).obj l =>
        (MvPolynomial.aeval v : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l)
      naturality := fun l l' θ => by
        ext v
        exact (MvPolynomial.comp_aeval v ((cycleAlgebra R).map θ).hom).symm }
  naturality a b f := by
    refine InducedCategory.hom_ext (NatTrans.ext (funext fun l => ?_))
    ext (v : Fin a.unop.arity → (cycleAlgebra R).obj l)
    refine MvPolynomial.algHom_ext fun i => ?_
    exact MvPolynomial.aeval_X (substTuple f.unop v) i

omit [Algebra ℚ k] in
/-- This comparison is bijective. -/
theorem isIso_tuplesToPoints_app (R : CommDGAlgCat.{u} k) (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    IsIso ((tuplesToPoints R).app a).hom := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  rw [isIso_iff_bijective]
  exact ⟨fun v w h => funext fun i => (MvPolynomial.aeval_X v i).symm.trans
      ((AlgHom.congr_fun h (MvPolynomial.X i)).trans (MvPolynomial.aeval_X w i)),
    fun g => ⟨fun i => DFunLike.coe (F := a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l) g
      (MvPolynomial.X i), MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i⟩⟩

variable {K : CommAlgCat.{u} k} {S : J ⥤ SimplicialObject (ModuleCat.{u} K)}
  {D : J ⥤ CommDGAlgCat.{u} k} (E : ∀ j, ExtensionModel (S.obj j) (D.obj j))
  (hu : ∀ {i j : J} (f : i ⟶ j) (a : K),
    (D.map f).hom.toAlgHom ((E i).unit a).1 = ((E j).unit a).1)
  (hp : ∀ {i j : J} (f : i ⟶ j) (p : ℕ) (c : (mooreChains (S.obj i)).X p),
    (D.map f).hom.toAlgHom ((E i).part p c) =
      (E j).part p ((((normalizedMooreComplex (ModuleCat.{u} K)).map (S.map f)).f p).hom c))

omit [Algebra ℚ k] in
/-- The comparison of tuples and points is natural. -/
theorem cyclePointsMap_tuplesToPoints {R R' : CommDGAlgCat.{u} k} (g : R ⟶ R') :
    (simplicialPoints k).map (cycleAlgebraMap g) ≫ tuplesToPoints R' =
      tuplesToPoints R ≫ cyclePointsMap g := by
  refine NatTrans.ext (funext fun a => InducedCategory.hom_ext (NatTrans.ext (funext fun l => ?_)))
  ext (v : Fin a.unop.arity → (cycleAlgebra R).obj l)
  exact (MvPolynomial.comp_aeval v ((cycleAlgebraMap g).app l).hom).symm

/-- The diagrams of tuples of the extensions. -/
abbrev extensionTuples (S : J ⥤ SimplicialObject (ModuleCat.{u} K)) : J ⥤ ProductDiagram k :=
  S ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K) ⋙
    ProductDiagram.ofSimplicialAlgebra k

omit [Algebra ℚ k] in
/-- The algebras of a diagram, by their diagrams of points. -/
def cycleDiagrams (D : J ⥤ CommDGAlgCat.{u} k) : J ⥤ ProductDiagram k where
  obj j := cycleDiagram (D.obj j)
  map f := cycleDiagramMap (D.map f)
  map_id j := ObjectProperty.hom_ext _
    ((congrArg cyclePointsMap (D.map_id j)).trans (cyclePointsMap_id _))
  map_comp f g := (congrArg cycleDiagramMap (D.map_comp f g)).trans (cycleDiagramMap_comp _ _)

/-- The extensions map to the points of their models. -/
def extensionsToCycles : extensionTuples S ⟶ cycleDiagrams D where
  app j := ObjectProperty.homMk
    ((simplicialPoints k).map (E j).toCycles ≫ tuplesToPoints (D.obj j))
  naturality i j f := ObjectProperty.hom_ext _ (by
    show (simplicialPoints k).map (Functor.whiskerRight (S.map f) (squareZeroOfModule K)) ≫
        (simplicialPoints k).map (E j).toCycles ≫ tuplesToPoints (D.obj j) =
      ((simplicialPoints k).map (E i).toCycles ≫ tuplesToPoints (D.obj i)) ≫
        cyclePointsMap (D.map f)
    rw [← Functor.map_comp_assoc, ExtensionModel.toCycles_naturality (E i) (E j) (S.map f)
      (D.map f) (hu f) (hp f), Functor.map_comp, Category.assoc, Category.assoc,
      cyclePointsMap_tuplesToPoints])

/-- For exact models it is a pointwise homotopy equivalence. -/
theorem weakEquivalences_extensionsToCycles (hE : ∀ j, (E j).IsExact) (j : J) :
    ProductDiagram.weakEquivalences k ((extensionsToCycles E hu hp).app j) := fun a => by
  have h := (((E j).isMooreEquivalence_toCycles (hE j)).powerGroupMap
    (Fin a.unop.arity)).isWeakEquivalence_underlyingSetMap
  have := isIso_tuplesToPoints_app (D.obj j) a
  have := (((extensionTuples S).obj j).obj.obj a).property
  have := (((cycleDiagrams D).obj j).obj.obj a).property
  exact InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence
    (h.comp (HigherCat.isWeakEquivalence_of_isIso ((tuplesToPoints (D.obj j)).app a).hom))

/-- The square of the projections from resolutions, on points. -/
theorem cyclePointsMap_resolutionProj {A B : CommDGAlgCat.{u} k} (g : A ⟶ B) :
    cyclePointsMap (resolutionMap g) ≫ cyclePointsMap (resolutionProj B) =
      cyclePointsMap (resolutionProj A) ≫ cyclePointsMap g :=
  (cyclePointsMap_comp _ _).symm.trans
    ((congrArg cyclePointsMap (resolutionMap_proj g)).trans (cyclePointsMap_comp _ _))

/-- The resolutions map to the algebras. -/
def resolutionsToCycles (D : J ⥤ CommDGAlgCat.{u} k) :
    resolvedFunctor D ⋙ semifreeDiagrams ⟶ cycleDiagrams D where
  app j := ObjectProperty.homMk (cyclePointsMap (resolutionProj (D.obj j)))
  naturality i j f := ObjectProperty.hom_ext _
    ((congrArg (· ≫ cyclePointsMap (resolutionProj (D.obj j)))
    (semifreePoints_homOfMap (X := resolvedAlgebra (D.obj i)) (Y := resolvedAlgebra (D.obj j))
      (resolutionMap (D.map f)))).trans (cyclePointsMap_resolutionProj (D.map f)))

/-- For connective algebras it is a pointwise homotopy equivalence. -/
theorem weakEquivalences_resolutionsToCycles (D : J ⥤ CommDGAlgCat.{u} k) (j : J)
    (hD : ∀ i : ℤ, i < 0 → (D.obj j).obj.deg i = ⊥) :
    ProductDiagram.weakEquivalences k ((resolutionsToCycles D).app j) := fun a =>
  InfinityCat.isHomotopyEquivalence_of_hasLiftingProperty_boundary _
    (hasLiftingProperty_cyclePointsMap _
      (surjective_resolutionProj _ fun i hi _ hx => (Submodule.mem_bot k).1 (hD i hi ▸ hx))
      (resolutionProj_exists_primitive _) a)

include hu hp in
/-- **The diagram of extensions is the resolved diagram of exact models.** -/
theorem areNaturallyEquivalent_extensionsDiagram_resolvedDiagram (hE : ∀ j, (E j).IsExact)
    (hD : ∀ j, ∀ i : ℤ, i < 0 → (D.obj j).obj.deg i = ⊥) :
    AreNaturallyEquivalent (moduleDiagram S ≫ extensionsDiagram K) (resolvedDiagram D) := by
  have := animatedAlgebras.quasicategory k
  have h₁ : moduleDiagram S ≫ extensionsDiagram K = productDiagramMap (extensionTuples S) := by
    show moduleDiagram S ≫ nerveMap _ ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k = _
    rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
    exact nerveMap_asSmall_comp_comp S _ _ _
  rw [h₁, resolvedDiagram_eq]
  exact (areNaturallyEquivalent_productDiagrams _
    (weakEquivalences_extensionsToCycles E hu hp hE)).trans
    (areNaturallyEquivalent_productDiagrams (resolutionsToCycles D)
      fun j => weakEquivalences_resolutionsToCycles D j (hD j)).symm

end LanglandsSpectral

end

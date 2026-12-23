/-
Maps of families of torsors from edges of maps out of a chart.
-/
import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.CurriedSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilyPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified.Families

/-!
# Reduction of families of torsors

An edge of maps out of a chart over the edge of a map of algebras `f : R' → R` gives the sections
of its ends as restrictions of one section over the pushed points of the arrow.  So the families of
torsors of the ends have compatible maps over `f`.

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.exists_baseMap_of_transports`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry.TorsorValues DerivedGeometry.ClassicalPrestack
open LanglandsStatement.ProjectiveLine
open SSet (edgeClass)
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.DeRhamLine.LinePoint

/-- The shape of an arrow. -/
abbrev ArrowShape : Type (u + 1) :=
  ULiftHom.{u} (InducedCategory (Fin 2) (ULift.down.{u + 1, 0} (α := Fin 2)))

/-- An end of the arrow. -/
abbrev arrowEnd (i : Fin 2) : ArrowShape.{u} :=
  ULiftHom.up.obj (ULift.up i : InducedCategory (Fin 2) (ULift.down.{u + 1, 0} (α := Fin 2)))

/-- The position in the arrow. -/
abbrev arrowPosition : ArrowShape.{u} ⥤ Fin 2 :=
  ULiftHom.down ⋙ inducedFunctor _

/-- The arrow. -/
def arrowMap : arrowEnd.{u} 0 ⟶ arrowEnd.{u} 1 :=
  ULiftHom.up.map (InducedCategory.homMk (homOfLE (Fin.zero_le 1)))

/-- The nerve of the shape as an interval. -/
def arrowInterval : (nerve ArrowShape.{u} : SSet.{u + 1}) ⟶ Δ[1] where
  app _ := ↾fun σ ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ arrowPosition.obj (σ.obj i), fun _ _ h ↦
      leOfHom (arrowPosition.map (σ.map (homOfLE h)))⟩)
  naturality _ _ _ := rfl

/-- Transports along equalities there and back cancel. -/
theorem eqToHom_sandwich {C : Type*} [Category C] {X A Y B : C} (h₁ : X = A) (h₂ : A = X)
    (g : X ⟶ Y) (h₃ : Y = B) (h₄ : B = Y) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ g ≫ eqToHom h₃) ≫ eqToHom h₄ = g := by
  subst h₁ h₃
  simp

/-- The ends of the shape are the ends of the interval. -/
theorem arrowInterval_vertex (i : Fin 2) :
    arrowInterval.{u}.app (op ⦋0⦌) (nerveEquiv.symm (arrowEnd.{u} i)) =
      SSet.stdSimplex.obj₀Equiv.{u + 1}.symm i :=
  SSet.stdSimplex.obj₀Equiv.injective
    ((rfl : _ = i).trans (SSet.stdSimplex.obj₀Equiv.{u + 1}.apply_symm_apply i).symm)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  {R' R : CommAlgCat.{u} k} (f : R' ⟶ R)

/-- The diagram of a map of algebras. -/
abbrev arrowAlgebras : ArrowShape.{u} ⥤ CommAlgCat.{u} k :=
  arrowPosition ⋙ ComposableArrows.mk₁ f

/-- The interval carries the edge of a map to its diagram. -/
theorem arrowInterval_edge :
    arrowInterval ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve _) _⦋1⦌) =
      nerveMap (arrowAlgebras f) := by
  ext n σ
  rfl

/-- The interval carries the edge of a map among animated algebras to its diagram. -/
theorem arrowInterval_discreteEdge :
    arrowInterval ≫ SSet.yonedaEquiv.symm (discreteEdge f).edge =
      nerveMap (arrowAlgebras f) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  rw [show (discreteEdge f).edge = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)
    (ComposableArrows.mk₁ f : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋1⦌) from rfl]
  have h := SSet.yonedaEquiv_symm_comp
    (ComposableArrows.mk₁ f : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋1⦌)
    (animatedAlgebras.ofAlgebraFunctor k)
  refine (congrArg (arrowInterval ≫ ·) h.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (arrowInterval_edge f)

/-- The sections at an end of a section over the pushed points. -/
abbrev endSections (i : Fin 2) :
    Sections H (diagramValues hc e (arrowAlgebras f)) ⥤
      Sections H (CategoryTheory.Prod.sectR (arrowEnd.{u} i) E.FullSubcategory ⋙
        diagramValues hc e (arrowAlgebras f)) :=
  restrictSections H _ (CategoryTheory.Prod.sectR (arrowEnd.{u} i) E.FullSubcategory)

/-- The map of torsors along the arrow, at a point. -/
def alongArrow (s : Sections H (diagramValues hc e (arrowAlgebras f))) :
    ((endSections hc e f 0).obj s).toFunctor ⟶ ((endSections hc e f 1).obj s).toFunctor :=
  Functor.whiskerRight
    ({ app := fun z ↦ upSmall.{u}.map ((arrowMap.{u}, 𝟙 (downSmall.{u}.obj z)) :
          (arrowEnd.{u} 0, downSmall.{u}.obj z) ⟶ (arrowEnd.{u} 1, downSmall.{u}.obj z))
       naturality := fun _ _ _ ↦ congrArg upSmall.{u}.map (Prod.ext
         ((Category.id_comp _).trans (Category.comp_id _).symm)
         ((Category.comp_id _).trans (Category.id_comp _).symm)) } :
      downSmall.{u} ⋙ CategoryTheory.Prod.sectR (arrowEnd.{u} 0) E.FullSubcategory ⋙
          upSmall.{u} ⟶
        downSmall.{u} ⋙ CategoryTheory.Prod.sectR (arrowEnd.{u} 1) E.FullSubcategory ⋙
          upSmall.{u}) s.toFunctor

/-- **A section over the arrow gives maps over `f` between the families of its ends.** -/
theorem exists_baseMap_of_iso (s : Sections H (diagramValues hc e (arrowAlgebras f)))
    {S : TorsorFamily H R' E} {S₀ : TorsorFamily H R E}
    (i : (TorsorFamily.toSmallSection H R' E).obj S ⟶ (endSections hc e f 0).obj s)
    (i₀ : (endSections hc e f 1).obj s ⟶ (TorsorFamily.toSmallSection H R E).obj S₀) :
    Nonempty (TorsorFamily.BaseMap f.hom S S₀) := by
  let α := i.app ≫ alongArrow hc e f s ≫ i₀.app
  let m (z : E.FullSubcategory) :
      S.toSectionObj.obj z ⟶ S₀.toSectionObj.obj z := downSmall.{u}.map (α.app (upSmall.{u}.obj z))
  have hb : ∀ z : E.FullSubcategory,
      (m z).base = CommAlgCat.ofHom (chartReduction z.obj.alg f.hom) := fun z ↦ by
    refine congrArg downSmall.{u}.map (?_ : (ClassicalPrestack.torsors k H).smallProjection.map
        (α.app (upSmall.{u}.obj z)) =
      upSmall.{u}.map (CommAlgCat.ofHom (chartReduction z.obj.alg f.hom)))
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Functor.map_comp, i.w, i₀.w]
    have h := Functor.congr_hom s.comp_eq (upSmall.{u}.map ((arrowMap.{u}, 𝟙 z) :
      (arrowEnd.{u} 0, z) ⟶ (arrowEnd.{u} 1, z)))
    refine ((congrArg (fun t ↦ _ ≫ t ≫ _) h).trans (eqToHom_sandwich _ _ _ _ _)).trans ?_
    exact congrArg upSmall.{u}.map (CommAlgCat.hom_ext (Algebra.TensorProduct.ext'
      fun _ _ ↦ rfl))
  refine ⟨⟨fun z ↦ ⟨(m z).map.toAlgHom, (m z).map.isEquivariant, fun x ↦ ?_⟩, fun {z w} g ↦ ?_⟩⟩
  · exact ((m z).map.map_algebraMap x).trans (congrArg
      (algebraMap ((R : Type u) ⊗[k] z.obj.alg) (S₀.torsor z).A)
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hb z)) x))
  · exact (congrArg (fun t : S.toSectionObj.obj z ⟶ S₀.toSectionObj.obj w ↦ t.map.toAlgHom)
      (congrArg downSmall.{u}.map (α.naturality (upSmall.{u}.map g)))).symm

variable {BG : Prestack k} {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}

/-- A family among the maps into the stack is its section. -/
theorem π₀_mk_familyPoints (A : CommAlgCat.{u} k) (S : TorsorFamily H A E) :
    SSet.π₀.mk ((familyPoints hc e A ψ).app (op ⦋0⦌) (nerveEquiv.symm S)) =
      SSet.π₀.mk ((toMapOver (chartValues hc e A) ψ).app (op ⦋0⦌)
        (nerveEquiv.symm ((TorsorFamily.toSmallSection H A E).obj S))) :=
  congrArg (fun t ↦ SSet.π₀.mk ((toMapOver (chartValues hc e A) ψ).app (op ⦋0⦌) t))
    (nerveMap_app_mk₀ (TorsorFamily.toSmallSection H A E) S)

/-- Sections whose maps are in one component have a map. -/
theorem nonempty_hom_of_π₀_mk_eq
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {K : Type (u + 1)} [Category.{u} K] (D : K ⥤ CommAlgCat.{u} k) (a b : Sections H D)
    (h : SSet.π₀.mk ((toMapOver D ψ).app _ (nerveEquiv.symm a)) =
      SSet.π₀.mk ((toMapOver D ψ).app _ (nerveEquiv.symm b))) : Nonempty (a ⟶ b) := by
  let _ : Groupoid.{u + 1} (Sections H D) := Groupoid.ofIsIso fun g ↦ isIso_sections_hom g
  have := HigherCat.kanComplex_nerve_of_groupoid (Sections H D)
  obtain ⟨g⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
    ((isWeakEquivalence_toMapOver D ψ hψ).bijective_mapπ₀.1 h)
  exact ⟨nerve.homEquiv g⟩

/-- The maps of restricted sections are the restricted maps. -/
theorem precomp_app_toMapOver {K K' : Type (u + 1)} [Category.{u} K] [Category.{u} K']
    (D : K ⥤ CommAlgCat.{u} k) (ι : K' ⥤ K) (s : Sections H D) :
    (mapOver.precomp (nerveMap ι) (Category.assoc _ _ _).symm BG.obj.hom).app _
        ((toMapOver D ψ).app (op ⦋0⦌) (nerveEquiv.symm s)) =
      (toMapOver (ι ⋙ D) ψ).app (op ⦋0⦌) (nerveEquiv.symm ((restrictSections H D ι).obj s)) :=
  Subtype.ext rfl

variable (G : Over.mk (nerveMap (arrowAlgebras f) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj)

/-- The adjunct of a family over the arrow at the pushed points, among maps into the stack. -/
def adjunctPoint : (mapOver (nerveMap (diagramValues hc e (arrowAlgebras f)) ≫
    animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom) _⦋0⦌ :=
  ⟨fst _ _ ≫ pushedTriple hc e hΨ (arrowAlgebras f) ≫ adjunctMap G, by
    refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (adjunctMap_hom G)).trans
      (pushedTriple_hom hc e hΨ _))⟩

/-- The sections at an end of the arrow are those of the section over the arrow. -/
theorem π₀_mk_endSections (i : Fin 2) (s : Sections H (diagramValues hc e (arrowAlgebras f)))
    (hs : SSet.π₀.mk ((toMapOver _ ψ).app _ (nerveEquiv.symm s)) =
      SSet.π₀.mk (adjunctPoint hc e hΨ f G))
    (y : (pullback (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _
        (nerveEquiv.symm ((arrowAlgebras f).obj (arrowEnd.{u} i)))))) _⦋0⦌)
    (hy : (pullback.fst (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _
        (nerveEquiv.symm ((arrowAlgebras f).obj (arrowEnd.{u} i)))))).app _ y =
        G.left.app (op ⦋0⦌) (nerveEquiv.symm (arrowEnd.{u} i))) :
    SSet.π₀.mk ((mapOver.precomp (nerveMap (CategoryTheory.Prod.sectR (arrowEnd.{u} i)
          E.FullSubcategory)) (Category.assoc _ _ _).symm BG.obj.hom).app _
        (adjunctPoint hc e hΨ f G)) =
      SSet.π₀.mk ((toMapOver (CategoryTheory.Prod.sectR (arrowEnd.{u} i) E.FullSubcategory ⋙
          diagramValues hc e (arrowAlgebras f)) ψ).app _
        (nerveEquiv.symm ((endSections hc e f i).obj s))) ∧
    ((mapOver.precomp (nerveMap (CategoryTheory.Prod.sectR (arrowEnd.{u} i)
          E.FullSubcategory)) (Category.assoc _ _ _).symm BG.obj.hom).app _
        (adjunctPoint hc e hΨ f G)).1 =
      ((pushedSections hc e _ hΨ BG.obj).app _ y).1 := by
  refine ⟨?_, (whiskerRight_fst_assoc _ _ _).trans
    (pushedSections_app_of_family hc e hΨ G (arrowEnd.{u} i) y hy).symm⟩
  refine (congrArg (SSet.mapπ₀ (mapOver.precomp (nerveMap (CategoryTheory.Prod.sectR
    (arrowEnd.{u} i) E.FullSubcategory)) (Category.assoc _ _ _).symm BG.obj.hom)) hs.symm).trans ?_
  exact congrArg SSet.π₀.mk (precomp_app_toMapOver _ _ s)

/-- The family at an end of a family over the arrow maps to the section over it. -/
theorem nonempty_hom_endSections
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (i : Fin 2) (s : Sections H (diagramValues hc e (arrowAlgebras f)))
    (hs : SSet.π₀.mk ((toMapOver _ ψ).app _ (nerveEquiv.symm s)) =
      SSet.π₀.mk (adjunctPoint hc e hΨ f G))
    (y : (pullback (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _
        (nerveEquiv.symm ((arrowAlgebras f).obj (arrowEnd.{u} i)))))) _⦋0⦌)
    (hy : (pullback.fst (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _
        (nerveEquiv.symm ((arrowAlgebras f).obj (arrowEnd.{u} i)))))).app _ y =
        G.left.app (op ⦋0⦌) (nerveEquiv.symm (arrowEnd.{u} i)))
    (z : (mapOver (nerveMap (CategoryTheory.Prod.sectR (arrowEnd.{u} i) E.FullSubcategory ⋙
      diagramValues hc e (arrowAlgebras f)) ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom)
        _⦋0⦌)
    (hz : z.1 = ((pushedSections hc e _ hΨ BG.obj).app _ y).1)
    (t : Sections H (CategoryTheory.Prod.sectR (arrowEnd.{u} i) E.FullSubcategory ⋙
      diagramValues hc e (arrowAlgebras f)))
    (ht : SSet.π₀.mk z = SSet.π₀.mk ((toMapOver _ ψ).app _ (nerveEquiv.symm t))) :
    Nonempty (t ⟶ (endSections hc e f i).obj s) := by
  obtain ⟨h, h'⟩ := π₀_mk_endSections hc e hΨ f G i s hs y hy
  refine nonempty_hom_of_π₀_mk_eq hψ _ t _ (ht.symm.trans ?_)
  exact (congrArg SSet.π₀.mk (Subtype.ext (hz.trans h'.symm))).trans h

/-- **Maps over `f` of families from edges.** Points over `R'` and `R` of the maps out of a chart
into the classifying stack, joined over the edge of `f`, have families with compatible maps over
`f`. -/
theorem exists_baseMap_of_transports
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {y' : (pullback (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R')))) _⦋0⦌}
    {y : (pullback (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))) _⦋0⦌}
    (hy : Transports (edgeClass (discreteEdge f)) y' y) {S : TorsorFamily H R' E}
    {S₀ : TorsorFamily H R E}
    (hS : SSet.π₀.mk ((pushedSections hc e R' hΨ BG.obj).app _ y') =
      SSet.π₀.mk ((familyPoints hc e R' ψ).app _ (nerveEquiv.symm S)))
    (hS₀ : SSet.π₀.mk ((pushedSections hc e R hΨ BG.obj).app _ y) =
      SSet.π₀.mk ((familyPoints hc e R ψ).app _ (nerveEquiv.symm S₀))) :
    Nonempty (TorsorFamily.BaseMap f.hom S S₀) := by
  have := animatedAlgebras.quasicategory k
  have hM := leftFibrations_hom (N := (ClassicalPrestack.ofFunctor F).deRham.obj) BG.property
  -- an edge over the edge of `f`
  obtain ⟨t, ht, ε, hε⟩ := LeftClass.exists_edge_from hM (hom_app_fst y') (discreteEdge f)
  obtain ⟨y₁, rfl⟩ := exists_fibre_point t ht
  have hy₁ := (Transports.of_edge (discreteEdge f) ε hε).π₀_mk_eq hM hy
  let G : Over.mk (nerveMap (arrowAlgebras f) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj :=
    Over.homMk (arrowInterval ≫ SSet.yonedaEquiv.symm ε.edge)
      ((Category.assoc _ _ _).trans ((congrArg (arrowInterval ≫ ·)
        ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm hε))).trans
          (arrowInterval_discreteEdge f)))
  obtain ⟨s', hs⟩ := (isWeakEquivalence_toMapOver (diagramValues hc e (arrowAlgebras f)) ψ
    hψ).bijective_mapπ₀.2 (SSet.π₀.mk (adjunctPoint hc e hΨ f G))
  obtain ⟨s₀, rfl⟩ := SSet.π₀.mk_surjective s'
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s₀
  replace hs := (SSet.mapπ₀_mk _ _).symm.trans hs
  have hG₀ : G.left.app (op ⦋0⦌) (nerveEquiv.symm (arrowEnd.{u} 0)) =
      (pullback.fst _ _ : _ ⟶ (mappingFibration _ BG.obj).left).app _ y' :=
    (congrArg ((SSet.yonedaEquiv.symm ε.edge).app (op ⦋0⦌)) (arrowInterval_vertex 0)).trans
      (SSet.yonedaEquiv_symm_edge_app ε).1
  have hG₁ : G.left.app (op ⦋0⦌) (nerveEquiv.symm (arrowEnd.{u} 1)) =
      (pullback.fst _ _ : _ ⟶ (mappingFibration _ BG.obj).left).app _ y₁ :=
    (congrArg ((SSet.yonedaEquiv.symm ε.edge).app (op ⦋0⦌)) (arrowInterval_vertex 1)).trans
      (SSet.yonedaEquiv_symm_edge_app ε).2
  obtain ⟨i⟩ := nonempty_hom_endSections hc e hΨ f G hψ 0 s hs y' hG₀.symm
    ((pushedSections hc e R' hΨ BG.obj).app _ y') rfl
    ((TorsorFamily.toSmallSection H R' E).obj S) (hS.trans (π₀_mk_familyPoints hc e R' S))
  obtain ⟨i₁⟩ := nonempty_hom_endSections hc e hΨ f G hψ 1 s hs y₁ hG₁.symm
    ((pushedSections hc e R hΨ BG.obj).app _ y₁) rfl
    ((TorsorFamily.toSmallSection H R E).obj S₀)
    (((congrArg (SSet.mapπ₀ (pushedSections hc e R hΨ BG.obj)) hy₁).trans hS₀).trans
      (π₀_mk_familyPoints hc e R S₀))
  obtain ⟨i₀, -⟩ := (isIso_sections_hom i₁).out
  exact exists_baseMap_of_iso hc e f s i i₀

end DerivedGeometry.DeRhamLine.LinePoint

end

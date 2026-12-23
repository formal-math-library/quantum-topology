import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.CurriedSections

/-!
# Diagrams of torsors as points of a space of maps

Over a diagram `D` of ordinary algebras a functor to the torsors is a vertex of the space of maps
into a classifying prestack and a transformation over the identity an edge; composites give
triangles, and restriction of the index restricts both.

## Main definitions

* `DerivedGeometry.TorsorValues.point`, `DerivedGeometry.TorsorValues.arrow`.

## Main results

* `DerivedGeometry.TorsorValues.arrowComp`: triangles of composites.
* `DerivedGeometry.TorsorValues.precomp_arrow`: restriction of the index.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry.ClassicalPrestack

noncomputable section

namespace DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {K K' : Type (u + 1)} [Category.{u} K] [Category.{u} K'] {D : K ⥤ CommAlgCat.{u} k}
  {G₀ G₁ G₂ : K ⥤ LocallyTrivialTorsor k H}

/-- The image of a triangle, with other names for its vertices. -/
def mapCompStruct {X Y : SSet.{u}} (F : X ⟶ Y) {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : SSet.Edge x₀ x₁}
    {e₁₂ : SSet.Edge x₁ x₂} {e₀₂ : SSet.Edge x₀ x₂} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    {y₀ y₁ y₂ : Y _⦋0⦌} (h₀ : F.app _ x₀ = y₀) (h₁ : F.app _ x₁ = y₁) (h₂ : F.app _ x₂ = y₂) :
    SSet.Edge.CompStruct ((e₀₁.map F).ofEq h₀ h₁) ((e₁₂.map F).ofEq h₁ h₂)
      ((e₀₂.map F).ofEq h₀ h₂) :=
  (t.map F).ofEq rfl rfl rfl

/-- A transformation of functors to torsors over a diagram that is the identity of algebras. -/
def IsOverId (h₀ : G₀ ⋙ LocallyTrivialTorsor.forget k H = D)
    (h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H = D) (η : G₀ ⟶ G₁) : Prop :=
  ∀ z, (LocallyTrivialTorsor.forget k H).map (η.app z) =
    eqToHom ((Functor.congr_obj h₀ z).trans (Functor.congr_obj h₁ z).symm)

variable {h₀ : G₀ ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₂ : G₂ ⋙ LocallyTrivialTorsor.forget k H = D}

/-- Transformations over the identity compose. -/
theorem IsOverId.comp {η : G₀ ⟶ G₁} {θ : G₁ ⟶ G₂} (hη : IsOverId h₀ h₁ η)
    (hθ : IsOverId h₁ h₂ θ) : IsOverId h₀ h₂ (η ≫ θ) := fun z => by
  rw [NatTrans.comp_app, Functor.map_comp, hη z, hθ z, eqToHom_trans]

/-- Transformations over the identity restrict. -/
theorem IsOverId.whiskerLeft {η : G₀ ⟶ G₁} (hη : IsOverId h₀ h₁ η) (ι : K' ⥤ K)
    {D' : K' ⥤ CommAlgCat.{u} k} (h₀' : (ι ⋙ G₀) ⋙ LocallyTrivialTorsor.forget k H = D')
    (h₁' : (ι ⋙ G₁) ⋙ LocallyTrivialTorsor.forget k H = D') :
    IsOverId h₀' h₁' (Functor.whiskerLeft ι η) := fun z =>
  hη (ι.obj z)

/-- A functor to torsors as a section. -/
def ofFunctor (G : K ⥤ LocallyTrivialTorsor k H)
    (h : G ⋙ LocallyTrivialTorsor.forget k H = D) : Sections H D :=
  ⟨downSmall.{u} ⋙ G ⋙ upSmall.{u},
    congrArg (fun F : K ⥤ CommAlgCat.{u} k => downSmall.{u} ⋙ F ⋙ upSmall.{u}) h⟩

/-- A transformation over the identity as a map of sections. -/
def ofTransformation {η : G₀ ⟶ G₁} (hη : IsOverId h₀ h₁ η) :
    ofFunctor G₀ h₀ ⟶ ofFunctor G₁ h₁ :=
  ⟨Functor.whiskerLeft downSmall.{u} (Functor.whiskerRight η upSmall.{u}), fun z => by
    refine (congrArg upSmall.{u}.map (hη (downSmall.{u}.obj z))).trans ?_
    rw [eqToHom_map]
    rfl⟩

variable {BG : Prestack k} (ψ : (torsors k H).animatedPoints ⟶ BG.obj)

/-- The torsors lie over the diagram. -/
theorem nerveMap_comp_hom (G : K ⥤ LocallyTrivialTorsor k H)
    (h : G ⋙ LocallyTrivialTorsor.forget k H = D) :
    (nerveMap G ≫ ψ.left) ≫ BG.obj.hom = nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k := by
  subst h
  refine (Category.assoc _ _ _).trans ((congrArg (nerveMap G ≫ ·) (Over.w ψ)).trans ?_)
  rfl

/-- A functor to torsors as a vertex of the space of maps. -/
abbrev point (G : K ⥤ LocallyTrivialTorsor k H)
    (h : G ⋙ LocallyTrivialTorsor.forget k H = D) :
    (mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom) _⦋0⦌ :=
  vertexOfMap (nerveMap G ≫ ψ.left) (nerveMap_comp_hom ψ G h)

/-- It is the vertex of the section. -/
theorem toMapOver_ofFunctor (G : K ⥤ LocallyTrivialTorsor k H)
    (h : G ⋙ LocallyTrivialTorsor.forget k H = D) :
    (toMapOver D ψ).app (op ⦋0⦌) (nerveEquiv.symm (ofFunctor G h)) = point ψ G h := by
  refine Subtype.ext ?_
  change (nerve K ◁ SSet.yonedaEquiv.symm (nerveEquiv.symm (ofFunctor G h))) ≫
      evaluation H D ≫ ψ.left = fst _ _ ≫ nerveMap G ≫ ψ.left
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ψ.left) ?_).trans (Category.assoc _ _ _))
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change G.map (s.1.map f) ≫ _ = G.map (s.1.map f)
  exact Category.comp_id _

/-- **A transformation over the identity as an edge.** -/
def arrow {η : G₀ ⟶ G₁} (hη : IsOverId h₀ h₁ η) :
    SSet.Edge (point ψ G₀ h₀) (point ψ G₁ h₁) :=
  ((nerve.edgeMk (ofTransformation hη)).map (toMapOver D ψ)).ofEq (toMapOver_ofFunctor ψ G₀ h₀)
    (toMapOver_ofFunctor ψ G₁ h₁)

/-- **Composites give triangles.** -/
def arrowComp {η : G₀ ⟶ G₁} {θ : G₁ ⟶ G₂} (hη : IsOverId h₀ h₁ η) (hθ : IsOverId h₁ h₂ θ) :
    SSet.Edge.CompStruct (arrow ψ hη) (arrow ψ hθ) (arrow ψ (hη.comp hθ)) :=
  mapCompStruct (toMapOver D ψ) ((nerve.nonempty_compStruct_iff (ofTransformation hη)
    (ofTransformation hθ) (ofTransformation (hη.comp hθ))).2 (SectionCat.Hom.ext
      (NatTrans.ext (funext fun _ => (upSmall.{u}.map_comp _ _).symm)))).some _ _ _

/-- Equal transformations give equal edges. -/
theorem arrow_congr {η η' : G₀ ⟶ G₁} (e : η = η') (hη : IsOverId h₀ h₁ η)
    (hη' : IsOverId h₀ h₁ η') : arrow ψ hη = arrow ψ hη' := by
  subst e
  rfl

variable (ι : K' ⥤ K) {D' : K' ⥤ CommAlgCat.{u} k} (hD : ι ⋙ D = D')

include hD in
/-- The restricted index lies over the restricted diagram. -/
theorem nerveMap_index_comp :
    nerveMap ι ≫ nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k =
      nerveMap D' ≫ animatedAlgebras.ofAlgebraFunctor k := by
  subst hD
  exact (Category.assoc _ _ _).symm

/-- Restriction of the index restricts the points. -/
theorem precomp_point (G : K ⥤ LocallyTrivialTorsor k H)
    (h : G ⋙ LocallyTrivialTorsor.forget k H = D)
    (h' : (ι ⋙ G) ⋙ LocallyTrivialTorsor.forget k H = D') :
    (mapOver.precomp (nerveMap ι) (nerveMap_index_comp ι hD) BG.obj.hom).app (op ⦋0⦌)
        (point ψ G h) = point ψ (ι ⋙ G) h' :=
  Subtype.ext rfl

/-- **Restriction of the index restricts the edges.** -/
theorem precomp_arrow {η : G₀ ⟶ G₁} (hη : IsOverId h₀ h₁ η)
    (h₀' : (ι ⋙ G₀) ⋙ LocallyTrivialTorsor.forget k H = D')
    (h₁' : (ι ⋙ G₁) ⋙ LocallyTrivialTorsor.forget k H = D') :
    (mapOver.precomp (nerveMap ι) (nerveMap_index_comp ι hD) BG.obj.hom).app (op ⦋1⦌)
        (arrow ψ hη).edge = (arrow ψ (hη.whiskerLeft ι h₀' h₁')).edge := by
  subst hD
  exact congrArg (fun m : nerve (Sections H D) ⟶ _ => m.app (op ⦋1⦌)
    (nerve.edgeMk (ofTransformation hη)).edge) (toMapOver_precomp D ψ ι) |>.trans
      (congrArg ((toMapOver (ι ⋙ D) ψ).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (by
          refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
          rfl)))

end DerivedGeometry.TorsorValues

end

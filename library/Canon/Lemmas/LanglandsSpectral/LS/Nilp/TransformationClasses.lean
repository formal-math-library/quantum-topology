import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.TorsorClasses
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilyEdges
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsNatural

/-!
# Classes of paths of homotopies between maps from torsors

A homotopy over the base between two maps from the torsors to a prestack gives at every diagram of
torsors a class of paths between its two points in the space of maps, natural in transformations of
diagrams and in the index; composition with a map of prestacks carries the classes of
transformations to those of the composite, and a map of torsors over algebras moves them into the
torsors it gives.

## Main definitions

* `LanglandsSpectral.changeClass`: the class of a homotopy at a diagram of torsors.

## Main results

* `LanglandsSpectral.changeClass_natural`, `LanglandsSpectral.map_changeClass`
* `LanglandsSpectral.map_arrowClassOf_pushValues`, `LanglandsSpectral.arrowClassOf_comp_based`
* `LanglandsSpectral.map_edgeHom_comp_of_square`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open DerivedGeometry DerivedGeometry.TorsorValues DerivedGeometry.ClassicalPrestack InfinityCat
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace LanglandsSpectral

/-- An equation between the image of an edge and classes moves along a square. -/
theorem map_edgeHom_comp_of_square {M S M' S' : SSet.{u}} {Φ : M ⟶ S} {Φ' : M' ⟶ S'} {P : M ⟶ M'}
    {Q : S ⟶ S'} (sq : P ≫ Φ' = Φ ≫ Q) {x y : M _⦋0⦌} (ε : SSet.Edge x y) {t : S _⦋0⦌}
    (a : hoVertex (Φ.app _ x) ⟶ hoVertex t) (b : hoVertex (Φ.app _ y) ⟶ hoVertex t)
    (h : (hoMap Φ).map (edgeHom ε) ≫ b = a) {t' : S' _⦋0⦌} (ht : Q.app _ t = t')
    (a' : hoVertex (Φ'.app _ (P.app _ x)) ⟶ hoVertex t')
    (b' : hoVertex (Φ'.app _ (P.app _ y)) ⟶ hoVertex t')
    (ha : HEq a' ((hoMap Q).map a)) (hb : HEq b' ((hoMap Q).map b)) :
    (hoMap Φ').map (edgeHom (ε.map P)) ≫ b' = a' := by
  have hx : Φ'.app _ (P.app _ x) = Q.app _ (Φ.app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq _) x
  have hy : Φ'.app _ (P.app _ y) = Q.app _ (Φ.app _ y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq _) y
  have he : HEq ((hoMap Φ').map (edgeHom (ε.map P))) ((hoMap Q).map ((hoMap Φ).map (edgeHom ε))) :=
    edgeHom_heq ((ε.map P).map Φ') ((ε.map Φ).map Q)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq _) ε.edge)
  refine eq_of_heq ((heq_comp (congrArg hoVertex hx) (congrArg hoVertex hy)
    (congrArg hoVertex ht.symm) he hb).trans ((heq_of_eq (((hoMap Q).map_comp _ _).symm.trans
      (congrArg (hoMap Q).map h))).trans ha.symm))

/-- The components of a homotopy commute with the images of an edge, whatever the names of the
ends. -/
theorem edgeHom_componentEdge_natural {N M : SSet.{u}} [SSet.Quasicategory N] [SSet.KanComplex M]
    {f g : N ⟶ M} {h : N ⊗ Δ[1] ⟶ M} (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g)
    {x y : N _⦋0⦌} (e : SSet.Edge x y) {p q r s : M _⦋0⦌} (hp : f.app _ x = p)
    (hq : f.app _ y = q) (hr : g.app _ x = r) (hs : g.app _ y = s) :
    edgeHom ((e.map f).ofEq hp hq) ≫
        edgeHom ((InfinityCat.componentEdge h h₀ h₁ y).ofEq hq hs) =
      edgeHom ((InfinityCat.componentEdge h h₀ h₁ x).ofEq hp hr) ≫
        edgeHom ((e.map g).ofEq hr hs) := by
  subst hp hq hr hs
  let A : SSet.QCat.{u} := ⟨N, inferInstance⟩
  let B : SSet.QCat.{u} := ⟨M, inferInstance⟩
  refine InfinityCat.HoCat.square_congr (InfinityCat.HoCat.component_natural
    (f := (ObjectProperty.homMk f : A ⟶ B)) (g := (ObjectProperty.homMk g : A ⟶ B)) h h₀ h₁ e)
    rfl ?_ ?_ rfl
  all_goals
    exact (InfinityCat.TwoCells.component_eq_app h _).trans (congrArg (h.app _) (Prod.ext
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => N.map θ.op _) (Subsingleton.elim _ _)) rfl))

section

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {K K' : Type (u + 1)} [Category.{u} K] [Category.{u} K']
  {D : K ⥤ CommAlgCat.{u} k} {G₀ G₁ : K ⥤ LocallyTrivialTorsor k H'}
  {h₀ : G₀ ⋙ LocallyTrivialTorsor.forget k H' = D} {h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H' = D}
  {η : G₀ ⟶ G₁} {Z BG : Prestack k} (φ : Z.obj ⟶ BG.obj)
  (ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj)

variable (D) in
/-- Composition of values with a map of prestacks. -/
abbrev pushValues :
    mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom ⟶
      mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom :=
  mapOver.postcomp _ φ.left (Over.w φ)

/-- **It carries the classes of transformations to those for the composite map.** -/
theorem map_arrowClassOf_pushValues (hη : IsOverId h₀ h₁ η) :
    HEq ((hoMap (pushValues D φ)).map (arrowClassOf ψ' hη)) (arrowClassOf (ψ' ≫ φ) hη) :=
  edgeHom_heq ((arrow ψ' hη).map (pushValues D φ)) (arrow (ψ' ≫ φ) hη) rfl

/-- **The sections of families commute with composition with a map of prestacks.** -/
theorem familySections_pushValues {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J]
    (r : C ⥤ CommAlgCat.{u} k) (q : J ⥤ CommAlgCat.{u} k)
    {N : Over (animatedAlgebras k : SSet.{u + 1})}
    (ρ : SSet.ArrowRetraction.arrowTriples N.hom (𝟙 _) ⟶ N.left) (hρ)
    (u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N) :
    mapOver.postcomp (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)
          (mappingFibration.postcomp N φ).left (Over.w (mappingFibration.postcomp N φ)) ≫
        familySections r q BG.obj ρ hρ u' =
      familySections r q Z.obj ρ hρ u' ≫ pushValues (familyValues r q) φ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (mappingFibration.toSections_postcomp (T := Over.mk (nerveMap r ≫
      animatedAlgebras.ofAlgebraFunctor k)) _ _ _ _ _ ρ hρ u' φ)).trans ?_)
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

variable (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  (b : (ClassicalPrestack.torsors k H').toBasedCategory ⥤ᵇ
    (ClassicalPrestack.torsors k H).toBasedCategory)
  (b₀ : LocallyTrivialTorsor k H' ⥤ LocallyTrivialTorsor k H)

variable (D) in
/-- The sections moved along a map of torsors. -/
def mapSections : Sections H' D ⥤ Sections H D where
  obj s := ⟨s.toFunctor ⋙ downSmall.{u} ⋙ b.toFunctor ⋙ upSmall.{u},
    (congrArg (fun F => s.toFunctor ⋙ downSmall.{u} ⋙ F ⋙ upSmall.{u}) b.w).trans s.comp_eq⟩
  map f := ⟨Functor.whiskerRight f.app (downSmall.{u} ⋙ b.toFunctor ⋙ upSmall.{u}), fun z => by
    have h := Functor.congr_hom b.w (downSmall.{u}.map (f.app.app z))
    refine (congrArg upSmall.{u}.map h).trans ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    refine (congrArg (fun m => _ ≫ m ≫ _) (f.w z)).trans ?_
    rw [eqToHom_trans, eqToHom_trans]
    rfl⟩
  map_id s := SectionCat.Hom.ext (Functor.whiskerRight_id' _)
  map_comp f g := SectionCat.Hom.ext (Functor.whiskerRight_comp _ _ _)

/-- The torsors of moved sections are the moved torsors. -/
theorem toMapOver_comp_based :
    toMapOver D (ClassicalPrestack.animatedPointsMap b ≫ ψ) =
      nerveMap (mapSections D b) ≫ toMapOver D ψ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine Subtype.ext (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine congrArg (ψ.left.app m) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact b.toFunctor.map_comp _ _

/-- **Through a map of torsors the class of a transformation is that of the moved one.** -/
theorem arrowClassOf_comp_based (hb : b.toFunctor = b₀) (hη : IsOverId h₀ h₁ η)
    {h₀' : (G₀ ⋙ b₀) ⋙ LocallyTrivialTorsor.forget k H = D}
    {h₁' : (G₁ ⋙ b₀) ⋙ LocallyTrivialTorsor.forget k H = D}
    (hη' : IsOverId h₀' h₁' (Functor.whiskerRight η b₀)) :
    HEq (arrowClassOf (ClassicalPrestack.animatedPointsMap b ≫ ψ) hη) (arrowClassOf ψ hη') := by
  subst hb
  refine edgeHom_heq (arrow (ClassicalPrestack.animatedPointsMap b ≫ ψ) hη) (arrow ψ hη') ?_
  refine (congrArg (fun m : nerve (Sections H' D) ⟶ _ => m.app (op ⦋1⦌)
    (nerve.edgeMk (ofTransformation hη)).edge) (toMapOver_comp_based ψ b)).trans ?_
  refine congrArg ((toMapOver D ψ).app (op ⦋1⦌)) ?_
  refine (CategoryTheory.nerveMap_app_mk₁ (mapSections D b) _).trans
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

variable {ψ₀ ψ₁ : (ClassicalPrestack.torsors k H').animatedPoints ⟶ BG.obj}
  {K₁ : (ClassicalPrestack.torsors k H').animatedPoints.left ⊗ Δ[1] ⟶ BG.obj.left}
  (hK₀ : SSet.ι₀ ≫ K₁ = ψ₀.left) (hK₁ : SSet.ι₁ ≫ K₁ = ψ₁.left)
  (hK : K₁ ≫ BG.obj.hom = fst _ _ ≫ (ClassicalPrestack.torsors k H').animatedPoints.hom)

variable (D) in
include hK in
/-- The torsors of sections along the homotopy lie over the diagram. -/
theorem evaluation_homotopy_hom :
    ((α_ _ _ _).inv ≫ evaluation H' D ▷ (Δ[1] : SSet.{u + 1}) ≫ K₁) ≫ BG.obj.hom =
      fst _ _ ≫ nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k := by
  refine (Category.assoc _ _ _).trans ((congrArg ((α_ _ _ _).inv ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (evaluation H' D ▷ _ ≫ ·) hK).trans (whiskerRight_fst_assoc _ _ _)))).trans ?_)
  refine (congrArg (fun m => (α_ _ _ _).inv ≫ fst _ _ ≫ m) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (evaluation_projection D)).trans
      (Category.assoc _ _ _)))).trans ?_
  exact associator_inv_fst_fst_assoc _ _ _ _

variable (D) in
/-- The homotopy of the maps from the sections. -/
def valuesHomotopy : (nerve (Sections H' D) : SSet.{u + 1}) ⊗ Δ[1] ⟶
    mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom :=
  mapOver.curry _ _ ((α_ _ _ _).inv ≫ evaluation H' D ▷ (Δ[1] : SSet.{u + 1}) ≫ K₁)
    (evaluation_homotopy_hom D hK)

include hK₀ in
/-- It starts at the first map. -/
theorem ι₀_valuesHomotopy : SSet.ι₀ ≫ valuesHomotopy D hK = toMapOver D ψ₀ := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, valuesHomotopy,
    mapOver.whiskerLeft_curry_ev, whiskerLeft_toMapOver_ev, ← hK₀]
  rfl

include hK₁ in
/-- It ends at the second. -/
theorem ι₁_valuesHomotopy : SSet.ι₁ ≫ valuesHomotopy D hK = toMapOver D ψ₁ := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, valuesHomotopy,
    mapOver.whiskerLeft_curry_ev, whiskerLeft_toMapOver_ev, ← hK₁]
  rfl

/-- **The edge of a homotopy at a diagram of torsors.** -/
def changeEdge (G : K ⥤ LocallyTrivialTorsor k H')
    (h : G ⋙ LocallyTrivialTorsor.forget k H' = D) :
    SSet.Edge (point ψ₀ G h) (point ψ₁ G h) :=
  (InfinityCat.componentEdge
    (valuesHomotopy D hK) (ι₀_valuesHomotopy hK₀ hK) (ι₁_valuesHomotopy hK₁ hK)
    (nerveEquiv.symm (ofFunctor G h))).ofEq
      (toMapOver_ofFunctor ψ₀ G h) (toMapOver_ofFunctor ψ₁ G h)

/-- **The class of a homotopy at a diagram of torsors.** -/
abbrev changeClass (G : K ⥤ LocallyTrivialTorsor k H')
    (h : G ⋙ LocallyTrivialTorsor.forget k H' = D) :
    hoVertex (point ψ₀ G h) ⟶ hoVertex (point ψ₁ G h) :=
  edgeHom (changeEdge hK₀ hK₁ hK G h)

/-- **It is natural in transformations over the identity.** -/
theorem changeClass_natural (hη : IsOverId h₀ h₁ η) :
    arrowClassOf ψ₀ hη ≫ changeClass hK₀ hK₁ hK G₁ h₁ =
      changeClass hK₀ hK₁ hK G₀ h₀ ≫ arrowClassOf ψ₁ hη := by
  have : SSet.KanComplex
      (mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom) :=
    BG.property.kanComplex_mapOver _
  exact edgeHom_componentEdge_natural (ι₀_valuesHomotopy hK₀ hK) (ι₁_valuesHomotopy hK₁ hK)
    (nerve.edgeMk (ofTransformation hη)) (toMapOver_ofFunctor ψ₀ G₀ h₀)
    (toMapOver_ofFunctor ψ₀ G₁ h₁) (toMapOver_ofFunctor ψ₁ G₀ h₀) (toMapOver_ofFunctor ψ₁ G₁ h₁)

variable (ι : K' ⥤ K) {D' : K' ⥤ CommAlgCat.{u} k} (hD : ι ⋙ D = D')

/-- **Restriction of the index restricts it.** -/
theorem map_changeClass (G : K ⥤ LocallyTrivialTorsor k H')
    (h : G ⋙ LocallyTrivialTorsor.forget k H' = D)
    (h' : (ι ⋙ G) ⋙ LocallyTrivialTorsor.forget k H' = D') :
    HEq ((hoMap (mapOver.precomp (nerveMap ι) (nerveMap_index_comp ι hD) BG.obj.hom)).map
        (changeClass hK₀ hK₁ hK G h)) (changeClass hK₀ hK₁ hK (ι ⋙ G) h') := by
  subst hD
  refine edgeHom_heq ((changeEdge hK₀ hK₁ hK G h).map (mapOver.precomp (nerveMap ι)
    (nerveMap_index_comp ι rfl) BG.obj.hom)) (changeEdge hK₀ hK₁ hK (ι ⋙ G) h') ?_
  exact Subtype.ext rfl

end

end LanglandsSpectral

end

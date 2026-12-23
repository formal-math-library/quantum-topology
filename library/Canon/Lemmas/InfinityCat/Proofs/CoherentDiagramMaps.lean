import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.DerivedGeometry.MappingPrestack.Proofs.StrictSquareMaps
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.TowerSections

/-!
# Maps from a point into the diagram of a functor on a thin category

Let `G` be a functor from a thin category to the category underlying a simplicial category and
`x` a vertex of the coherent nerve.  For an object `z` that maps to every value of a shape, the
maps from `x` to `G z` give maps over the nerve from the shape to the arrows out of `x`, natural
in `z` and in the shape; at the vertex `z` they form a weak equivalence.

## Main definitions and results

* `CoherentNerve.diagramVertex`, `CoherentNerve.whiskerArrow`, `CoherentNerve.IsUnder`.
* `CoherentNerve.natMap`, with `natMap_restrict` and `natMap_of_hom`.
* `CoherentNerve.isWeakEquivalence_natMap_of_leftAnodyne`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat InfinityCat.LeftLocalization
open SSet.modelCategoryQuillen
open SSet.coneSlice (point homSpace)

noncomputable section

namespace CoherentNerve

variable {J : Type} [SmallCategory J] [Quiver.IsThin J]
  {C : Type u} [Category.{v} C] [SimplicialCategory C] (G : J ⥤ C)

/-- The vertex of the diagram of a functor at an object. -/
abbrev diagramVertex (z : J) : (SimplicialNerve C) _⦋0⦌ :=
  (liftedDiagram G).app _ (ComposableArrows.mk₀ (AsSmall.up.obj z))

/-- Composition with a map of the diagram, in the universe of the nerve. -/
abbrev whiskerArrow (x : (SimplicialNerve C) _⦋0⦌) {z z' : J} (f : z ⟶ z') :
    homSpace x (diagramVertex G z) ⟶ homSpace x (diagramVertex G z') :=
  SSet.uliftFunctor.{u, v}.map (eHomWhiskerLeft SSet (point x) (G.map f))

omit [Quiver.IsThin J] in
/-- Composition with an identity of the diagram. -/
theorem whiskerArrow_id (x : (SimplicialNerve C) _⦋0⦌) (z : J) :
    whiskerArrow G x (𝟙 z) = 𝟙 _ :=
  (congrArg (fun f => SSet.uliftFunctor.{u, v}.map (eHomWhiskerLeft SSet (point x) f))
    (G.map_id z)).trans ((congrArg SSet.uliftFunctor.{u, v}.map
      (eHomWhiskerLeft_id SSet (point x) _)).trans (SSet.uliftFunctor.{u, v}.map_id _))

omit [Quiver.IsThin J] in
/-- Composition with a composite of the diagram. -/
theorem whiskerArrow_comp (x : (SimplicialNerve C) _⦋0⦌) {z z' z'' : J} (f : z ⟶ z')
    (g : z' ⟶ z'') : whiskerArrow G x (f ≫ g) = whiskerArrow G x f ≫ whiskerArrow G x g :=
  (congrArg (fun f => SSet.uliftFunctor.{u, v}.map (eHomWhiskerLeft SSet (point x) f))
    (G.map_comp f g)).trans ((congrArg SSet.uliftFunctor.{u, v}.map
      (eHomWhiskerLeft_comp SSet (point x) _ _)).trans (SSet.uliftFunctor.{u, v}.map_comp _ _))

variable {K K' : SSet.{v}}

omit [Quiver.IsThin J] in
/-- An object maps to all the values of a shape. -/
def IsUnder (q : K ⟶ nerve (AsSmall.{v} J)) (z : J) : Prop :=
  ∀ {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j), Nonempty (z ⟶ shapeObj q σ j)

/-- The strict cone of an object mapping to all the values of a shape. -/
def thinCone (q : K ⟶ nerve (AsSmall.{v} J)) (z : J) (hz : IsUnder q z) :
    StrictCone (shapeDiagram G q) (G.obj z) :=
  natCone G q (P := fun z' => Nonempty (z ⟶ z')) hz (fun _ h => G.map h.some)
    fun _ _ _ => (G.map_comp _ _).symm.trans (congrArg G.map (Subsingleton.elim _ _))

variable (q : K ⟶ nerve (AsSmall.{v} J)) (x : (SimplicialNerve C) _⦋0⦌)

/-- The maps to the value at an object give cones over a shape under it. -/
def thinCones (z : J) (hz : IsUnder q z) :
    homSpace x (diagramVertex G z) ⟶ (coneFibre (shapeDiagram G q) x : SSet.{max u v}) :=
  (thinCone G q z hz).toConeFibre (a := diagramVertex G z) x

/-- Restricting the cones of an object gives its cones over the smaller shape. -/
theorem thinCones_restrict (z : J) (hz : IsUnder q z) (f : K' ⟶ K)
    {q' : K' ⟶ nerve (AsSmall.{v} J)} (h : f ≫ q = q') (hz' : IsUnder q' z) :
    thinCones G q x z hz ≫ coneFibreMap x (SSet.uliftFunctor.{max u v, v}.map f)
        (map_comp_shapeDiagram G q f h) = thinCones G q' x z hz' := by
  subst h
  rw [← cancel_mono (coneFibre (shapeDiagram G (f ≫ q)) x).ι, Category.assoc, coneFibreMap_ι,
    coneRestrict]
  exact (congrArg (fun g => thinCones G q x z hz ≫ (coneFibre (shapeDiagram G q) x).ι ≫ g)
    (Category.comp_id _)).trans
      ((thinCone G q z hz).toConeFibre_comp_coneSpaceMap (a := diagramVertex G z) x f)

/-- An object gives the cones of one under it after composition. -/
theorem thinCones_of_hom {z z' : J} (g : z ⟶ z') (hz : IsUnder q z) (hz' : IsUnder q z') :
    thinCones G q x z hz = whiskerArrow G x g ≫ thinCones G q x z' hz' := by
  refine Eq.trans ?_ ((thinCone G q z' hz').toConeFibre_precomp (a := diagramVertex G z)
    (a' := diagramVertex G z') x (G.map g)
    (eHomWhiskerLeft SSet (point x) (G.map g)) (eHomWhiskerLeft_app _ _))
  refine congrArg (fun U : StrictCone (shapeDiagram G q) (G.obj z) =>
    U.toConeFibre (a := diagramVertex G z) x) (StrictCone.ext ?_)
  funext e σ j d s
  exact ((congrArg (constSimplex · d) ((congrArg G.map (Subsingleton.elim _ _)).trans
    (G.map_comp g (hz' σ j.down).some))).trans (sHomComp_constSimplex _ _ d).symm)

variable {B B' : SSet.{max u v}} {q} {e : B ⟶ SSet.uliftFunctor.{max u v, v}.obj K}
  {j : B ⟶ nerve (AsSmall.{max u v} J)}
  (he : e ≫ SSet.uliftFunctor.map q = j ≫ nerveUnlift.{v, u})

omit [Quiver.IsThin J] in
include he in
/-- The diagram on a shape is a restriction of the diagram of the functor. -/
theorem comp_shapeDiagram : e ≫ shapeDiagram G q = j ≫ liftedDiagram G := by
  rw [← map_comp_shapeDiagram G (𝟙 _) q (Category.comp_id q), reassoc_of% he]
  rfl

/-- The maps to the value at an object under a shape as maps from the shape to the arrows out of
the point. -/
def natMap (z : J) (hz : IsUnder q z) :
    homSpace x (diagramVertex G z) ⟶ mapOver (j ≫ liftedDiagram G) (sliceEnd x) :=
  thinCones G q x z hz ≫ coneToSlice (shapeDiagram G q) x ≫
    mapOver.precomp e (comp_shapeDiagram G he) (sliceEnd x)

/-- The maps are compatible with restriction of shapes. -/
theorem natMap_restrict {z : J} (hz : IsUnder q z) {q' : K' ⟶ nerve (AsSmall.{v} J)}
    {e' : B' ⟶ SSet.uliftFunctor.{max u v, v}.obj K'} {j' : B' ⟶ nerve (AsSmall.{max u v} J)}
    (he' : e' ≫ SSet.uliftFunctor.map q' = j' ≫ nerveUnlift.{v, u}) (hz' : IsUnder q' z)
    (f : K' ⟶ K) (hf : f ≫ q = q') (F : B' ⟶ B)
    (hF : F ≫ e = e' ≫ SSet.uliftFunctor.map f) (hFj : F ≫ j = j') :
    natMap G x he z hz ≫
        mapOver.precomp F (by rw [reassoc_of% hFj]) (sliceEnd x) =
      natMap G x he' z hz' := by
  simp only [natMap, Category.assoc]
  rw [SSet.ArrowRetraction.precomp_comp, ← thinCones_restrict G q x z hz f hf hz',
    Category.assoc (thinCones G q x z hz), reassoc_of% (coneToSlice_restrict (shapeDiagram G q) x
      (SSet.uliftFunctor.{max u v, v}.map f) (map_comp_shapeDiagram G q f hf)),
    SSet.ArrowRetraction.precomp_comp]
  refine congrArg (thinCones G q x z hz ≫ ·) (congrArg (coneToSlice _ x ≫ ·) ?_)
  apply precomp_congr
  exact hF

/-- An object under another gives its maps after composition. -/
theorem natMap_of_hom {z z' : J} (g : z ⟶ z') (hz : IsUnder q z) (hz' : IsUnder q z') :
    natMap G x he z hz = whiskerArrow G x g ≫ natMap G x he z' hz' := by
  simp only [natMap]
  rw [thinCones_of_hom G q x g hz hz', Category.assoc]

omit [Quiver.IsThin J] in
/-- The vertex of the nerve at an object. -/
abbrev shapeVertex (z : J) : (Δ[0] : SSet.{v}) ⟶ nerve (AsSmall.{v} J) :=
  SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z))

omit [Quiver.IsThin J] in
/-- The vertex in the universe of the nerve of the diagram. -/
theorem shapeUnlift_comp_vertex (z : J) :
    shapeUnlift.{v, u} ⦋0⦌ ≫ SSet.uliftFunctor.map (shapeVertex.{v} z) =
      (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z)) :
        (Δ[0] : SSet.{max u v}) ⟶ nerve (AsSmall.{max u v} J)) ≫ nerveUnlift.{v, u} := by
  ext d a
  exact ULift.ext _ _ (by rfl)

omit [Quiver.IsThin J] in
/-- An object is under its vertex. -/
theorem isUnder_shapeVertex (z : J) : IsUnder (shapeVertex.{v} z) z := fun _ _ => ⟨𝟙 z⟩

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- At the vertex of an object the maps to its value are all the maps. -/
theorem isWeakEquivalence_natMap_vertex (z : J) :
    HigherCat.IsWeakEquivalence (natMap G x (shapeUnlift_comp_vertex.{v, u} z) z
      (isUnder_shapeVertex z)) := by
  have := isIso_coneToSlice (shapeDiagram G (shapeVertex.{v} z)) x
  have := kanComplex_homSpace x
  have hcone : Canon.IsWeakEquivalence (thinCones G (shapeVertex.{v} z) x z
      (isUnder_shapeVertex z)) := by
    refine StrictCone.isWeakEquivalence_toConeFibre_of_point _ _ x (𝟙 _) (fun d w => ?_)
      (cast (congrArg Canon.IsWeakEquivalence (SSet.uliftFunctor.{u, v}.map_id _)).symm
        (.of_isIso (𝟙 _)))
    refine ((congrArg (sComp w) ((congrArg (constSimplex · d) ?_).trans
      (constSimplex_id _ d))).trans (sComp_id w)).symm
    refine (Equiv.symm_apply_eq _).2 ((congrArg (constSimplex · (op ⦋0⦌)) ?_).trans
      (constSimplex_zero _))
    exact (congrArg G.map (Subsingleton.elim _ _)).trans (G.map_id _)
  refine ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hcone).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_isIso _)).comp ?_)
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_isIso (mapOver.precompIso (asIso (shapeUnlift.{v, u} ⦋0⦌))
      (comp_shapeDiagram G (shapeUnlift_comp_vertex.{v, u} z)) (sliceEnd x)).hom)

/-- If the vertex of an object under a shape is left anodyne in it, the maps to its value are the
maps from the shape. -/
theorem isWeakEquivalence_natMap_of_leftAnodyne {z : J} (hz : IsUnder q z)
    (w : (Δ[0] : SSet.{max u v}) ⟶ B) [Mono w] (hw : SSet.leftAnodyne w) (w₀ : (Δ[0] : SSet.{v}) ⟶ K)
    (hwq : w₀ ≫ q = shapeVertex z)
    (hwe : w ≫ e = shapeUnlift ⦋0⦌ ≫ SSet.uliftFunctor.map w₀)
    (hwj : w ≫ j = SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z))) :
    HigherCat.IsWeakEquivalence (natMap G x he z hz) := by
  have hW := leftFibrations_sliceEnd x
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (hW.isWeakEquivalence_precomp (g := SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z)) ≫
      liftedDiagram G) w hw (by rw [reassoc_of% hwj])) ?_
  rw [natMap_restrict G x he hz (shapeUnlift_comp_vertex.{v, u} z) (isUnder_shapeVertex z) w₀ hwq
    w hwe hwj]
  exact isWeakEquivalence_natMap_vertex G x z

end CoherentNerve

end

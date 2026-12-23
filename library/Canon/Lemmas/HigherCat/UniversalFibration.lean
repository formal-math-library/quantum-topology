import Canon.Lemmas.AlgebraicTopology.KanRealization.MinimalProd
import Canon.Lemmas.HigherCat.HomotopyColimitSharp
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PointedSpaces
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# The universal family of spaces

The Kan complexes and their weak equivalences form a category.  The homotopy colimit of all Kan
complexes over it is the universal family of spaces: its fibre over a Kan complex is that complex.
The points of its fibres are the pointed spaces, so that the pointed spaces have the same nerve up
to equivalence.

## Main definitions

* `HigherCat.KanSpace`: Kan complexes and their weak equivalences.
* `HigherCat.universalFamily`: the universal family of spaces.
* `HigherCat.universalPoint`: pointed spaces as points of the universal family.

## Main results

* `HigherCat.isWeakEquivalence_universalPoint`
* `HigherCat.isHomotopyPullback_universalFamily`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed

noncomputable section

namespace HigherCat

/-- A *space* is a Kan complex. -/
structure KanSpace where
  /-- The space. -/
  space : SSet.{0}
  kanComplex : SSet.KanComplex space

/-- The arrows between spaces are the weak equivalences. -/
instance : Category.{0} KanSpace where
  Hom X Y := {f : X.space ⟶ Y.space // IsWeakEquivalence f}
  id _ := ⟨𝟙 _, isWeakEquivalence_id _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The spaces as simplicial sets in the next universe. -/
def KanSpace.toSSet : KanSpace ⥤ SSet.{1} where
  obj X := SSet.uliftFunctor.{1, 0}.obj X.space
  map f := SSet.uliftFunctor.{1, 0}.map f.1

/-- The maps of spaces are weak equivalences. -/
theorem KanSpace.isWeakEquivalence_toSSet_map {X Y : KanSpace} (f : X ⟶ Y) :
    IsWeakEquivalence (KanSpace.toSSet.map f) :=
  SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map f.2

/-- Pointed spaces without their base points. -/
def PointedSpace.forget : PointedSpace ⥤ KanSpace where
  obj X := ⟨X.space, X.kanComplex⟩
  map f := ⟨f.1, f.2.2⟩

/-- The universal family of spaces. -/
abbrev universalFamily : SSet.{1} :=
  (homotopyColimit (AsSmall.{1} KanSpace)).obj (AsSmall.down ⋙ KanSpace.toSSet)

namespace UniversalFamily

section Path

variable {X Y : SSet.{0}} {k : SimplexCategoryᵒᵖ}

/-- The simplex of paths from the first vertex of a simplex to its points. -/
def pathSimplex (s : X.obj k) : (pathSpace X).obj k :=
  SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ SSet.simplexContraction k.unop.len ≫
    SSet.yonedaEquiv.symm s))

/-- The first vertex of a simplex, as a degenerate simplex. -/
def firstVertex (s : X.obj k) : X.obj k :=
  X.map (SimplexCategory.const k.unop k.unop 0).op s

/-- Maps keep simplices of paths. -/
theorem map_pathSimplex (f : X ⟶ Y) (s : X.obj k) :
    ((ihom Δ[1]).map f).app k (pathSimplex s) = pathSimplex (f.app k s) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [← curry_natural_right, Category.assoc, Category.assoc]
  exact congrArg (fun t => curry ((β_ _ _).hom ≫ SSet.simplexContraction k.unop.len ≫ t))
    (SSet.yonedaEquiv_symm_comp s f)

/-- The ends of a simplex of paths. -/
theorem ev_pathSimplex (s : X.obj k) (i : Fin 2) : (pathSpace.ev X i).app k (pathSimplex s) =
    SSet.yonedaEquiv ((pathSpace.incl _ i ≫ (β_ _ _).hom) ≫ SSet.simplexContraction k.unop.len ≫
      SSet.yonedaEquiv.symm s) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [pathSpace.comp_ev, uncurry_curry, Category.assoc]

/-- The paths end at the simplex. -/
theorem ev_one_pathSimplex (s : X.obj k) : (pathSpace.ev X 1).app k (pathSimplex s) = s := by
  have h : pathSpace.incl (SSet.stdSimplex.obj k.unop) 1 ≫ (β_ _ _).hom = SSet.ι₁ := rfl
  have h' : SSet.ι₁ ≫ SSet.simplexContraction k.unop.len = 𝟙 (SSet.stdSimplex.obj k.unop) :=
    SSet.ι₁_simplexContraction
  rw [ev_pathSimplex, h, reassoc_of% h', Equiv.apply_symm_apply]

/-- The paths start at the first vertex. -/
theorem ev_zero_pathSimplex (s : X.obj k) :
    (pathSpace.ev X 0).app k (pathSimplex s) = firstVertex s := by
  have h : pathSpace.incl (SSet.stdSimplex.obj k.unop) 0 ≫ (β_ _ _).hom = SSet.ι₀ := rfl
  have h' : SSet.ι₀ ≫ SSet.simplexContraction k.unop.len =
      SSet.stdSimplex.map (SimplexCategory.const k.unop k.unop 0) :=
    SSet.ι₀_simplexContraction
  rw [ev_pathSimplex, h, reassoc_of% h', SSet.yonedaEquiv_symm_naturality_left,
    Equiv.apply_symm_apply]
  rfl

end Path

section Points

variable (k : SimplexCategoryᵒᵖ)

/-- The spaces with a simplex. -/
abbrev SpaceSimplex : Type 1 :=
  ((AsSmall.down.{0, 1, 1} ⋙ KanSpace.toSSet).flip.obj k).Elements

variable {k} in
/-- The space of a space with a simplex. -/
abbrev SpaceSimplex.base (e : SpaceSimplex k) : KanSpace :=
  AsSmall.down.obj e.1

variable {k} in
/-- The weak equivalence of a map of spaces with a simplex. -/
abbrev SpaceSimplex.hom {e e' : SpaceSimplex k} (f : e ⟶ e') : e.base ⟶ e'.base :=
  AsSmall.down.map f.1

/-- The base point of a pointed space as a degenerate simplex. -/
def degeneratePoint : AsSmall.{1} PointedSpace ⥤ SpaceSimplex k where
  obj X := ⟨AsSmall.up.obj (PointedSpace.forget.obj (AsSmall.down.obj X)), ULift.up
    ((AsSmall.down.obj X).space.map (SimplexCategory.isTerminalZero.from k.unop).op
      (AsSmall.down.obj X).point)⟩
  map {X Y} f := ⟨AsSmall.up.map (PointedSpace.forget.map (AsSmall.down.map f)), congrArg ULift.up
    ((NatTrans.naturality_apply (AsSmall.down.map f).1 _ _).trans
      (congrArg ((AsSmall.down.obj Y).space.map _) (AsSmall.down.map f).2.1))⟩

/-- A space with a simplex as a space with a point, its first vertex. -/
def firstPoint : SpaceSimplex k ⥤ AsSmall.{1} PointedSpace where
  obj e := AsSmall.up.obj ⟨e.base.space,
    e.base.space.map (SimplexCategory.const ⦋0⦌ k.unop 0).op e.2.down, e.base.kanComplex⟩
  map {e e'} f := AsSmall.up.map ⟨(SpaceSimplex.hom f).1,
    (NatTrans.naturality_apply (SpaceSimplex.hom f).1 _ _).trans
      (congrArg (e'.base.space.map (SimplexCategory.const ⦋0⦌ k.unop 0).op)
        (congrArg ULift.down f.2)), (SpaceSimplex.hom f).2⟩

/-- The space of paths of a space with a simplex. -/
def pathsOf : SpaceSimplex k ⥤ SpaceSimplex k where
  obj e := ⟨AsSmall.up.obj ⟨pathSpace e.base.space,
    have := e.base.kanComplex; kanComplex_pathSpace _⟩, ULift.up (pathSimplex e.2.down)⟩
  map {e e'} f := ⟨AsSmall.up.map ⟨(ihom Δ[1]).map (SpaceSimplex.hom f).1,
      IsWeakEquivalence.of_comp_right (isWeakEquivalence_pathSpace_ev _ 0) (by
        rw [pathSpace.map_ev]
        exact (isWeakEquivalence_pathSpace_ev _ 0).comp (SpaceSimplex.hom f).2)⟩,
    congrArg ULift.up ((map_pathSimplex (SpaceSimplex.hom f).1 e.2.down).trans
      (congrArg pathSimplex (congrArg ULift.down f.2)))⟩

/-- The paths in a space with a simplex end at this simplex. -/
def pathsOf.end : pathsOf k ⟶ 𝟭 _ where
  app e := ⟨AsSmall.up.map ⟨pathSpace.ev _ 1, isWeakEquivalence_pathSpace_ev _ 1⟩,
    congrArg ULift.up (ev_one_pathSimplex e.2.down)⟩
  naturality _ _ f := CategoryOfElements.ext _ _ _ (congrArg ULift.up (Subtype.ext
    (pathSpace.map_ev (SpaceSimplex.hom f).1 1)))

/-- The paths in a space with a simplex start at its first vertex. -/
def pathsOf.start : pathsOf k ⟶ firstPoint k ⋙ degeneratePoint k where
  app e := ⟨AsSmall.up.map ⟨pathSpace.ev _ 0, isWeakEquivalence_pathSpace_ev _ 0⟩,
    congrArg ULift.up ((ev_zero_pathSimplex e.2.down).trans (by
      change e.base.space.map _ e.2.down = e.base.space.map _ (e.base.space.map _ e.2.down)
      rw [← Functor.map_comp_apply]
      rfl))⟩
  naturality _ _ f := CategoryOfElements.ext _ _ _ (congrArg ULift.up (Subtype.ext
    (pathSpace.map_ev (SpaceSimplex.hom f).1 0)))

/-- The base point is the first vertex of the degenerate simplex on it. -/
def toFirstPoint : 𝟭 _ ⟶ degeneratePoint k ⋙ firstPoint k where
  app X := AsSmall.up.map ⟨𝟙 _, by
    let Y := AsSmall.down.obj X
    change Y.point = Y.space.map _ (Y.space.map _ Y.point)
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 _),
      op_id, Functor.map_id_apply], isWeakEquivalence_id _⟩

/-- The spaces with a simplex have the nerve of the pointed spaces. -/
theorem isWeakEquivalence_degeneratePoint : IsWeakEquivalence (nerveMap (degeneratePoint k)) :=
  FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag _ (firstPoint k)
    (Zigzag.of_inv (toFirstPoint k))
    ((Zigzag.of_inv (pathsOf.start k)).trans (Zigzag.of_hom (pathsOf.end k)))

end Points

/-- The base points of pointed spaces as degenerate simplices of every dimension. -/
def degeneratePoints : (Functor.const _).obj (nerve (AsSmall.{1} PointedSpace)) ⟶
    (AsSmall.down.{0, 1, 1} ⋙ KanSpace.toSSet).flip ⋙ Functor.elementsFunctor ⋙ nerveFunctor where
  app k := nerveMap (degeneratePoint k)
  naturality k k' θ := by
    ext l c
    refine homotopyColimit.elements_chain_ext _ _ rfl (Sigma.ext rfl (heq_of_eq
      (congrArg ULift.up ?_)))
    let Y := AsSmall.down.obj ((c : ComposableArrows _ _).obj 0)
    change Y.space.map _ Y.point = Y.space.map θ (Y.space.map _ Y.point)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun a => Y.space.map a Y.point)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

end UniversalFamily

open UniversalFamily

/-- The pointed spaces as points of the universal family. -/
def universalPoint : nerve (AsSmall.{1} PointedSpace) ⟶ universalFamily :=
  CobordismProgram.Bisimplicial.diag.map degeneratePoints

/-- **The points of the universal family are the pointed spaces.** -/
theorem isWeakEquivalence_universalPoint : IsWeakEquivalence universalPoint :=
  CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map _ isWeakEquivalence_degeneratePoint

/-- Over the spaces, the points of the universal family are the pointed spaces without their base
points. -/
theorem universalPoint_toNerve : universalPoint ≫ homotopyColimit.toNerve _ =
    nerveMap (AsSmall.down ⋙ PointedSpace.forget ⋙ AsSmall.up) :=
  rfl

/-- **The fibre of the universal family over a space is that space.** -/
theorem isHomotopyPullback_universalFamily (X : AsSmall.{1} KanSpace) :
    IsHomotopyPullback (homotopyColimit.ι (AsSmall.down ⋙ KanSpace.toSSet) X)
      (SSet.stdSimplex.isTerminalObj₀.from _) (homotopyColimit.toNerve _)
      (SSet.const (ComposableArrows.mk₀ X)) :=
  homotopyColimit.isHomotopyPullback_ι _
    (fun _ _ f => KanSpace.isWeakEquivalence_toSSet_map (AsSmall.down.map f)) X

end HigherCat

end

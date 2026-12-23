import Canon.Lemmas.CobordismProgram.Bisimplicial.Vertices
import Canon.Lemmas.CobordismProgram.Realisation.Diagonal
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Simplices with all vertices at the base point

The simplices of a pointed simplicial set with all vertices at the base point form a simplicial
space, whose arrows are the loops.  This construction has a left adjoint, which collapses the
objects of a simplicial space to a point in its realisation.  Both can be iterated, since the
constant simplices make the simplices a simplicial pointed space.

## Main definitions

* `HigherCat.Based.basedSimplices`: the simplices with all vertices at the base point.
* `HigherCat.Based.collapsedRealisation`: the realisation with the objects collapsed to a point.
* `HigherCat.Based.collapsedAdjunction`: the two are adjoint.
* `HigherCat.Based.doubleBased`, `HigherCat.Based.doubleCollapse`,
  `HigherCat.Based.doubleAdjunction`: the same for two directions.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed
open CobordismProgram (shape diagonalAlong diagonalEquiv diagonalEquiv_comp diagonalEquiv_comp_map
  toSing toSingAt)
open CobordismProgram.Bisimplicial (diag vertexToDiag vertexToDiag_naturality fromZero)

namespace HigherCat.Based

noncomputable section

/-! ### Maps out of the simplices -/

/-- The vertices of the simplices, as constant simplicial sets. -/
def vertexSets : SimplexCategory ⥤ SSet.{0} :=
  coyoneda.obj (op ⦋0⦌) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The vertices of the simplices in the simplices. -/
def vertexSets.ι : vertexSets ⟶ shape (𝟭 SimplexCategory) where
  app k :=
    { app := fun t => ↾fun v => ⟨SimplexCategory.isTerminalZero.from t.unop ≫ v⟩
      naturality := fun t t' f => by
        ext v
        exact congrArg ULift.up ((congrArg (fun g => g ≫ v)
          (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (Category.assoc _ _ _)) }
  naturality k k' f := by
    ext t v
    exact congrArg ULift.up (Category.assoc _ _ _).symm

/-- The powers of a simplicial set by the simplices. -/
abbrev simplexPowers : SSet.{0} ⥤ SimplicialObject SSet.{0} :=
  ((shape (𝟭 SimplexCategory)).op ⋙ internalHom).flip

/-- The powers of a simplicial set by the sets of vertices of the simplices. -/
abbrev vertexSetPowers : SSet.{0} ⥤ SimplicialObject SSet.{0} :=
  (vertexSets.op ⋙ internalHom).flip

/-- The values at the vertices of the maps out of the simplices. -/
def atVertices (W : SSet.{0}) : simplexPowers.obj W ⟶ vertexSetPowers.obj W :=
  Functor.whiskerRight (NatTrans.op vertexSets.ι) (internalHom.flip.obj W)

theorem atVertices_naturality {W W' : SSet.{0}} (f : W ⟶ W') :
    simplexPowers.map f ≫ atVertices W' = atVertices W ≫ vertexSetPowers.map f :=
  NatTrans.ext (funext fun k => (internalHom.map (vertexSets.ι.app k.unop).op).naturality f)

/-- The diagonal of a simplicial space is its diagonal along the identity. -/
def diagonalIso : diagonalAlong (𝟭 SimplexCategory) ≅ diag :=
  NatIso.ofComponents (fun Z => NatIso.ofComponents (fun q => Iso.refl _) fun {q q'} f => by
    ext x
    exact NatTrans.naturality_apply (Z.map f) f x) fun f => by
    ext q x
    rfl

variable {Z Z' : SimplicialObject SSet.{0}} {X X' : Under (𝟙_ SSet.{0})}

/-- The maps out of the realisation of a simplicial space, as maps into the powers by the
simplices. -/
def diagEquiv (Z : SimplicialObject SSet.{0}) (W : SSet.{0}) :
    (diag.obj Z ⟶ W) ≃ (Z ⟶ simplexPowers.obj W) :=
  (diagonalIso.app Z).homFromEquiv.symm.trans (diagonalEquiv Z W).symm

theorem diagEquiv_comp (f : Z' ⟶ Z) {W : SSet.{0}} (j : diag.obj Z ⟶ W) :
    diagEquiv Z' W (diag.map f ≫ j) = f ≫ diagEquiv Z W j := by
  refine (diagonalEquiv Z' W).symm_apply_eq.2 (Eq.trans ?_ (diagonalEquiv_comp f _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((diagonalEquiv Z W).apply_symm_apply _).symm)
  rfl

theorem diagEquiv_comp_map {W W' : SSet.{0}} (j : diag.obj Z ⟶ W) (p : W ⟶ W') :
    diagEquiv Z W' (j ≫ p) = diagEquiv Z W j ≫ simplexPowers.map p := by
  refine (diagonalEquiv Z W').symm_apply_eq.2 (Eq.trans ?_ (diagonalEquiv_comp_map _ p).symm)
  refine Eq.trans ?_ (congrArg (· ≫ p) ((diagonalEquiv Z W).apply_symm_apply _).symm)
  rfl

/-! ### The based simplices -/

/-- The constant simplicial space on the point. -/
abbrev pointSpace : SimplicialObject SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ SSet.{0})

/-- The map of a simplicial space to the point. -/
def toPoint (Z : SimplicialObject SSet.{0}) : Z ⟶ pointSpace where
  app _ := toUnit _
  naturality _ _ _ := toUnit_unique _ _

theorem toPoint_unique (f g : Z ⟶ pointSpace) : f = g :=
  NatTrans.ext (funext fun _ => toUnit_unique _ _)

/-- The families that are constant at the base point. -/
def atBase (X : Under (𝟙_ SSet.{0})) : pointSpace ⟶ vertexSetPowers.obj X.right where
  app k := curry (toUnit _ ≫ X.hom)
  naturality k k' f := uncurry_injective (by
    refine (uncurry_natural_left _ _).trans (Eq.trans ?_ (uncurry_pre_app _ _ _).symm)
    refine (congrArg (_ ≫ ·) (uncurry_curry _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (uncurry_curry _)).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) (toUnit_unique _ _)).trans
      (Category.assoc _ _ _)))

theorem atBase_naturality (f : X ⟶ X') : atBase X ≫ vertexSetPowers.map f.right = atBase X' :=
  NatTrans.ext (funext fun k => uncurry_injective (by
    refine (uncurry_natural_right _ _).trans ?_
    refine (congrArg (· ≫ f.right) (uncurry_curry _)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (Under.w f)).trans (uncurry_curry _).symm))

/-- The simplices of a pointed simplicial set with all vertices at the base point, as a simplicial
space. -/
def basedSimplices : Under (𝟙_ SSet.{0}) ⥤ SimplicialObject SSet.{0} where
  obj X := pullback (atVertices X.right) (atBase X)
  map f := pullback.lift (pullback.fst _ _ ≫ simplexPowers.map f.right) (pullback.snd _ _) (by
    rw [Category.assoc, atVertices_naturality, pullback.condition_assoc, atBase_naturality])
  map_id X := by ext : 1 <;> simp
  map_comp f g := pullback.hom_ext
    (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc, Under.comp_right, Functor.map_comp])
    (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd])

/-- The based simplices among all maps out of the simplices. -/
def basedSimplices.ι (X : Under (𝟙_ SSet.{0})) :
    basedSimplices.obj X ⟶ simplexPowers.obj X.right :=
  pullback.fst _ _

theorem basedSimplices.map_ι (f : X ⟶ X') :
    basedSimplices.map f ≫ ι X' = ι X ≫ simplexPowers.map f.right :=
  pullback.lift_fst _ _ _

theorem basedSimplices.isPullback (X : Under (𝟙_ SSet.{0})) :
    IsPullback (ι X) (toPoint _) (atVertices X.right) (atBase X) := by
  rw [toPoint_unique (toPoint (basedSimplices.obj X)) (pullback.snd (atVertices _) (atBase X))]
  exact .of_hasPullback _ _

theorem basedSimplices.hom_ext {f g : Z ⟶ basedSimplices.obj X} (h : f ≫ ι X = g ≫ ι X) : f = g :=
  pullback.hom_ext h (toPoint_unique _ _)

/-- The maps into the based simplices. -/
def basedSimplices.equivSubtype (Z : SimplicialObject SSet.{0}) (X : Under (𝟙_ SSet.{0})) :
    (Z ⟶ basedSimplices.obj X) ≃ {u : Z ⟶ simplexPowers.obj X.right //
      u ≫ atVertices X.right = toPoint Z ≫ atBase X} where
  toFun g := ⟨g ≫ ι X, by
    rw [Category.assoc, (isPullback X).w, ← Category.assoc, toPoint_unique (g ≫ _) (toPoint Z)]⟩
  invFun u := (isPullback X).lift u.1 _ u.2
  left_inv _ := hom_ext ((isPullback X).lift_fst _ _ _)
  right_inv _ := Subtype.ext ((isPullback X).lift_fst _ _ _)

theorem uncurry_diagEquiv_atVertices {W : SSet.{0}} (j : diag.obj Z ⟶ W) (k : SimplexCategoryᵒᵖ) :
    uncurry ((diagEquiv Z W j ≫ atVertices W).app k) =
      vertexSets.ι.app k.unop ▷ Z.obj k ≫ toSingAt (diagonalIso.hom.app Z ≫ j) k :=
  (uncurry_pre_app _ _ _).trans (congrArg (_ ≫ ·) (uncurry_curry _))

theorem uncurry_toPoint_atBase (k : SimplexCategoryᵒᵖ) :
    uncurry ((toPoint Z ≫ atBase X).app k) =
      toUnit (vertexSets.obj k.unop ⊗ Z.obj k) ≫ X.hom := by
  refine (uncurry_natural_left (toUnit (Z.obj k)) (curry (toUnit _ ≫ X.hom))).trans ?_
  refine (congrArg (_ ≫ ·) (uncurry_curry (toUnit _ ≫ X.hom))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun t : vertexSets.obj k.unop ⊗ Z.obj k ⟶ 𝟙_ SSet.{0} => t ≫ X.hom)
    (toUnit_unique _ _)

/-- A map out of the realisation of a simplicial space takes the simplices to based simplices
exactly when it takes the objects to the base point. -/
theorem diagEquiv_atVertices_iff (j : diag.obj Z ⟶ X.right) :
    diagEquiv Z _ j ≫ atVertices X.right = toPoint Z ≫ atBase X ↔
      vertexToDiag Z ≫ j = toUnit _ ≫ X.hom := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (uncurry_diagEquiv_atVertices j (op ⦋0⦌)).symm.trans
      ((congrArg uncurry (NatTrans.congr_app h (op ⦋0⦌))).trans (uncurry_toPoint_atBase _))
    ext t z
    refine Eq.trans ?_ (congrArg (fun φ => φ.app t
      ((𝟙 _, z) : (vertexSets.obj ⦋0⦌ ⊗ Z.obj (op ⦋0⦌)).obj t)) h')
    exact congrArg (j.app t) (congrArg (fun g : op ⦋0⦌ ⟶ t => (Z.map g).app t z)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
  · refine NatTrans.ext (funext fun k => uncurry_injective ?_)
    refine (uncurry_diagEquiv_atVertices j k).trans (Eq.trans ?_ (uncurry_toPoint_atBase k).symm)
    ext t ⟨v, z⟩
    refine Eq.trans ?_ (congrArg (fun φ => φ.app t ((Z.map (Quiver.Hom.op v)).app t z)) h)
    exact congrArg (j.app t) (congrArg (fun φ : Z.obj k ⟶ Z.obj t => φ.app t z)
      (Z.map_comp (Quiver.Hom.op v) (fromZero t)))

/-! ### Collapsing the objects -/

/-- The realisation of a simplicial space with its objects collapsed to a point. -/
def collapsedRealisation : SimplicialObject SSet.{0} ⥤ Under (𝟙_ SSet.{0}) where
  obj Z := Under.mk (pushout.inr (vertexToDiag Z) (toUnit (Z _⦋0⦌)))
  map f := Under.homMk (pushout.desc (diag.map f ≫ pushout.inl _ _) (pushout.inr _ _) (by
    rw [← Category.assoc, vertexToDiag_naturality, Category.assoc, pushout.condition,
      ← Category.assoc, toUnit_unique (f.app _ ≫ _) (toUnit _)])) (pushout.inr_desc _ _ _)
  map_id Z := Under.UnderMorphism.ext (pushout.hom_ext (by simp) (by simp))
  map_comp f g := Under.UnderMorphism.ext (pushout.hom_ext
    (by simp [pushout.inl_desc, pushout.inl_desc_assoc])
    (by simp [pushout.inr_desc, pushout.inr_desc_assoc]))

/-- The map from the realisation that collapses the objects. -/
def collapse (Z : SimplicialObject SSet.{0}) : diag.obj Z ⟶ (collapsedRealisation.obj Z).right :=
  pushout.inl _ _

theorem isPushout_collapse (Z : SimplicialObject SSet.{0}) :
    IsPushout (vertexToDiag Z) (toUnit _) (collapse Z) (collapsedRealisation.obj Z).hom :=
  .of_hasPushout _ _

theorem collapse_naturality (f : Z ⟶ Z') :
    collapse Z ≫ (collapsedRealisation.map f).right = diag.map f ≫ collapse Z' :=
  pushout.inl_desc _ _ _

/-- The pointed maps out of the collapsed realisation. -/
def collapsedRealisation.equivSubtype (Z : SimplicialObject SSet.{0}) (X : Under (𝟙_ SSet.{0})) :
    (collapsedRealisation.obj Z ⟶ X) ≃
      {j : diag.obj Z ⟶ X.right // vertexToDiag Z ≫ j = toUnit _ ≫ X.hom} where
  toFun g := ⟨collapse Z ≫ g.right, (pushout.condition_assoc _).trans
    (congrArg (toUnit _ ≫ ·) (Under.w g))⟩
  invFun j := Under.homMk ((isPushout_collapse Z).desc j.1 X.hom j.2)
    ((isPushout_collapse Z).inr_desc _ _ _)
  left_inv g := Under.UnderMorphism.ext ((isPushout_collapse Z).hom_ext
    ((isPushout_collapse Z).inl_desc _ _ _)
    (((isPushout_collapse Z).inr_desc _ _ _).trans (Under.w g).symm))
  right_inv _ := Subtype.ext ((isPushout_collapse Z).inl_desc _ _ _)

/-- The pointed maps out of the collapsed realisation, as maps into the based simplices. -/
def collapsedEquiv (Z : SimplicialObject SSet.{0}) (X : Under (𝟙_ SSet.{0})) :
    (collapsedRealisation.obj Z ⟶ X) ≃ (Z ⟶ basedSimplices.obj X) :=
  (collapsedRealisation.equivSubtype Z X).trans
    (((diagEquiv Z X.right).subtypeEquiv fun j => (diagEquiv_atVertices_iff j).symm).trans
      (basedSimplices.equivSubtype Z X).symm)

theorem collapsedEquiv_ι (g : collapsedRealisation.obj Z ⟶ X) :
    collapsedEquiv Z X g ≫ basedSimplices.ι X = diagEquiv Z X.right (collapse Z ≫ g.right) :=
  (basedSimplices.isPullback X).lift_fst _ _ _

theorem collapsedEquiv_comp (f : Z' ⟶ Z) (g : collapsedRealisation.obj Z ⟶ X) :
    collapsedEquiv Z' X (collapsedRealisation.map f ≫ g) = f ≫ collapsedEquiv Z X g :=
  basedSimplices.hom_ext (by
    rw [Category.assoc, collapsedEquiv_ι, collapsedEquiv_ι, ← diagEquiv_comp, Under.comp_right,
      ← Category.assoc, collapse_naturality, Category.assoc])

theorem collapsedEquiv_comp_map (g : collapsedRealisation.obj Z ⟶ X) (f : X ⟶ X') :
    collapsedEquiv Z X' (g ≫ f) = collapsedEquiv Z X g ≫ basedSimplices.map f :=
  basedSimplices.hom_ext (by
    rw [Category.assoc, basedSimplices.map_ι, ← Category.assoc, collapsedEquiv_ι, collapsedEquiv_ι,
      ← diagEquiv_comp_map, Under.comp_right, Category.assoc])

/-- Collapsing the objects of a simplicial space is left adjoint to taking the simplices with
all vertices at the base point. -/
def collapsedAdjunction : collapsedRealisation ⊣ basedSimplices :=
  Adjunction.mkOfHomEquiv
    { homEquiv := collapsedEquiv
      homEquiv_naturality_left_symm := fun f g => (collapsedEquiv _ _).symm_apply_eq.2
        ((congrArg (f ≫ ·) ((collapsedEquiv _ _).apply_symm_apply g).symm).trans
          (collapsedEquiv_comp f _).symm)
      homEquiv_naturality_right := collapsedEquiv_comp_map }

/-! ### The based simplices as a simplicial pointed space -/

/-- The only simplex of dimension zero with its vertex at the base point is the base point. -/
theorem basedSimplices.zero_ext {W : SSet.{0}} (f g : W ⟶ (basedSimplices.obj X) _⦋0⦌) : f = g := by
  have sq := (isPullback X).map ((evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋0⦌))
  refine sq.hom_ext (uncurry_injective ?_) (toUnit_unique _ _)
  have w (h : W ⟶ (basedSimplices.obj X) _⦋0⦌) :
      vertexSets.ι.app ⦋0⦌ ▷ W ≫ uncurry (h ≫ (ι X).app (op ⦋0⦌)) =
        uncurry (toUnit W ≫ (atBase X).app (op ⦋0⦌)) :=
    (uncurry_pre_app _ _ _).symm.trans (congrArg uncurry ((Category.assoc _ _ _).trans
      ((congrArg (h ≫ ·) sq.w).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (atBase X).app (op ⦋0⦌)) (toUnit_unique _ _))))))
  ext t ⟨s, x⟩
  obtain rfl : s = (vertexSets.ι.app ⦋0⦌).app t (𝟙 _) :=
    Equiv.ulift.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact congrArg (fun φ => φ.app t ((𝟙 _, x) : (vertexSets.obj ⦋0⦌ ⊗ W).obj t))
    ((w f).trans (w g).symm)

/-- The constant simplices at the base point. -/
def basedPoint (X : Under (𝟙_ SSet.{0})) : pointSpace ⟶ basedSimplices.obj X :=
  (basedSimplices.equivSubtype pointSpace X).symm ⟨diagEquiv _ _ (toUnit _ ≫ X.hom),
    (diagEquiv_atVertices_iff _).2 ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ X.hom) (toUnit_unique _ _)))⟩

theorem basedPoint_app (X : Under (𝟙_ SSet.{0})) (k : SimplexCategoryᵒᵖ) : (basedPoint X).app k =
    (basedPoint X).app (op ⦋0⦌) ≫ (basedSimplices.obj X).map (fromZero k) :=
  (Category.id_comp _).symm.trans ((basedPoint X).naturality (fromZero k))

theorem basedPoint_map (f : X ⟶ X') : basedPoint X ≫ basedSimplices.map f = basedPoint X' := by
  refine NatTrans.ext (funext fun k => ?_)
  rw [basedPoint_app, NatTrans.comp_app, basedPoint_app, Category.assoc,
    (basedSimplices.map f).naturality, ← Category.assoc]
  exact congrArg (· ≫ _) (basedSimplices.zero_ext _ _)

/-- The simplices of a pointed simplicial set with all vertices at the base point, as a simplicial
pointed space. -/
def pointedSimplices : Under (𝟙_ SSet.{0}) ⥤ SimplexCategoryᵒᵖ ⥤ Under (𝟙_ SSet.{0}) where
  obj X := (basedSimplices.obj X).toUnder _ (fun k => (basedPoint X).app k) fun g =>
    ((basedPoint X).naturality g).symm.trans (Category.id_comp _)
  map f :=
    { app := fun k => Under.homMk ((basedSimplices.map f).app k)
        (NatTrans.congr_app (basedPoint_map f) k)
      naturality := fun _ _ g => Under.UnderMorphism.ext ((basedSimplices.map f).naturality g) }
  map_id X := NatTrans.ext (funext fun k => Under.UnderMorphism.ext
    (NatTrans.congr_app (basedSimplices.map_id X) k))
  map_comp f g := NatTrans.ext (funext fun k => Under.UnderMorphism.ext
    (NatTrans.congr_app (basedSimplices.map_comp f g) k))

/-- The spaces of a simplicial pointed space. -/
abbrev forgetPoints : (SimplexCategoryᵒᵖ ⥤ Under (𝟙_ SSet.{0})) ⥤ SimplicialObject SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj (Under.forget _)

/-- The maps of a simplicial pointed space into the based simplices keep the base points. -/
def pointedEquiv (W : SimplexCategoryᵒᵖ ⥤ Under (𝟙_ SSet.{0})) (X : Under (𝟙_ SSet.{0})) :
    (forgetPoints.obj W ⟶ basedSimplices.obj X) ≃ (W ⟶ pointedSimplices.obj X) where
  toFun h :=
    { app := fun k => Under.homMk (h.app k) (by
        have e : (W.obj k).hom = (W.obj (op ⦋0⦌)).hom ≫ (W.map (fromZero k)).right :=
          (Under.w _).symm
        refine (congrArg (· ≫ h.app k) e).trans ((Category.assoc _ _ _).trans
          (Eq.trans ?_ (basedPoint_app X k).symm))
        refine (congrArg (_ ≫ ·) (h.naturality (fromZero k))).trans
          ((Category.assoc _ _ _).symm.trans ?_)
        exact congrArg (· ≫ _) (basedSimplices.zero_ext _ _))
      naturality := fun _ _ g => Under.UnderMorphism.ext (h.naturality g) }
  invFun g :=
    { app := fun k => (g.app k).right
      naturality := fun _ _ f => congrArg CommaMorphism.right (g.naturality f) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Collapsing the objects of a simplicial pointed space is left adjoint to taking the simplices
with all vertices at the base point. -/
def pointedAdjunction : forgetPoints ⋙ collapsedRealisation ⊣ pointedSimplices :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun W X => (collapsedEquiv _ X).trans (pointedEquiv W X)
      homEquiv_naturality_left_symm := fun {W W' X} f g => by
        refine ((collapsedEquiv _ X).trans (pointedEquiv W X)).symm_apply_eq.2 ?_
        obtain ⟨g', rfl⟩ := ((collapsedEquiv _ X).trans (pointedEquiv W' X)).surjective g
        rw [Equiv.symm_apply_apply]
        exact congrArg (pointedEquiv W X) (collapsedEquiv_comp (forgetPoints.map f) g').symm
      homEquiv_naturality_right := fun {W X X'} g f =>
        congrArg (pointedEquiv W X') (collapsedEquiv_comp_map g f) }

/-! ### Two directions -/

/-- The realisation of a bisimplicial space with its objects and its arrows in the first direction
collapsed to a point. -/
def doubleCollapse : SimplicialObject (SimplicialObject SSet.{0}) ⥤ Under (𝟙_ SSet.{0}) :=
  (Functor.whiskeringRight _ _ _).obj collapsedRealisation ⋙ forgetPoints ⋙ collapsedRealisation

/-- The maps of products of two simplices to a pointed simplicial set that are the base point
where one of the directions is constant, as a bisimplicial space. -/
def doubleBased : Under (𝟙_ SSet.{0}) ⥤ SimplicialObject (SimplicialObject SSet.{0}) :=
  pointedSimplices ⋙ (Functor.whiskeringRight _ _ _).obj basedSimplices

/-- The two constructions are adjoint. -/
def doubleAdjunction : doubleCollapse ⊣ doubleBased :=
  (collapsedAdjunction.whiskerRight _).comp pointedAdjunction

end

end HigherCat.Based

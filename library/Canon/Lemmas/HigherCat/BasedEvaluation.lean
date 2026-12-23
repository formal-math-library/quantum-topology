/-
Maps to spaces of based maps, as maps out of products.
-/
import Canon.Lemmas.HigherCat.BasedSimplices
import Canon.Lemmas.HigherCat.PointedSpaces

/-!
# Evaluation of based maps

A map to the space of maps that are the base point on a part of their source is a map out of a
product that is the base point on this part.  So the based simplices of a pointed simplicial set,
also those in two directions, are described by the maps into them.

## Main definitions

* `HigherCat.relativeMaps.eval`, `HigherCat.relativeMaps.lift`: the maps to spaces of relative maps.
* `HigherCat.Based.basedSimplices.eval`, `HigherCat.Based.doubleBased.eval`: the maps to the based
  simplices in one and two directions.

## Main results

* `HigherCat.Based.basedSimplices.exists_eval_eq_iff`: which maps out of products come from maps to
  the based simplices.
* `HigherCat.Based.doubleBased.exists_eval_eq_iff`: the same for two directions.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed
open CobordismProgram (shape)

noncomputable section

namespace HigherCat

variable {W W' : SSet.{0}}

/-! ### Relative maps -/

namespace relativeMaps

variable {L A L' A' Y Y' : SSet.{0}} {i : L ⟶ A} {i' : L' ⟶ A'} {x : Y _⦋0⦌} {x' : Y' _⦋0⦌}

/-- A map to a space of relative maps, as a map out of a product. -/
def eval (g : W ⟶ relativeMaps i Y x) : A ⊗ W ⟶ Y :=
  uncurry (g ≫ forget i Y x)

theorem eval_comp (f : W' ⟶ W) (g : W ⟶ relativeMaps i Y x) : eval (f ≫ g) = _ ◁ f ≫ eval g :=
  (congrArg uncurry (Category.assoc _ _ _)).trans (uncurry_natural_left _ _)

theorem eval_injective : Function.Injective (eval : (W ⟶ relativeMaps i Y x) → _) := fun _ _ h =>
  hom_ext (uncurry_injective h)

theorem eval_comp_map (g : W ⟶ relativeMaps i Y x) {l : L' ⟶ L} {a : A' ⟶ A}
    (h : i' ≫ a = l ≫ i) {f : Y ⟶ Y'} (hf : f.app _ x = x') :
    eval (g ≫ map h hf) = a ▷ W ≫ eval g ≫ f := by
  refine (congrArg uncurry ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
    (map_forget h hf)).trans ?_))).trans ((uncurry_natural_right _ _).trans
      ((congrArg (· ≫ f) (uncurry_pre_app _ _ _)).trans (Category.assoc _ _ _)))
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

theorem uncurry_const (x : Y _⦋0⦌) (W : SSet.{0}) :
    uncurry (SSet.stdSimplex.isTerminalObj₀.from W ≫ curry (SSet.const x)) =
      (SSet.const x : L ⊗ W ⟶ Y) :=
  (uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·) (uncurry_curry _)).trans
    (SSet.comp_const _ _))

/-- Relative maps are constant on the part. -/
theorem whiskerRight_eval (g : W ⟶ relativeMaps i Y x) : i ▷ W ≫ eval g = SSet.const x := by
  refine (uncurry_pre_app _ _ _).symm.trans (Eq.trans (congrArg uncurry ?_) (uncurry_const x W))
  exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))))

/-- A map out of a product that is constant on a part, as a map to a space of relative maps. -/
def lift (f : A ⊗ W ⟶ Y) (h : i ▷ W ≫ f = SSet.const x) : W ⟶ relativeMaps i Y x :=
  pullback.lift (curry f) (SSet.stdSimplex.isTerminalObj₀.from W) (uncurry_injective
    ((uncurry_pre_app _ _ _).trans ((congrArg (_ ≫ ·) (uncurry_curry _)).trans
      (h.trans (uncurry_const x W).symm))))

theorem eval_lift (f : A ⊗ W ⟶ Y) (h : i ▷ W ≫ f = SSet.const x) : eval (lift f h) = f :=
  (congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _)

variable {J : Type*} [Category* J] {D E : J ⥤ SSet.{0}} (t : D ⟶ E) {X X' : PointedSpace}
  {j j' : Jᵒᵖ}

theorem eval_comp_pointedMaps_obj_map (g : W ⟶ ((pointedMaps t).obj X).obj j) (θ : j ⟶ j') :
    eval (i := t.app j'.unop) (x := X.point) (g ≫ ((pointedMaps t).obj X).map θ) =
      E.map θ.unop ▷ W ≫ eval (i := t.app j.unop) (x := X.point) g :=
  (eval_comp_map g (t.naturality θ.unop).symm (f := 𝟙 _) rfl).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

theorem eval_comp_pointedMaps_map_app (g : W ⟶ ((pointedMaps t).obj X).obj j) (f : X ⟶ X') :
    eval (i := t.app j.unop) (x := X'.point) (g ≫ ((pointedMaps t).map f).app j) =
      eval (i := t.app j.unop) (x := X.point) g ≫ f.1 :=
  (eval_comp_map (l := 𝟙 _) (a := 𝟙 _) g
    ((Category.comp_id _).trans (Category.id_comp _).symm) f.2.1).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))

end relativeMaps

namespace Based

variable {X X' : Under (𝟙_ SSet.{0})} {k k' l l' : SimplexCategoryᵒᵖ}

/-! ### Based simplices -/

namespace basedSimplices

/-- A map to the based simplices of one dimension, as a map out of a product with the simplex. -/
def eval (g : W ⟶ (basedSimplices.obj X).obj k) :
    (shape (𝟭 SimplexCategory)).obj k.unop ⊗ W ⟶ X.right :=
  uncurry (g ≫ (ι X).app k)

theorem eval_comp (f : W' ⟶ W) (g : W ⟶ (basedSimplices.obj X).obj k) :
    eval (f ≫ g) = _ ◁ f ≫ eval g :=
  (congrArg uncurry (Category.assoc _ _ _)).trans (uncurry_natural_left _ _)

theorem eval_comp_app (g : W ⟶ (basedSimplices.obj X).obj k) (f : X ⟶ X') :
    eval (g ≫ (basedSimplices.map f).app k) = eval g ≫ f.right := by
  refine Eq.trans (congrArg uncurry ((Category.assoc _ _ _).trans ?_)) (uncurry_natural_right _ _)
  exact (congrArg (g ≫ ·) (NatTrans.congr_app (map_ι f) k)).trans (Category.assoc _ _ _).symm

theorem eval_comp_map (g : W ⟶ (basedSimplices.obj X).obj k) (θ : k ⟶ k') :
    eval (g ≫ (basedSimplices.obj X).map θ) =
      (shape (𝟭 SimplexCategory)).map θ.unop ▷ W ≫ eval g := by
  refine Eq.trans (congrArg uncurry ((Category.assoc _ _ _).trans ?_)) (uncurry_pre_app _ _ _)
  exact (congrArg (g ≫ ·) ((ι X).naturality θ)).trans (Category.assoc _ _ _).symm

/-- The based simplices of one dimension are the maps out of the simplex that are the base point at
the vertices. -/
theorem isPullback_app (X : Under (𝟙_ SSet.{0})) (k : SimplexCategoryᵒᵖ) :
    IsPullback ((ι X).app k) (toUnit _) ((atVertices X.right).app k) ((atBase X).app k) :=
  (isPullback X).map ((evaluation SimplexCategoryᵒᵖ SSet.{0}).obj k)

theorem eval_injective : Function.Injective (eval : (W ⟶ (basedSimplices.obj X).obj k) → _) :=
  fun _ _ h => (isPullback_app X k).hom_ext (uncurry_injective h) (toUnit_unique _ _)

/-- The maps out of a product with a simplex that come from maps to the based simplices are those
that are the base point at the vertices. -/
theorem exists_eval_eq_iff (f : (shape (𝟭 SimplexCategory)).obj k.unop ⊗ W ⟶ X.right) :
    (∃ g : W ⟶ (basedSimplices.obj X).obj k, eval g = f) ↔
      vertexSets.ι.app k.unop ▷ W ≫ f = toUnit _ ≫ X.hom := by
  have h₀ : uncurry (toUnit W ≫ (atBase X).app k) = toUnit _ ≫ X.hom :=
    (uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·) (uncurry_curry _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) (toUnit_unique _ _))))
  constructor
  · rintro ⟨g, rfl⟩
    refine (uncurry_pre_app _ _ _).symm.trans (Eq.trans (congrArg uncurry ?_) h₀)
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (isPullback_app X k).w).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toUnit_unique _ _))))
  · intro h
    refine ⟨(isPullback_app X k).lift (curry f) (toUnit _) (uncurry_injective ?_), ?_⟩
    · exact (uncurry_pre_app _ _ _).trans ((congrArg (_ ≫ ·) (uncurry_curry _)).trans
        (h.trans h₀.symm))
    · exact (congrArg uncurry ((isPullback_app X k).lift_fst _ _ _)).trans (uncurry_curry _)

theorem eval_basedPoint (X : Under (𝟙_ SSet.{0})) (k : SimplexCategoryᵒᵖ) :
    eval ((basedPoint X).app k) = toUnit _ ≫ X.hom := by
  refine (congrArg uncurry (NatTrans.congr_app
    ((isPullback X).lift_fst _ _ _ : basedPoint X ≫ ι X = _) k)).trans ?_
  exact (uncurry_curry _).trans rfl

end basedSimplices

/-! ### Two directions -/

namespace doubleBased

/-- A map to the based simplices in two directions, as a map out of a product with two simplices. -/
def eval (g : W ⟶ ((doubleBased.obj X).obj k).obj l) : (shape (𝟭 SimplexCategory)).obj k.unop ⊗
    (shape (𝟭 SimplexCategory)).obj l.unop ⊗ W ⟶ X.right :=
  basedSimplices.eval (X := X) (basedSimplices.eval (X := (pointedSimplices.obj X).obj k) g)

theorem eval_comp (f : W' ⟶ W) (g : W ⟶ ((doubleBased.obj X).obj k).obj l) :
    eval (f ≫ g) = _ ◁ _ ◁ f ≫ eval g :=
  (congrArg (basedSimplices.eval (X := X)) (basedSimplices.eval_comp f g)).trans
    (basedSimplices.eval_comp _ _)

theorem eval_injective : Function.Injective (eval : (W ⟶ ((doubleBased.obj X).obj k).obj l) → _) :=
  fun _ _ h => basedSimplices.eval_injective (basedSimplices.eval_injective h)

theorem eval_comp_app (g : W ⟶ ((doubleBased.obj X).obj k).obj l) (f : X ⟶ X') :
    eval (g ≫ ((doubleBased.map f).app k).app l) = eval g ≫ f.right :=
  (congrArg (basedSimplices.eval (X := X')) (basedSimplices.eval_comp_app g _)).trans
    (basedSimplices.eval_comp_app (X := X) _ f)

theorem eval_comp_map (g : W ⟶ ((doubleBased.obj X).obj k).obj l) (θ : l ⟶ l') :
    eval (g ≫ ((doubleBased.obj X).obj k).map θ) =
      _ ◁ (shape (𝟭 SimplexCategory)).map θ.unop ▷ W ≫ eval g :=
  (congrArg (basedSimplices.eval (X := X)) (basedSimplices.eval_comp_map g θ)).trans
    (basedSimplices.eval_comp _ _)

theorem eval_comp_map_app (g : W ⟶ ((doubleBased.obj X).obj k).obj l) (θ : k ⟶ k') :
    eval (g ≫ ((doubleBased.obj X).map θ).app l) =
      (shape (𝟭 SimplexCategory)).map θ.unop ▷ _ ≫ eval g :=
  (congrArg (basedSimplices.eval (X := X)) (basedSimplices.eval_comp_app g _)).trans
    (basedSimplices.eval_comp_map (X := X) _ θ)

/-- The maps out of a product with two simplices that come from maps to the based simplices in two
directions are those that are the base point at the vertices of each. -/
theorem exists_eval_eq_iff (f : (shape (𝟭 SimplexCategory)).obj k.unop ⊗
      (shape (𝟭 SimplexCategory)).obj l.unop ⊗ W ⟶ X.right) :
    (∃ g : W ⟶ ((doubleBased.obj X).obj k).obj l, eval g = f) ↔
      vertexSets.ι.app k.unop ▷ _ ≫ f = toUnit _ ≫ X.hom ∧
        _ ◁ vertexSets.ι.app l.unop ▷ W ≫ f = toUnit _ ≫ X.hom := by
  have key (h : (shape (𝟭 SimplexCategory)).obj l.unop ⊗ W ⟶ (basedSimplices.obj X).obj k) :
      (∃ g : W ⟶ ((doubleBased.obj X).obj k).obj l, basedSimplices.eval g = h) ↔
        _ ◁ vertexSets.ι.app l.unop ▷ W ≫ basedSimplices.eval h = toUnit _ ≫ X.hom := by
    refine (basedSimplices.exists_eval_eq_iff (X := (pointedSimplices.obj X).obj k) h).trans
      (basedSimplices.eval_injective.eq_iff.symm.trans ?_)
    refine Eq.congr (basedSimplices.eval_comp _ _) ((basedSimplices.eval_comp _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (basedSimplices.eval_basedPoint X k)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) (toUnit_unique _ _))
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(basedSimplices.exists_eval_eq_iff _).1 ⟨_, rfl⟩, (key _).1 ⟨g, rfl⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨f, rfl⟩ := (basedSimplices.exists_eval_eq_iff f).2 h
    obtain ⟨g, rfl⟩ := (key f).2 h'
    exact ⟨g, rfl⟩

end doubleBased

end Based

end HigherCat

end

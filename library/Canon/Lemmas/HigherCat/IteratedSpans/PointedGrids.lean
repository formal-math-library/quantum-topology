import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.IteratedSpans.Objects
import Canon.Lemmas.HigherCat.IteratedSpans.PointedSpans
import Canon.Lemmas.HigherCat.PartitionSpace
import Canon.Lemmas.HigherCat.PointOver

/-!
# The points of iterated spans of pointed spaces

A string of iterated spans of pointed spaces is a string of iterated spans of spaces with a point of
its largest value.  Under the degeneracies the largest value stays the same.  So the iterated spans
of pointed spaces over a degenerate grid of spaces are degenerate themselves.

## Main results

* `HigherCat.isWeakEquivalence_nerveMap_pointAt`: grids of pointed spaces are grids of spaces with a
  point of the largest value.
* `HigherCat.isHomotopyPullback_forgetPoint`: pointed spaces over a constant grid are constant.
-/

open CategoryTheory Simplicial Opposite Limits CartesianMonoidalCategory Supplements

namespace HigherCat

noncomputable section

variable {n m : ℕ} {k : Fin n → SimplexCategory}

/-- Transformations of diagrams of maps from their two parts. -/
def arrowDiagramHom {J : Type} [SmallCategory J] {F G : J × Fin 2 ⥤ SSet.{0}}
    (τ₀ : Prod.sectL J (0 : Fin 2) ⋙ F ⟶ Prod.sectL J 0 ⋙ G)
    (τ₁ : Prod.sectL J (1 : Fin 2) ⋙ F ⟶ Prod.sectL J 1 ⋙ G)
    (w : ∀ j, F.map (Prod.mkHom (𝟙 j) (homOfLE (Fin.zero_le 1))) ≫ τ₁.app j =
      τ₀.app j ≫ G.map (Prod.mkHom (𝟙 j) (homOfLE (Fin.zero_le 1)))) : F ⟶ G where
  app
    | (j, 0) => τ₀.app j
    | (j, 1) => τ₁.app j
  naturality
    | (i, 0), (j, 0), ⟨f, g⟩ => by
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact τ₀.naturality f
    | (i, 1), (j, 1), ⟨f, g⟩ => by
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact τ₁.naturality f
    | (i, 0), (j, 1), ⟨f, g⟩ => by
      have h (H : J × Fin 2 ⥤ SSet.{0}) : H.map (Prod.mkHom f g) =
          H.map (Prod.mkHom (𝟙 i) (homOfLE (Fin.zero_le 1))) ≫ H.map (Prod.mkHom f (𝟙 1)) := by
        rw [← H.map_comp]
        exact congrArg H.map (Prod.ext (Category.id_comp f).symm (Subsingleton.elim _ _))
      refine (congrArg (· ≫ τ₁.app j) (h F)).trans (Eq.trans ?_
        (congrArg (τ₀.app i ≫ ·) (h G)).symm)
      exact (Category.assoc _ _ _).trans ((congrArg (F.map _ ≫ ·) (τ₁.naturality f)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map _) (w i)).trans
          (Category.assoc _ _ _))))
    | (_, 1), (_, 0), ⟨_, g⟩ => absurd (leOfHom g) (show ¬(1 : Fin 2) ≤ 0 by decide)

/-- Contractible Kan complexes form a family of grids of iterated spans. -/
theorem isSpanFamily_of_toUnit {F : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}}
    (hF : ∀ x, SSet.KanComplex (F.obj x)) (h : ∀ x, IsWeakEquivalence (toUnit (F.obj x))) :
    IsSpanFamily F where
  kanComplex := hF
  isHomotopyPullback _ _ _ _ _ := isHomotopyPullback_of_isWeakEquivalence_toUnit (by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)) (h _) (h _) (h _) (h _)
  isWeakEquivalence _ _ _ _ := isWeakEquivalence_of_toUnit _ (h _) (h _)
  isWeakEquivalence_lift _ _ _ :=
    isWeakEquivalence_of_toUnit _ (h _) (isWeakEquivalence_toUnit_pi fun _ => h _)

variable (m k) in
/-- Grids of iterated spans of spaces. -/
abbrev SpaceGrids := EquivalenceCategory (IsSpanDiagram (∅ : Set (Fin 1)) m k)

variable (m k) in
/-- Grids of iterated spans of pointed spaces. -/
abbrev PointedGrids := EquivalenceCategory (IsSpanDiagram ({0} : Set (Fin 2)) m k)

variable (m k) in
/-- The grids of spaces under grids of pointed spaces. -/
abbrev forgetGrids : PointedGrids m k ⥤ SpaceGrids m k :=
  spanRestrict ((Functor.const (Fin 1)).obj (1 : Fin 2)) (fun _ h => h.elim) m k

/-- The values of grids of spaces at a shape. -/
abbrev gridValue (x : SpanShape m k) : SpaceGrids m k ⥤ SSet.{0} :=
  EquivalenceCategory.forget _ ⋙ (evaluation _ _).obj (op x, 0)

/-- A grid of pointed spaces as a grid of spaces with a point of its value at a shape. -/
def pointAt (x : SpanShape m k) : PointedGrids m k ⥤ Grothendieck (pointsOver (gridValue x)) :=
  pointsOver.lift (forgetGrids m k)
    (W := EquivalenceCategory.forget _ ⋙ (evaluation _ _).obj (op x, 0))
    (Functor.whiskerLeft _ ((evaluation _ _).map (Prod.mkHom (𝟙 (op x)) (homOfLE (Fin.zero_le 1)))))
    (fun F => (F.property.1 0).kanComplex (op x)) fun F => F.property.2 0 rfl (op x)

/-- A transformation as a diagram of maps. -/
def arrowDiagram {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}} (α : F ⟶ G) :
    J × Fin 2 ⥤ SSet.{0} :=
  Functor.uncurry.obj (ComposableArrows.mk₁ α).flip

variable {x : SpanShape m k} (hx : IsTop x)

/-- The largest shape contains all others. -/
def isInitialOp : IsInitial (op x) :=
  .ofUniqueHom (fun y => (homOfLE (hx y.unop)).op) fun _ _ => Subsingleton.elim _ _

/-- A grid of spaces with a point of its largest value as a grid of pointed spaces. -/
def withPoint : Grothendieck (pointsOver (gridValue x)) ⥤ PointedGrids m k where
  obj X := ⟨arrowDiagram (fromPoint (isInitialOp hx) (Prod.sectL _ 0 ⋙ X.base.diagram) X.fiber),
    Fin.forall_fin_two.2 ⟨isSpanFamily_of_toUnit (fun _ => X.fiber.kanComplex) fun _ =>
      X.fiber.isWeakEquivalence, X.base.property.1 0⟩, by
    rintro _ rfl _
    exact X.fiber.isWeakEquivalence⟩
  map {X Y} f := ⟨arrowDiagramHom
    { app := fun _ => pointsOver.spaceMap f, naturality := fun _ _ _ => rfl }
    (Functor.whiskerLeft (Prod.sectL _ 0) f.base.1) (fun j => fromPoint_naturality (isInitialOp hx)
      (Functor.whiskerLeft (Prod.sectL _ 0) f.base.1) f.fiber j), Prod.forall.2 fun _ =>
        Fin.forall_fin_two.2 ⟨isWeakEquivalence_of_toUnit _ X.fiber.isWeakEquivalence
          Y.fiber.isWeakEquivalence, f.base.2 _⟩⟩
  map_id _ := Subtype.ext (NatTrans.ext (funext (Prod.forall.2 fun _ =>
    Fin.forall_fin_two.2 ⟨pointsOver.spaceMap_id, rfl⟩)))
  map_comp f g := Subtype.ext (NatTrans.ext (funext (Prod.forall.2 fun _ =>
    Fin.forall_fin_two.2 ⟨pointsOver.spaceMap_comp f g, rfl⟩)))

/-- A grid of pointed spaces contains the one given by a point of its largest value. -/
def fromWithPoint : pointAt x ⋙ withPoint hx ⟶ 𝟭 _ where
  app F :=
    have h {a b c : (SpanShape m k)ᵒᵖ × Fin 2} (f : a ⟶ b) (g : b ⟶ c) (l : a ⟶ c) :
        F.diagram.map f ≫ F.diagram.map g = F.diagram.map l := by
      rw [← F.diagram.map_comp]
      exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    ⟨arrowDiagramHom
      { app y := F.diagram.map (Prod.mkHom ((isInitialOp hx).to y) (𝟙 0))
        naturality _ _ _ := (Category.id_comp _).trans (h _ _ _).symm }
      { app y := 𝟙 _, naturality := fun _ _ _ => rfl }
      (fun j => (h _ _ (Prod.mkHom ((isInitialOp hx).to j) (homOfLE (Fin.zero_le 1)))).trans
        (h _ _ _).symm),
      Prod.forall.2 fun y => Fin.forall_fin_two.2
        ⟨isWeakEquivalence_of_toUnit _ (F.property.2 0 rfl _) (F.property.2 0 rfl _),
          isWeakEquivalence_id _⟩⟩
  naturality F G f := Subtype.ext (NatTrans.ext (funext (Prod.forall.2 fun y =>
    Fin.forall_fin_two.2 ⟨(f.1.naturality (Prod.mkHom ((isInitialOp hx).to y) (𝟙 0))).symm, rfl⟩)))

/-- A grid of spaces with a point of its largest value is given by the grid of pointed spaces. -/
def toPointAt : withPoint hx ⋙ pointAt x ⟶ 𝟭 _ where
  app X :=
    have h {a b c : (SpanShape m k)ᵒᵖ × Fin 1} (f : a ⟶ b) (g : b ⟶ c) (l : a ⟶ c) :
        X.base.diagram.map f ≫ X.base.diagram.map g = X.base.diagram.map l := by
      rw [← X.base.diagram.map_comp]
      exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    ⟨⟨{ app a := X.base.diagram.map (Prod.mkHom (𝟙 a.1) (homOfLE (Fin.zero_le a.2)))
        naturality a b f := (h _ _ (Prod.mkHom f.1 (homOfLE (Fin.zero_le b.2)))).trans
          (h _ _ _).symm }, fun a => by
      obtain ⟨y, r⟩ := a
      obtain rfl : r = 0 := Subsingleton.elim _ _
      have e := h (𝟙 (y, (0 : Fin 1))) (Prod.mkHom (𝟙 y) (homOfLE (Fin.zero_le 0))) (𝟙 _)
      rw [X.base.diagram.map_id, Category.id_comp] at e
      change IsWeakEquivalence (X.base.diagram.map _)
      exact e ▸ isWeakEquivalence_id _⟩, ⟨𝟙 _, by
      exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans ((congrArg
        (X.fiber.map ≫ ·) ((X.base.diagram.map_id _).symm.trans (h _ _ _).symm)).trans
          (Category.assoc _ _ _).symm))⟩⟩
  naturality X Y f := pointsOver.hom_ext (Subtype.ext (NatTrans.ext (funext fun a =>
    (f.base.1.naturality (Prod.mkHom (𝟙 a.1) (homOfLE (Fin.zero_le a.2)))).symm))) (by
      refine (pointsOver.spaceMap_comp _ _).trans (Eq.trans ?_ (pointsOver.spaceMap_comp _ _).symm)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

include hx in
/-- A grid of pointed spaces is a grid of spaces with a point of its largest value. -/
theorem isWeakEquivalence_nerveMap_pointAt : IsWeakEquivalence (nerveMap (pointAt x)) :=
  isWeakEquivalence_of_homotopyInverse _ (nerveMap (withPoint hx))
    (homotopyClass_nerveMap_eq (fromWithPoint hx)) (homotopyClass_nerveMap_eq (toPointAt hx))

/-- Reindexing grids of pointed spaces is a base change, if the largest shape goes to the largest
one. -/
theorem isHomotopyPullback_forgetGrids {m m' : SegalGamma} {k k' : Fin n → SimplexCategory}
    (g : m ⟶ m') (h : k' ⟶ k) {x : SpanShape m' k'} (hx : IsTop x)
    (hx' : IsTop (SpanShape.map g h x)) :
    IsHomotopyPullback (nerveMap (forgetGrids m k)) (nerveMap (spanReindex {0} g h))
      (nerveMap (spanReindex ∅ g h)) (nerveMap (forgetGrids m' k')) := by
  have key := isHomotopyPullback_pointsOver (V := gridValue x) (spanReindex ∅ g h)
    (fun F => (F.property.1 0).kanComplex (op x)) fun _ _ f => f.2 _
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (a := nerveMap (forgetGrids m k))
    (b := nerveMap (spanReindex {0} g h)) (f := nerveMap (spanReindex ∅ g h))
    (g := nerveMap (forgetGrids m' k')) (isWeakEquivalence_nerveMap_pointAt hx')
    (isWeakEquivalence_id (nerve (SpaceGrids m k))) (isWeakEquivalence_nerveMap_pointAt hx)
    (isWeakEquivalence_id (nerve (SpaceGrids m' k'))) rfl rfl rfl rfl rfl key.w).2 key

/-- The largest shape. -/
def SpanShape.top (m : ℕ) (k : Fin n → SimplexCategory) : SpanShape m k :=
  ⟨fun _ => ⟨(0, Fin.last _), Fin.zero_le _⟩, {0}ᶜ, by simp⟩

theorem SpanShape.isTop_top : IsTop (top m k) := fun y =>
  ⟨fun _ => ⟨Fin.zero_le _, Fin.le_last _⟩, Set.subset_compl_singleton_iff.2 y.zero_notMem⟩

/-- **Pointed spaces over a constant grid are constant.** The iterated spans of pointed spaces whose
spaces form a degenerate grid are degenerate. -/
theorem isHomotopyPullback_forgetPoint (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback (((pointedSpans n).obj (1 : ℕ)).map (toZero K.unop).op)
      (((forgetPoint n).app (1 : ℕ)).app (op (zeroIndex n))) (((forgetPoint n).app (1 : ℕ)).app K)
      (((spaceSpans n).obj (1 : ℕ)).map (toZero K.unop).op) := by
  have h := (CobordismSingularities.Pullback.isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_forgetGrids (m := (1 : ℕ)) (m' := (1 : ℕ)) (𝟙 _) (toZero K.unop)
      (SpanShape.isTop_top (m := 1)) fun y => ⟨fun _ => (Subsingleton.elim _ _).le,
        fun _ ha h₀ => y.zero_notMem (Set.mem_of_eq_of_mem h₀.symm ha)⟩)
  have hu {X : SSet.{1}} := isWeakEquivalence_kanReplacementUnit_app X
  exact (isHomotopyPullback_iff_of_isWeakEquivalence hu hu hu hu (kanReplacementUnit.naturality _)
    (kanReplacementUnit.naturality _) (kanReplacementUnit.naturality _)
    (kanReplacementUnit.naturality _) h.w ((kanReplacement.map_comp _ _).symm.trans
      ((congrArg kanReplacement.map h.w).trans (kanReplacement.map_comp _ _)))).1 h

end

end HigherCat

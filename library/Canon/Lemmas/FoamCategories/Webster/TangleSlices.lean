/-
Every coloured ribbon tangle is a composite of slices.
-/
import Canon.Lemmas.FoamCategories.Webster.DiagramMoves
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.TwistKink

/-!
# Slices of coloured ribbon tangles

Crossings of rows are composites of crossings of two ends by the hexagons, and full twists of
rows reduce to those of one end by the balancing axiom. A full twist of one end is a curl, so
every ribbon tangle is a composite of crossings of two ends, cups and caps beside parallel
strands, and of rebracketings.

## Main results

* `FoamCat.Webster.IsSliced.of_tangles`: every ribbon tangle is such a composite.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace FoamCat.Webster

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The graphs of one slice: the two crossings of two ends, the cups and the caps. -/
inductive IsSliceGraph : ∀ {M M' : List (V × Bool)}, (graphRow M ⟶ graphRow M') → Prop
  | crossing (a b : V × Bool) : IsSliceGraph (M := [a, b]) (M' := [b, a])
      (GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of b)))
  | crossingInv (a b : V × Bool) : IsSliceGraph (M := [b, a]) (M' := [a, b])
      (GraphCat.homMk (RibbonDiagramB.crossingInv (.of a) (.of b)))
  | cup (c : V) (b : Bool) : IsSliceGraph (cupClass c b)
  | cap (c : V) (b : Bool) : IsSliceGraph (capClass c b)

/-- The composites of rebracketings and of graphs of one slice beside parallel strands. -/
inductive IsSliced : ∀ {X Y : GraphCat V}, (X ⟶ Y) → Prop
  | rebracket {X Y : FreeMonoidalCategory (V × Bool)} (s : X ⟶ Y) :
      IsSliced (GraphCat.rebracket s)
  | comp {X Y Z : GraphCat V} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsSliced f) (hg : IsSliced g) :
      IsSliced (f ≫ g)
  | step (A B : GraphCat V) {M M' : List (V × Bool)} {f : graphRow M ⟶ graphRow M'}
      (hf : IsSliceGraph f) : IsSliced (A ◁ f ▷ B)

/-- A bracketed row as a row of the braided category of ribbon graphs. -/
abbrev bracketRow (X : FreeMonoidalCategory (V × Bool)) : Row V := X

namespace IsSliced

/-- A graph equal to a sliced one is sliced. -/
theorem of_eq {X Y : GraphCat V} {f g : X ⟶ Y} (h : f = g) (hg : IsSliced g) : IsSliced f :=
  h ▸ hg

/-- Parallel strands are sliced. -/
theorem id (X : GraphCat V) : IsSliced (𝟙 X) :=
  GraphCat.rebracket_id (C := V) X ▸ .rebracket _

/-- The rebracketings of three rows are sliced. -/
theorem associator (X Y Z : GraphCat V) :
    IsSliced (α_ X Y Z).hom ∧ IsSliced (α_ X Y Z).inv :=
  ⟨.rebracket _, .rebracket _⟩

/-- The removals of the empty row are sliced. -/
theorem unitors (X : GraphCat V) :
    IsSliced (λ_ X).hom ∧ IsSliced (λ_ X).inv ∧ IsSliced (ρ_ X).hom ∧ IsSliced (ρ_ X).inv :=
  ⟨.rebracket _, .rebracket _, .rebracket _, .rebracket _⟩

/-- A sliced graph with strands on its left is sliced. -/
theorem whiskerLeft (Z : GraphCat V) {X Y : GraphCat V} {f : X ⟶ Y} (h : IsSliced f) :
    IsSliced (Z ◁ f) := by
  induction h with
  | @rebracket X Y s =>
    exact of_eq (GraphCat.rebracket_whiskerLeft (C := V) Z s).symm (.rebracket _)
  | comp hf hg ihf ihg => rw [MonoidalCategory.whiskerLeft_comp]; exact .comp ihf ihg
  | @step A B M M' f hf =>
    rw [show Z ◁ A ◁ f ▷ B = (α_ Z A _).inv ≫ (Z ⊗ A) ◁ f ▷ B ≫ (α_ Z A _).hom by simp]
    exact .comp (associator _ _ _).2 (.comp (.step _ _ hf) (associator _ _ _).1)

/-- A sliced graph with strands on its right is sliced. -/
theorem whiskerRight {X Y : GraphCat V} {f : X ⟶ Y} (h : IsSliced f) (Z : GraphCat V) :
    IsSliced (f ▷ Z) := by
  induction h with
  | @rebracket X Y s =>
    exact of_eq (GraphCat.rebracket_whiskerRight (C := V) s Z).symm (.rebracket _)
  | comp hf hg ihf ihg => rw [MonoidalCategory.comp_whiskerRight]; exact .comp ihf ihg
  | @step A B M M' f hf =>
    rw [show (A ◁ f ▷ B) ▷ Z = ((α_ A _ Z).hom ≫ A ◁ (α_ _ B Z).hom) ≫ A ◁ f ▷ (B ⊗ Z) ≫
      A ◁ (α_ _ B Z).inv ≫ (α_ A _ Z).inv by simp]
    exact .comp (.comp (associator _ _ _).1 ((associator _ _ _).1.whiskerLeft A))
      (.comp (.step _ _ hf) (.comp ((associator _ _ _).2.whiskerLeft A) (associator _ _ _).2))

/-- Sliced graphs side by side are sliced. -/
theorem tensorHom {X₁ Y₁ X₂ Y₂ : GraphCat V} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (hf : IsSliced f)
    (hg : IsSliced g) : IsSliced (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact .comp (hf.whiskerRight _) (hg.whiskerLeft _)

/-- A graph of one slice is sliced. -/
theorem of_sliceGraph {M M' : List (V × Bool)} {f : graphRow M ⟶ graphRow M'}
    (hf : IsSliceGraph f) : IsSliced f := by
  rw [show f = ((λ_ (graphRow M)).inv ≫ 𝟙_ (GraphCat V) ◁ (ρ_ (graphRow M)).inv) ≫
    𝟙_ (GraphCat V) ◁ f ▷ 𝟙_ (GraphCat V) ≫
      𝟙_ (GraphCat V) ◁ (ρ_ (graphRow M')).hom ≫ (λ_ (graphRow M')).hom by simp]
  exact .comp (.comp (unitors _).2.1 ((unitors _).2.2.2.whiskerLeft _))
    (.comp (.step _ _ hf) (.comp ((unitors _).2.2.1.whiskerLeft _) (unitors _).1))

/-- The two crossings of a row with a single end are sliced. -/
theorem crossing_of (a : V × Bool) : ∀ Y : FreeMonoidalCategory (V × Bool),
    IsSliced (GraphCat.homMk (RibbonDiagramB.crossing (.of a) Y)) ∧
      IsSliced (GraphCat.homMk (RibbonDiagramB.crossingInv (.of a) Y))
  | .of b => ⟨of_sliceGraph (.crossing a b), of_sliceGraph (.crossingInv a b)⟩
  | .unit => by
    constructor
    · have h := braiding_tensorUnit_right (endRow a)
      exact of_eq h (.comp (unitors (graphRow [a])).2.2.1 (unitors (graphRow [a])).2.1)
    · have h := braiding_inv_tensorUnit_right (endRow a)
      exact of_eq h (.comp (unitors (graphRow [a])).1 (unitors (graphRow [a])).2.2.2)
  | .tensor Y Z => by
    constructor
    · have h := BraidedCategory.braiding_tensor_right_hom (endRow a) (bracketRow Y) (bracketRow Z)
      exact of_eq h (.comp (associator _ _ _).2 (.comp ((crossing_of a Y).1.whiskerRight Z)
        (.comp (associator _ _ _).1 (.comp ((crossing_of a Z).1.whiskerLeft Y)
          (associator _ _ _).2))))
    · have h := BraidedCategory.braiding_tensor_right_inv (endRow a) (bracketRow Y) (bracketRow Z)
      exact of_eq h (.comp (associator _ _ _).1 (.comp ((crossing_of a Z).2.whiskerLeft Y)
        (.comp (associator _ _ _).2 (.comp ((crossing_of a Y).2.whiskerRight Z)
          (associator _ _ _).1))))

/-- The two crossings of two rows are sliced. -/
theorem crossing : ∀ X Y : FreeMonoidalCategory (V × Bool),
    IsSliced (GraphCat.homMk (RibbonDiagramB.crossing X Y)) ∧
      IsSliced (GraphCat.homMk (RibbonDiagramB.crossingInv X Y))
  | .of a, Y => crossing_of a Y
  | .unit, Y => by
    constructor
    · have h := braiding_tensorUnit_left (bracketRow Y)
      exact of_eq h (.comp (unitors Y).1 (unitors Y).2.2.2)
    · have h := braiding_inv_tensorUnit_left (bracketRow Y)
      exact of_eq h (.comp (unitors Y).2.2.1 (unitors Y).2.1)
  | .tensor X X', Y => by
    constructor
    · have h := BraidedCategory.braiding_tensor_left_hom
        (bracketRow X) (bracketRow X') (bracketRow Y)
      exact of_eq h (.comp (associator _ _ _).1 (.comp ((crossing X' Y).1.whiskerLeft X)
        (.comp (associator _ _ _).2 (.comp ((crossing X Y).1.whiskerRight X')
          (associator _ _ _).1))))
    · have h := BraidedCategory.braiding_tensor_left_inv
        (bracketRow X) (bracketRow X') (bracketRow Y)
      exact of_eq h (.comp (associator _ _ _).2 (.comp ((crossing X Y).2.whiskerRight X')
        (.comp (associator _ _ _).1 (.comp ((crossing X' Y).2.whiskerLeft X)
          (associator _ _ _).2))))

/-- The two full twists of a single end are sliced: they are curls. -/
theorem twist_of : ∀ a : V × Bool,
    IsSliced (GraphCat.homMk (RibbonDiagramB.twist (.of a))) ∧
      IsSliced (GraphCat.homMk (RibbonDiagramB.twistInv (.of a)))
  | (c, true) => by
    constructor
    · exact of_eq (curl_right c).1.symm (.comp (unitors _).2.2.2 (.comp
        ((of_sliceGraph (.cup c false)).whiskerLeft _) (.comp (associator _ _ _).2 (.comp
          ((of_sliceGraph (.crossing _ _)).whiskerRight _) (.comp (associator _ _ _).1 (.comp
            ((of_sliceGraph (.cap c false)).whiskerLeft _) (unitors _).2.2.1))))))
    · have h := Pivotal.leftPartialTrace_braiding_inv (Row.pos c) (Row.neg c)
        (Row.twist.app (Row.pos c))
      dsimp only [Pivotal.leftPartialTrace] at h
      rw [Pivotal.twistedSwap_coevaluation] at h
      have h' : GraphCat.homMk (RibbonDiagramB.twistInv (.of (c, true))) =
          (λ_ (graphRow [(c, true)])).inv ≫ cupClass c true ▷ graphRow [(c, true)] ≫
            (α_ (graphRow [(c, false)]) (graphRow [(c, true)]) (graphRow [(c, true)])).hom ≫
              graphRow [(c, false)] ◁ GraphCat.homMk
                (RibbonDiagramB.crossingInv (.of (c, true)) (.of (c, true))) ≫
            (α_ (graphRow [(c, false)]) (graphRow [(c, true)]) (graphRow [(c, true)])).inv ≫
              capClass c true ▷ graphRow [(c, true)] ≫ (λ_ (graphRow [(c, true)])).hom := by
        refine Eq.trans h.symm ?_
        simp only [Category.assoc]
        rfl
      exact of_eq h' (.comp (unitors _).2.1 (.comp
        ((of_sliceGraph (.cup c true)).whiskerRight _) (.comp (associator _ _ _).1 (.comp
          ((of_sliceGraph (.crossingInv _ _)).whiskerLeft _) (.comp (associator _ _ _).2 (.comp
            ((of_sliceGraph (.cap c true)).whiskerRight _) (unitors _).1))))))
  | (c, false) => by
    constructor
    · exact of_eq (curl_right c).2.symm (.comp (unitors _).2.2.2 (.comp
        ((of_sliceGraph (.cup c true)).whiskerLeft _) (.comp (associator _ _ _).2 (.comp
          ((of_sliceGraph (.crossing _ _)).whiskerRight _) (.comp (associator _ _ _).1 (.comp
            ((of_sliceGraph (.cap c true)).whiskerLeft _) (unitors _).2.2.1))))))
    · have h := Pivotal.rightPartialTrace_braiding_inv_self_dual (Row.pos c) (Row.neg c)
        (Row.twist.app (Row.pos c)) (Row.twist.app (Row.neg c))
        (Pivotal.rightMate_eq_of_coevaluation_comp _ _ (Row.coevaluation_comp_twist c))
      dsimp only [Pivotal.rightPartialTrace] at h
      rw [Pivotal.twistedSwap_coevaluation] at h
      have h' : GraphCat.homMk (RibbonDiagramB.twistInv (.of (c, false))) =
          (ρ_ (graphRow [(c, false)])).inv ≫ graphRow [(c, false)] ◁ cupClass c true ≫
            (α_ (graphRow [(c, false)]) (graphRow [(c, false)]) (graphRow [(c, true)])).inv ≫
              GraphCat.homMk (RibbonDiagramB.crossingInv (.of (c, false)) (.of (c, false))) ▷
                graphRow [(c, true)] ≫
            (α_ (graphRow [(c, false)]) (graphRow [(c, false)]) (graphRow [(c, true)])).hom ≫
              graphRow [(c, false)] ◁ capClass c true ≫ (ρ_ (graphRow [(c, false)])).hom := by
        refine Eq.trans h.symm ?_
        simp only [Category.assoc]
        rfl
      exact of_eq h' (.comp (unitors _).2.2.2 (.comp
        ((of_sliceGraph (.cup c true)).whiskerLeft _) (.comp (associator _ _ _).2 (.comp
          ((of_sliceGraph (.crossingInv _ _)).whiskerRight _) (.comp (associator _ _ _).1 (.comp
            ((of_sliceGraph (.cap c true)).whiskerLeft _) (unitors _).2.2.1))))))

/-- The two full twists of a row are sliced. -/
theorem twist : ∀ X : FreeMonoidalCategory (V × Bool),
    IsSliced (GraphCat.homMk (RibbonDiagramB.twist X)) ∧
      IsSliced (GraphCat.homMk (RibbonDiagramB.twistInv X))
  | .of a => twist_of a
  | .unit => by
    have h := ModifiedTrace.twist_app_tensorUnit (Row.isTwist (C := V))
    have h' : GraphCat.homMk (RibbonDiagramB.twist FreeMonoidalCategory.unit) =
        𝟙 (𝟙_ (GraphCat V)) := h
    refine ⟨of_eq h' (id _), ?_⟩
    have e : (GraphCat.homMk (RibbonDiagramB.twistInv FreeMonoidalCategory.unit) :
        𝟙_ (GraphCat V) ⟶ 𝟙_ (GraphCat V)) = 𝟙 _ := by
      have e₀ : (GraphCat.homMk (RibbonDiagramB.twist FreeMonoidalCategory.unit) :
          𝟙_ (GraphCat V) ⟶ 𝟙_ (GraphCat V)) ≫
            GraphCat.homMk (RibbonDiagramB.twistInv FreeMonoidalCategory.unit) = 𝟙 _ :=
        GraphCat.Hom.sound (IsotopicB.twist_twistInv _)
      rw [h'] at e₀
      exact (Category.id_comp _).symm.trans e₀
    exact of_eq e (id _)
  | .tensor X Y => by
    constructor
    · have h : GraphCat.homMk (RibbonDiagramB.twist (X.tensor Y)) =
          GraphCat.homMk (RibbonDiagramB.crossing X Y) ≫
            GraphCat.homMk (RibbonDiagramB.crossing Y X) ≫
              (GraphCat.homMk (RibbonDiagramB.twist X) ⊗ₘ
                GraphCat.homMk (RibbonDiagramB.twist Y)) :=
        GraphCat.Hom.sound (IsotopicB.twist_tensor X Y)
      exact of_eq h (.comp (crossing X Y).1 (.comp (crossing Y X).1
        (tensorHom (twist X).1 (twist Y).1)))
    · have h := congrArg Iso.inv (Iso.ext (α := (Row.twist.app ((bracketRow X) ⊗ (bracketRow Y))))
        (β := β_ (bracketRow X) (bracketRow Y) ≪≫ β_ (bracketRow Y) (bracketRow X) ≪≫
          (Row.twist.app (bracketRow X) ⊗ᵢ Row.twist.app (bracketRow Y)))
        (Row.isTwist (bracketRow X) (bracketRow Y)))
      exact of_eq h (.comp (.comp (tensorHom (twist X).2 (twist Y).2) (crossing Y X).2)
        (crossing X Y).2)

/-- **Every coloured ribbon tangle is sliced.** -/
theorem of_tangles {X Y : GraphCat V} {f : X ⟶ Y} (hf : GraphCat.tangles V f) : IsSliced f := by
  obtain ⟨T, hT, rfl⟩ := hf
  induction T with
  | id X => exact id X
  | comp f g ihf ihg => exact .comp (ihf hT.1) (ihg hT.2)
  | tensor f g ihf ihg => exact tensorHom (ihf hT.1) (ihg hT.2)
  | struct s => exact .rebracket s
  | crossing X Y => exact (crossing X Y).1
  | crossingInv X Y => exact (crossing X Y).2
  | twist X => exact (twist X).1
  | twistInv X => exact (twist X).2
  | cup c => exact of_sliceGraph (.cup c false)
  | cap c => exact of_sliceGraph (.cap c true)
  | coupon => exact hT.elim

end IsSliced

end FoamCat.Webster

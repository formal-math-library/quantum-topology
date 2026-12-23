/-
Moves of diagrams of coloured framed tangles.
-/
import Canon.FoamCategories.Webster.Diagram
import Canon.Lemmas.RibbonDiagram.RowRibbon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Moves of diagrams of coloured framed tangles

The graphs of two ends, cups and caps beside one strand are whiskered, and with this the moves of
tangle diagrams hold in the category of coloured ribbon graphs.

## Main results

* `FoamCat.Webster.place_pair_left`, `FoamCat.Webster.place_pair_right`: a graph of two ends
  beside one strand.
* `FoamCat.Webster.place_cup_left`, `FoamCat.Webster.place_cup_right`,
  `FoamCat.Webster.place_cap_left`, `FoamCat.Webster.place_cap_right`: a cup and a cap beside one
  strand.
* `FoamCat.Webster.Diagram.tangleClass_leftCurlUp`,
  `FoamCat.Webster.Diagram.tangleClass_leftCurlDown`: a positive curl is a full twist.
* `FoamCat.Webster.Diagram.tangleClass_sRight`, `FoamCat.Webster.Diagram.tangleClass_sLeft`: an
  S-shaped strand is straight.
* `FoamCat.Webster.Diagram.isotopic_braid`: the third Reidemeister move.
* `FoamCat.Webster.Diagram.tangleClass_forkCrossed`: a strand slides over a cap.
-/

universe v u w

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace FoamCat.Webster

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A graph of two ends with a strand on its right. -/
theorem place_pair_right (e a b c d : V × Bool) (f : graphRow [a, b] ⟶ graphRow [c, d]) :
    place [] [e] f = (α_ (graphRow [a]) (graphRow [b]) (graphRow [e])).inv ≫ f ▷ graphRow [e] ≫
      (α_ (graphRow [c]) (graphRow [d]) (graphRow [e])).hom := by
  have hs : splitRow [a, b] [e] =
    (α_ (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b) (FreeMonoidalCategory.of e)).inv :=
    Subsingleton.elim _ _
  have hj : joinRow [c, d] [e] =
    (α_ (FreeMonoidalCategory.of c) (FreeMonoidalCategory.of d) (FreeMonoidalCategory.of e)).hom :=
    Subsingleton.elim _ _
  rw [place, hs, hj]
  refine (MonoidalCategory.leftUnitor_inv_naturality_assoc _ _).symm.trans ?_
  refine (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans ?_
  exact Category.comp_id _

/-- A graph of two ends with a strand on its left. -/
theorem place_pair_left (e a b c d : V × Bool) (f : graphRow [a, b] ⟶ graphRow [c, d]) :
    place [e] [] f = graphRow [e] ◁ f := by
  have hs : splitRow [a, b] [] = (ρ_ (listRow [a, b])).inv := Subsingleton.elim _ _
  have hj : joinRow [c, d] [] = (ρ_ (listRow [c, d])).hom := Subsingleton.elim _ _
  rw [place, hs, hj]
  rw [show GraphCat.rebracket (splitRow [e] ([a, b] ++ [])) = 𝟙 _ from GraphCat.rebracket_id _,
    show GraphCat.rebracket (joinRow [e] ([c, d] ++ [])) = 𝟙 _ from GraphCat.rebracket_id _]
  show 𝟙 _ ≫ graphRow [e] ◁ ((ρ_ (graphRow [a, b])).inv ≫ f ▷ 𝟙_ (GraphCat V) ≫
    (ρ_ (graphRow [c, d])).hom) ≫ 𝟙 _ = _
  simp

/-- A cup with a strand on its right. -/
theorem place_cup_right (e c d : V × Bool) (f : graphRow [] ⟶ graphRow [c, d]) :
    place [] [e] f = (λ_ (graphRow [e])).inv ≫ f ▷ graphRow [e] ≫
      (α_ (graphRow [c]) (graphRow [d]) (graphRow [e])).hom := by
  have hj : joinRow [c, d] [e] =
    (α_ (FreeMonoidalCategory.of c) (FreeMonoidalCategory.of d) (FreeMonoidalCategory.of e)).hom :=
    Subsingleton.elim _ _
  rw [place, hj]
  refine (MonoidalCategory.leftUnitor_inv_naturality_assoc _ _).symm.trans ?_
  refine (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans ?_
  exact Category.comp_id _

/-- A cap with a strand on its right. -/
theorem place_cap_right (e a b : V × Bool) (f : graphRow [a, b] ⟶ graphRow []) :
    place [] [e] f = (α_ (graphRow [a]) (graphRow [b]) (graphRow [e])).inv ≫ f ▷ graphRow [e] ≫
      (λ_ (graphRow [e])).hom := by
  have hs : splitRow [a, b] [e] =
    (α_ (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b) (FreeMonoidalCategory.of e)).inv :=
    Subsingleton.elim _ _
  rw [place, hs]
  refine (MonoidalCategory.leftUnitor_inv_naturality_assoc _ _).symm.trans ?_
  refine (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans ?_
  exact Category.comp_id _

/-- A cup with a strand on its left. -/
theorem place_cup_left (e c d : V × Bool) (f : graphRow [] ⟶ graphRow [c, d]) :
    place [e] [] f = (ρ_ (graphRow [e])).inv ≫ graphRow [e] ◁ f := by
  have hj : joinRow [c, d] [] = (ρ_ (listRow [c, d])).hom := Subsingleton.elim _ _
  have hs : (ρ_ (graphRow [e])).inv = GraphCat.rebracket (splitRow [e] ([] ++ [])) := rfl
  have hu : (λ_ (𝟙_ (GraphCat V))).inv ≫ f ▷ 𝟙_ (GraphCat V) ≫ (ρ_ (graphRow [c, d])).hom = f := by
    rw [unitors_inv_equal]
    exact (congrArg (_ ≫ ·) (rightUnitor_naturality f)).trans (Iso.inv_hom_id_assoc _ _)
  rw [place, hj,
    show GraphCat.rebracket (joinRow [e] ([c, d] ++ [])) = 𝟙 _ from GraphCat.rebracket_id _]
  refine congrArg₂ (· ≫ ·) hs.symm ((Category.comp_id _).trans ?_)
  exact congrArg (graphRow [e] ◁ ·) hu

/-- A cap with a strand on its left. -/
theorem place_cap_left (e a b : V × Bool) (f : graphRow [a, b] ⟶ graphRow []) :
    place [e] [] f = graphRow [e] ◁ f ≫ (ρ_ (graphRow [e])).hom := by
  have hs : splitRow [a, b] [] = (ρ_ (listRow [a, b])).inv := Subsingleton.elim _ _
  have hu : (ρ_ (graphRow [a, b])).inv ≫ f ▷ 𝟙_ (GraphCat V) ≫ (λ_ (𝟙_ (GraphCat V))).hom = f := by
    rw [unitors_equal]
    exact (congrArg (_ ≫ ·) (rightUnitor_naturality f)).trans (Iso.inv_hom_id_assoc _ _)
  rw [place, hs,
    show GraphCat.rebracket (splitRow [e] ([a, b] ++ [])) = 𝟙 _ from GraphCat.rebracket_id _]
  refine (Category.id_comp _).trans (congrArg₂ (· ≫ ·) ?_ rfl)
  exact congrArg (graphRow [e] ◁ ·) hu

/-- A slice at the top level of its two rows is the graph beside the strands. -/
theorem slice_self {L R M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (hK : L ++ (M ++ R) = L ++ (M ++ R)) (hK' : L ++ (M' ++ R) = L ++ (M' ++ R)) :
    slice f hK hK' = place L R f := by
  simp [slice]

/-- An end as a row of one entry. -/
abbrev endRow (e : V × Bool) : Row V := FreeMonoidalCategory.of e

/-- The cup and the cap against the elementary ones make `(c, -)` and `(c, +)` dual to each
other. -/
@[instance_reducible]
def swappedPairing (c : V) : ExactPairing (Row.neg c) (Row.pos c) :=
  Pivotal.twistedSwap (Row.pos c) (Row.neg c) (Row.twist.app (Row.pos c))

/-- The coevaluation of `swappedPairing` is the cup against the elementary one. -/
theorem swappedPairing_coevaluation (c : V) :
    @ExactPairing.coevaluation (Row V) _ _ (Row.neg c) (Row.pos c) (swappedPairing c) =
      cupClass c true :=
  Category.assoc _ _ _

/-- The evaluation of `swappedPairing` is the cap against the elementary one. -/
theorem swappedPairing_evaluation (c : V) :
    @ExactPairing.evaluation (Row V) _ _ (Row.neg c) (Row.pos c) (swappedPairing c) =
      capClass c false :=
  rfl

/-- The zigzag of a strand with an arc opening on its left in ribbon graphs is straight. -/
theorem zigzag_left (c : V) :
    ((λ_ (graphRow [(c, true)])).inv ≫ cupClass c false ▷ graphRow [(c, true)] ≫
        (α_ (graphRow [(c, true)]) (graphRow [(c, false)]) (graphRow [(c, true)])).hom ≫
          graphRow [(c, true)] ◁ capClass c true ≫ (ρ_ (graphRow [(c, true)])).hom =
        𝟙 (graphRow [(c, true)])) ∧
      (λ_ (graphRow [(c, false)])).inv ≫ cupClass c true ▷ graphRow [(c, false)] ≫
        (α_ (graphRow [(c, false)]) (graphRow [(c, true)]) (graphRow [(c, false)])).hom ≫
          graphRow [(c, false)] ◁ capClass c false ≫ (ρ_ (graphRow [(c, false)])).hom =
        𝟙 (graphRow [(c, false)]) := by
  constructor
  · show (λ_ (Row.pos c)).inv ≫ η_ (Row.pos c) (Row.neg c) ▷ Row.pos c ≫
      (α_ (Row.pos c) (Row.neg c) (Row.pos c)).hom ≫ Row.pos c ◁ ε_ (Row.pos c) (Row.neg c) ≫
        (ρ_ (Row.pos c)).hom = 𝟙 (Row.pos c)
    rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  · let _ := swappedPairing c
    have h : (λ_ (Row.neg c)).inv ≫ η_ (Row.neg c) (Row.pos c) ▷ Row.neg c ≫
        (α_ (Row.neg c) (Row.pos c) (Row.neg c)).hom ≫ Row.neg c ◁ ε_ (Row.neg c) (Row.pos c) ≫
          (ρ_ (Row.neg c)).hom = 𝟙 (Row.neg c) := by
      rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [swappedPairing_coevaluation, swappedPairing_evaluation] at h
    exact h

/-- The zigzag of a strand with an arc opening on its right in ribbon graphs is straight. -/
theorem zigzag_right (c : V) :
    ((ρ_ (graphRow [(c, false)])).inv ≫ graphRow [(c, false)] ◁ cupClass c false ≫
        (α_ (graphRow [(c, false)]) (graphRow [(c, true)]) (graphRow [(c, false)])).inv ≫
          capClass c true ▷ graphRow [(c, false)] ≫ (λ_ (graphRow [(c, false)])).hom =
        𝟙 (graphRow [(c, false)])) ∧
      (ρ_ (graphRow [(c, true)])).inv ≫ graphRow [(c, true)] ◁ cupClass c true ≫
        (α_ (graphRow [(c, true)]) (graphRow [(c, false)]) (graphRow [(c, true)])).inv ≫
          capClass c false ▷ graphRow [(c, true)] ≫ (λ_ (graphRow [(c, true)])).hom =
        𝟙 (graphRow [(c, true)]) := by
  constructor
  · show (ρ_ (Row.neg c)).inv ≫ Row.neg c ◁ η_ (Row.pos c) (Row.neg c) ≫
      (α_ (Row.neg c) (Row.pos c) (Row.neg c)).inv ≫ ε_ (Row.pos c) (Row.neg c) ▷ Row.neg c ≫
        (λ_ (Row.neg c)).hom = 𝟙 (Row.neg c)
    rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  · let _ := swappedPairing c
    have h : (ρ_ (Row.pos c)).inv ≫ Row.pos c ◁ η_ (Row.neg c) (Row.pos c) ≫
        (α_ (Row.pos c) (Row.neg c) (Row.pos c)).inv ≫ ε_ (Row.neg c) (Row.pos c) ▷ Row.pos c ≫
          (λ_ (Row.pos c)).hom = 𝟙 (Row.pos c) := by
      rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [swappedPairing_coevaluation, swappedPairing_evaluation] at h
    exact h

/-- The third Reidemeister move in the category of ribbon graphs. -/
theorem crossing_braid (x y z : V × Bool) :
    let β := fun a b : V × Bool =>
      (GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of b)) :
        graphRow [a, b] ⟶ graphRow [b, a])
    graphRow [x] ◁ β y z ≫ (α_ (graphRow [x]) (graphRow [z]) (graphRow [y])).inv ≫
        β x z ▷ graphRow [y] ≫ (α_ (graphRow [z]) (graphRow [x]) (graphRow [y])).hom ≫
          graphRow [z] ◁ β x y =
      (α_ (graphRow [x]) (graphRow [y]) (graphRow [z])).inv ≫ β x y ▷ graphRow [z] ≫
        (α_ (graphRow [y]) (graphRow [x]) (graphRow [z])).hom ≫ graphRow [y] ◁ β x z ≫
          (α_ (graphRow [y]) (graphRow [z]) (graphRow [x])).inv ≫ β y z ▷ graphRow [x] ≫
            (α_ (graphRow [z]) (graphRow [y]) (graphRow [x])).hom :=
  (BraidedCategory.yang_baxter (endRow x) (endRow y) (endRow z)).symm

/-- For the pairing of `(c, -)` with `(c, +)` twisted by the full twist, the evaluation is the
elementary cap. -/
theorem twistedSwap_swappedPairing_evaluation (c : V) :
    let _ := swappedPairing c
    (Row.twist.hom.app (Row.neg c)) ▷ Row.pos c ≫
        Pivotal.swapEvaluation (Row.neg c) (Row.pos c) =
      ε_ (Row.pos c) (Row.neg c) := by
  intro
  have hn := (Row.twist (C := V)).hom.naturality (ε_ (Row.pos c) (Row.neg c))
  simp only [Functor.id_obj, Functor.id_map] at hn
  rw [ModifiedTrace.twist_app_tensorUnit Row.isTwist, Category.comp_id,
    Row.isTwist (Row.neg c) (Row.pos c)] at hn
  show _ ≫ (β_ (Row.neg c) (Row.pos c)).hom ≫ (Row.twist.hom.app (Row.pos c) ▷ Row.neg c ≫
    (β_ (Row.pos c) (Row.neg c)).hom ≫ ε_ (Row.pos c) (Row.neg c)) = _
  refine Eq.trans ?_ hn.symm
  simp only [Category.assoc, tensorHom_def, ← BraidedCategory.braiding_naturality_left_assoc,
    ← BraidedCategory.braiding_naturality_right_assoc]
  rfl

/-- A positive curl that closes a crossing of a strand with itself on its right in ribbon graphs
is a full twist. -/
theorem curl_right (c : V) :
    ((ρ_ (graphRow [(c, true)])).inv ≫ graphRow [(c, true)] ◁ cupClass c false ≫
        (α_ (graphRow [(c, true)]) (graphRow [(c, true)]) (graphRow [(c, false)])).inv ≫
          GraphCat.homMk (RibbonDiagramB.crossing (.of (c, true)) (.of (c, true))) ▷
            graphRow [(c, false)] ≫
          (α_ (graphRow [(c, true)]) (graphRow [(c, true)]) (graphRow [(c, false)])).hom ≫
            graphRow [(c, true)] ◁ capClass c false ≫ (ρ_ (graphRow [(c, true)])).hom =
        GraphCat.homMk (RibbonDiagramB.twist (.of (c, true)))) ∧
      (ρ_ (graphRow [(c, false)])).inv ≫ graphRow [(c, false)] ◁ cupClass c true ≫
        (α_ (graphRow [(c, false)]) (graphRow [(c, false)]) (graphRow [(c, true)])).inv ≫
          GraphCat.homMk (RibbonDiagramB.crossing (.of (c, false)) (.of (c, false))) ▷
            graphRow [(c, true)] ≫
          (α_ (graphRow [(c, false)]) (graphRow [(c, false)]) (graphRow [(c, true)])).hom ≫
            graphRow [(c, false)] ◁ capClass c true ≫ (ρ_ (graphRow [(c, false)])).hom =
        GraphCat.homMk (RibbonDiagramB.twist (.of (c, false))) := by
  constructor
  · exact Pivotal.rightPartialTrace_braiding (Row.pos c) (Row.neg c)
      (Row.twist.app (Row.pos c))
  · let _ := swappedPairing c
    have h := Pivotal.rightPartialTrace_braiding (Row.neg c) (Row.pos c)
      (Row.twist.app (Row.neg c))
    dsimp only [Pivotal.rightPartialTrace] at h
    rw [Pivotal.twistedSwap_evaluation] at h
    simp only [Iso.app_hom] at h
    rw [twistedSwap_swappedPairing_evaluation, swappedPairing_coevaluation] at h
    exact h

/-- A strand crossing both legs of a cap is free of it. -/
theorem cap_fork {a b : V × Bool} (x : V × Bool) (f : graphRow [a, b] ⟶ graphRow []) :
    graphRow [a] ◁ GraphCat.homMk (RibbonDiagramB.crossing (.of b) (.of x)) ≫
        (α_ (graphRow [a]) (graphRow [x]) (graphRow [b])).inv ≫
          GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of x)) ▷ graphRow [b] ≫
            (α_ (graphRow [x]) (graphRow [a]) (graphRow [b])).hom ≫
              graphRow [x] ◁ f ≫ (ρ_ (graphRow [x])).hom =
      (α_ (graphRow [a]) (graphRow [b]) (graphRow [x])).inv ≫ f ▷ graphRow [x] ≫
        (λ_ (graphRow [x])).hom := by
  have key : ∀ f : endRow a ⊗ endRow b ⟶ 𝟙_ (Row V),
      endRow a ◁ (β_ (endRow b) (endRow x)).hom ≫ (α_ _ _ _).inv ≫
          (β_ (endRow a) (endRow x)).hom ▷ endRow b ≫ (α_ _ _ _).hom ≫
            endRow x ◁ f ≫ (ρ_ (endRow x)).hom =
        (α_ _ _ _).inv ≫ f ▷ endRow x ≫ (λ_ (endRow x)).hom := fun f => by
    have h := BraidedCategory.braiding_naturality_left f (endRow x)
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    have h' := congrArg (fun z => (α_ (endRow a) (endRow b) (endRow x)).inv ≫ z ≫
      (ρ_ (endRow x)).hom) h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h'
    exact h'.symm
  exact key f

variable {P : Type w} (obj : P → V)

/-- Three slices without the last identity, as one chain. -/
theorem comp₇ {A B C D E F G H : GraphCat V} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    (e : E ⟶ F) (f : F ⟶ G) (g : G ⟶ H) :
    (a ≫ b) ≫ (c ≫ d ≫ e) ≫ (f ≫ g) ≫ 𝟙 H = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g := by
  simp

/-- Two slices without the last identity, as one chain. -/
theorem comp₅ {A B C D E F : GraphCat V} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    (e : E ⟶ F) : (a ≫ b ≫ c) ≫ (d ≫ e) ≫ 𝟙 F = a ≫ b ≫ c ≫ d ≫ e := by
  simp

/-- Two slices without the last identity, as one chain. -/
theorem comp₅' {A B C D E F : GraphCat V} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    (e : E ⟶ F) : (a ≫ b) ≫ (c ≫ d ≫ e) ≫ 𝟙 F = a ≫ b ≫ c ≫ d ≫ e := by
  simp

/-- An equality of chains of three slices, from that of their steps. -/
theorem comp_braid {A B C D E F B' C' : GraphCat V} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D}
    {d : D ⟶ E} {e : E ⟶ F} {a' : A ⟶ B'} {b' : B' ⟶ C'} {D' E' F' G' : GraphCat V}
    {c' : C' ⟶ D'} {d' : D' ⟶ E'} {e' : E' ⟶ F'} {f' : F' ⟶ G'} {g' : G' ⟶ F}
    (h : a ≫ b ≫ c ≫ d ≫ e = a' ≫ b' ≫ c' ≫ d' ≫ e' ≫ f' ≫ g') :
    a ≫ (b ≫ c ≫ d) ≫ e ≫ 𝟙 F = (a' ≫ b' ≫ c') ≫ d' ≫ (e' ≫ f' ≫ g') ≫ 𝟙 F := by
  simpa using h

/-- An equality of a chain of three slices with one slice, from that of their steps. -/
theorem comp_fork {A B C D E F G B' C' : GraphCat V} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D}
    {d : D ⟶ E} {e : E ⟶ F} {f : F ⟶ G} {a' : A ⟶ B'} {b' : B' ⟶ C'} {c' : C' ⟶ G}
    (h : a ≫ b ≫ c ≫ d ≫ e ≫ f = a' ≫ b' ≫ c') :
    a ≫ (b ≫ c ≫ d) ≫ (e ≫ f) ≫ 𝟙 G = (a' ≫ b' ≫ c') ≫ 𝟙 G := by
  simpa using h

namespace Diagram

/-- A strand running upward with a positive curl on its left. -/
def leftCurlUp (c : P) :=
  Diagram.cup (![(c, false), (c, true), (c, true)]) 0 rfl
    (Diagram.positive _ (1 : Fin 2)
      (Diagram.cap _ 0 rfl (Diagram.nil _)))

/-- A positive curl is a full twist of the strand. -/
theorem tangleClass_leftCurlUp (c : P) :
    (leftCurlUp c).tangleClass obj =
      (GraphCat.homMk (RibbonDiagramB.twist (.of (obj c, true))) :
        graphRow [(obj c, true)] ⟶ graphRow [(obj c, true)]) := by
  let e : V × Bool := (obj c, true)
  let e' : V × Bool := (obj c, false)
  refine (congrArg₂ (· ≫ ·) (slice_self (L := [e]) (R := []) (cupClass (obj c) false) rfl rfl)
    (congrArg₂ (· ≫ ·) (slice_self (L := []) (R := [e']) (M := [e, e]) (M' := [e, e])
        (GraphCat.homMk (RibbonDiagramB.crossing (.of e) (.of e))) rfl rfl)
      (congrArg₂ (· ≫ ·) (slice_self (L := [e]) (R := []) (capClass (obj c) false) rfl rfl)
        rfl))).trans ?_
  rw [place_cup_left, place_pair_right, place_cap_left]
  exact (comp₇ _ _ _ _ _ _ _).trans (curl_right (obj c)).1

/-- A strand running downward with a positive curl on its left. -/
def leftCurlDown (c : P) :=
  Diagram.cup (![(c, true), (c, false), (c, false)]) 0 rfl
    (Diagram.positive _ (1 : Fin 2)
      (Diagram.cap _ 0 rfl (Diagram.nil _)))

/-- A positive curl is a full twist of the strand also when it runs downward. -/
theorem tangleClass_leftCurlDown (c : P) :
    (leftCurlDown c).tangleClass obj =
      (GraphCat.homMk (RibbonDiagramB.twist (.of (obj c, false))) :
        graphRow [(obj c, false)] ⟶ graphRow [(obj c, false)]) := by
  let e : V × Bool := (obj c, false)
  let e' : V × Bool := (obj c, true)
  refine (congrArg₂ (· ≫ ·) (slice_self (L := [e]) (R := []) (cupClass (obj c) true) rfl rfl)
    (congrArg₂ (· ≫ ·) (slice_self (L := []) (R := [e']) (M := [e, e]) (M' := [e, e])
        (GraphCat.homMk (RibbonDiagramB.crossing (.of e) (.of e))) rfl rfl)
      (congrArg₂ (· ≫ ·) (slice_self (L := [e]) (R := []) (capClass (obj c) true) rfl rfl)
        rfl))).trans ?_
  rw [place_cup_left, place_pair_right, place_cap_left]
  exact (comp₇ _ _ _ _ _ _ _).trans (curl_right (obj c)).2

/-- The row in the middle of an S-shaped strand. -/
abbrev sRow (c : P) (b : Bool) : Fin 3 → P × Bool := ![(c, b), (c, !b), (c, b)]

/-- The S-shaped strand that opens on the right and closes on the left. -/
def sRight (c : P) (b : Bool) : Diagram (sRow c b ∘ gapSkip 1) (sRow c b ∘ gapSkip 0) :=
  Diagram.cup _ 1 (by cases b <;> rfl) (Diagram.cap _ 0 rfl (Diagram.nil _))

/-- The S-shaped strand that opens on the left and closes on the right. -/
def sLeft (c : P) (b : Bool) : Diagram (sRow c b ∘ gapSkip 0) (sRow c b ∘ gapSkip 1) :=
  Diagram.cup _ 0 rfl (Diagram.cap _ 1 (by cases b <;> rfl) (Diagram.nil _))

/-- The S-move: the strand that opens on the right is straight. -/
theorem tangleClass_sRight (c : P) (b : Bool) :
    (sRight c b).tangleClass obj = 𝟙 (graphRow [(obj c, b)]) := by
  cases b
  · refine (congrArg₂ (· ≫ ·) (slice_self (L := []) (R := [(obj c, false)])
      (cupClass (obj c) true) rfl rfl) (congrArg₂ (· ≫ ·)
        (slice_self (L := [(obj c, false)]) (R := []) (capClass (obj c) false) rfl rfl)
          rfl)).trans ?_
    rw [place_cup_right, place_cap_left]
    exact (comp₅ _ _ _ _ _).trans (zigzag_left (obj c)).2
  · refine (congrArg₂ (· ≫ ·) (slice_self (L := []) (R := [(obj c, true)])
      (cupClass (obj c) false) rfl rfl) (congrArg₂ (· ≫ ·)
        (slice_self (L := [(obj c, true)]) (R := []) (capClass (obj c) true) rfl rfl) rfl)).trans ?_
    rw [place_cup_right, place_cap_left]
    exact (comp₅ _ _ _ _ _).trans (zigzag_left (obj c)).1

/-- The S-move: the strand that opens on the left is straight. -/
theorem tangleClass_sLeft (c : P) (b : Bool) :
    (sLeft c b).tangleClass obj = 𝟙 (graphRow [(obj c, b)]) := by
  cases b
  · refine (congrArg₂ (· ≫ ·) (slice_self (L := [(obj c, false)]) (R := [])
      (cupClass (obj c) false) rfl rfl) (congrArg₂ (· ≫ ·)
        (slice_self (L := []) (R := [(obj c, false)]) (capClass (obj c) true) rfl rfl)
          rfl)).trans ?_
    rw [place_cup_left, place_cap_right]
    exact (comp₅' _ _ _ _ _).trans (zigzag_right (obj c)).1
  · refine (congrArg₂ (· ≫ ·) (slice_self (L := [(obj c, true)]) (R := [])
      (cupClass (obj c) true) rfl rfl) (congrArg₂ (· ≫ ·)
        (slice_self (L := []) (R := [(obj c, true)]) (capClass (obj c) false) rfl rfl)
          rfl)).trans ?_
    rw [place_cup_left, place_cap_right]
    exact (comp₅' _ _ _ _ _).trans (zigzag_right (obj c)).2

/-- The third Reidemeister move on three parallel strands of one colour. -/
theorem isotopic_braid (e : P × Bool) :
    let r : Fin 3 → P × Bool := fun _ => e
    (Diagram.positive r 0 (Diagram.positive r 1 (Diagram.positive r 0 (Diagram.nil r)))).Isotopic
      obj
      (Diagram.positive r 1 (Diagram.positive r 0 (Diagram.positive r 1 (Diagram.nil r)))) := by
  intro r
  let x : V × Bool := signed obj e
  let β : graphRow [x, x] ⟶ graphRow [x, x] :=
    GraphCat.homMk (RibbonDiagramB.crossing (.of x) (.of x))
  have hl := slice_self (L := [x]) (R := []) (M := [x, x]) (M' := [x, x]) β rfl rfl
  have hr := slice_self (L := []) (R := [x]) (M := [x, x]) (M' := [x, x]) β rfl rfl
  rw [place_pair_left] at hl
  rw [place_pair_right] at hr
  refine (congrArg₂ (· ≫ ·) hl (congrArg₂ (· ≫ ·) hr (congrArg₂ (· ≫ ·) hl rfl))).trans
    (Eq.trans ?_ (congrArg₂ (· ≫ ·) hr (congrArg₂ (· ≫ ·) hl (congrArg₂ (· ≫ ·) hr rfl))).symm)
  exact comp_braid (crossing_braid x x x)

/-- A strand on the left of a cap, crossing over to its right. -/
def forkCrossed (x : P × Bool) (c : P) :=
  Diagram.positive (![x, (c, true), (c, false)]) (0 : Fin 2)
    (Diagram.positive _ (1 : Fin 2) (Diagram.cap _ 0 rfl (Diagram.nil _)))

/-- A strand beside a cap. -/
def forkFree (x : P × Bool) (c : P) :=
  Diagram.cap (![x, (c, true), (c, false)]) 1 rfl (Diagram.nil _)

/-- The pitchfork move: crossing both legs of a cap is no crossing. -/
theorem tangleClass_forkCrossed (x : P × Bool) (c : P) :
    ((forkCrossed x c).tangleClass obj :
        graphRow [(obj c, false), (obj c, true), signed obj x] ⟶ graphRow [signed obj x]) =
      (forkFree x c).tangleClass obj := by
  let a : V × Bool := (obj c, false)
  let b : V × Bool := (obj c, true)
  let y : V × Bool := signed obj x
  have h : 𝟙 (graphRow [y]) = 𝟙 (graphRow [signed obj x]) := rfl
  refine (congrArg₂ (· ≫ ·) (slice_self (L := [a]) (R := []) (M := [b, y]) (M' := [y, b])
      (GraphCat.homMk (RibbonDiagramB.crossing (.of b) (.of y))) rfl rfl)
    (congrArg₂ (· ≫ ·) (slice_self (L := []) (R := [b]) (M := [a, y]) (M' := [y, a])
        (GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of y))) rfl rfl)
      (congrArg₂ (· ≫ ·) (slice_self (L := [y]) (R := []) (capClass (obj c) true) rfl rfl)
        h.symm))).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
          (slice_self (L := []) (R := [y]) (capClass (obj c) true) rfl rfl) h.symm).symm)
  rw [place_pair_left, place_pair_right, place_cap_left, place_cap_right]
  exact comp_fork (cap_fork y (capClass (obj c) true))

end Diagram

end FoamCat.Webster

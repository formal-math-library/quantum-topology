/-
The elementary events of a sweep and the slices of a ribbon graph.
-/
import Canon.Lemmas.CGP.Sweep.Realize
import Canon.Lemmas.RibbonDiagram.RowRibbon
import Canon.Lemmas.TensorCat.DualKink
import Canon.Published2.ColouredRibbonGraph.Expression

/-!
# Events of sweeps and slices

In the proofs a ribbon graph without coupons is drawn by a sweep, a sequence of elementary events
`RibbonDiagramB.SweepStep`: a cup, a cap, a crossing or a curl at the left end of a row of strands,
shifted to the right past some strands.  The official pictures are cut into slices, elementary
ribbon graphs with parallel strands on both sides.

An event that is no curl is one slice, and a curl is three slices: a minimum, a crossing of the
strand with itself and a maximum.  The slices that are events are those with a crossing, with a
minimum directed upwards on its left side, or with a maximum directed upwards on its right side.

## Main results

* `Published2.Links.SweepStep.isComposed_diagram`: the graph of an event is composed of its slices.
* `Published2.Links.SweepStep.exists_slices_eq_singleton_iff`: the slices that are events.
* `Published2.Links.SweepStep.slices_injective`: an event is determined by its slices.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.SweepStep

open RibbonDiagramB Published2.RibbonSlices Published2.ColouredRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A slice with one more strand on its left. -/
def shift (x : C × Bool) (s : Slice C) : Slice C := { s with left := x :: s.left }

/-- The slices of an elementary event, from below to above: one slice for a cup, a cap or a
crossing, and three slices for a curl, a minimum on the right of the strand, the crossing of the
strand with itself and a maximum. -/
def slices : {r r' : List (C × Bool)} → SweepStep C r r' → List (Slice C)
  | _, _, .cup V r => [⟨[], _, _, .cup V true, r⟩]
  | _, _, .cap V r => [⟨[], _, _, .cap V false, r⟩]
  | _, _, .cross o a b r => [⟨[], _, _, .crossing a b !o, r⟩]
  | _, _, .curl o a r => [⟨[a], _, _, .cup a.1 a.2, r⟩,
      ⟨[], _, _, .crossing a a !o, (a.1, !a.2) :: r⟩, ⟨[a], _, _, .cap a.1 a.2, r⟩]
  | _, _, .shift x t => (slices t).map (shift x)

/-- The row of a list, as an object of the category of ribbon graphs. -/
abbrev row (l : List (C × Bool)) : Row C := listRow l

/-- The class of an elementary ribbon graph. -/
abbrev pieceGraph {l m : List (C × Bool)} (p : Piece C l m) : row l ⟶ row m := Row.mk (expression p)

/-- The ribbon graph of a slice: its elementary piece between parallel strands. -/
abbrev graph (s : Slice C) :
    Row.flat s.left ⊗ (row s.source ⊗ Row.flat s.right) ⟶
      Row.flat s.left ⊗ (row s.target ⊗ Row.flat s.right) :=
  Row.flat s.left ◁ (pieceGraph s.piece ▷ Row.flat s.right)

/-- A ribbon graph is composed of the slices of a list, from below to above, up to rebracketings of
the rows between them. -/
inductive IsComposed : {X Y : Row C} → (X ⟶ Y) → List (Slice C) → Prop
  | nil {X Y : Row C} {a : X ⟶ Y} (ha : Row.IsStruct a) : IsComposed a []
  | cons {X Y : Row C} {s : Slice C} {L : List (Slice C)} {a : X ⟶ _} (ha : Row.IsStruct a)
      {f : _ ⟶ Y} (hf : IsComposed f L) : IsComposed (a ≫ graph s ≫ f) (s :: L)

section Generic

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- A morphism beside `L` and `R`, with one more object on the left of everything. -/
theorem whiskerLeft_slice {X Y L S T R : D} (x : D) (a : X ⟶ L ⊗ (S ⊗ R)) (p : S ⟶ T)
    (f : L ⊗ (T ⊗ R) ⟶ Y) :
    x ◁ (a ≫ L ◁ (p ▷ R) ≫ f) =
      (x ◁ a ≫ (α_ x L (S ⊗ R)).inv) ≫ (x ⊗ L) ◁ (p ▷ R) ≫ (α_ x L (T ⊗ R)).hom ≫ x ◁ f := by
  simp

/-- If `t` is closed up from `b` on the right by `c` and `e`, then `t ▷ R` is composed of `c`, `b`
and `e` between other objects. -/
theorem whiskerRight_curl {a a' : D} {t : a ⟶ a} {c : 𝟙_ D ⟶ a ⊗ a'} {b : a ⊗ a ⟶ a ⊗ a}
    {e : a ⊗ a' ⟶ 𝟙_ D}
    (h : t = (ρ_ a).inv ≫ a ◁ c ≫ (α_ a a a').inv ≫ b ▷ a' ≫ (α_ a a a').hom ≫ a ◁ e ≫ (ρ_ a).hom)
    (R : D) :
    t ▷ R = ((ρ_ a).inv ▷ R ≫ (a ⊗ 𝟙_ D) ◁ (λ_ R).inv) ≫ (a ⊗ 𝟙_ D) ◁ (c ▷ R) ≫
      (((ρ_ a).hom ▷ ((a ⊗ a') ⊗ R) ≫ a ◁ (α_ a a' R).hom ≫ (α_ a a (a' ⊗ R)).inv ≫ (λ_ _).inv) ≫
        𝟙_ D ◁ (b ▷ (a' ⊗ R)) ≫
      (((λ_ _).hom ≫ (α_ a a (a' ⊗ R)).hom ≫ a ◁ (α_ a a' R).inv ≫ (ρ_ a).inv ▷ ((a ⊗ a') ⊗ R)) ≫
        (a ⊗ 𝟙_ D) ◁ (e ▷ R) ≫
      ((a ⊗ 𝟙_ D) ◁ (λ_ R).hom ≫ (ρ_ a).hom ▷ R))) := by
  subst h
  monoidal

end Generic

namespace IsComposed

/-- Rebracketings below do not matter. -/
theorem struct_comp {X Y Z : Row C} {a : X ⟶ Y} (ha : Row.IsStruct a) {f : Y ⟶ Z}
    {L : List (Slice C)} (hf : IsComposed f L) : IsComposed (a ≫ f) L := by
  cases hf with
  | nil hb => exact .nil (ha.comp hb)
  | cons hb hf =>
    rw [← Category.assoc]
    exact .cons (ha.comp hb) hf

/-- A ribbon graph with one more strand on its left is composed of the slices with one more strand
on their left. -/
theorem shift (x : C × Bool) {X Y : Row C} {f : X ⟶ Y} {L : List (Slice C)} (hf : IsComposed f L) :
    IsComposed (Row.of x ◁ f) (L.map (SweepStep.shift x)) := by
  induction hf with
  | nil ha => exact .nil (ha.whiskerLeft _)
  | @cons X Y s L a ha f hf ih =>
    rw [whiskerLeft_slice]
    exact .cons (s := SweepStep.shift x s) ((ha.whiskerLeft _).comp (.associator_inv _ _ _))
      (ih.struct_comp (.associator_hom _ _ _))

end IsComposed

section Curl

attribute [local instance] Row.rightRigid

/-- A curl is a minimum on the right of the strand, the crossing of the strand with itself and a
maximum. -/
theorem curl_eq (o : Bool) (a : C × Bool) :
    Row.mk (if o then RibbonDiagramB.twistInv (FreeMonoidalCategory.of a)
        else RibbonDiagramB.twist (FreeMonoidalCategory.of a)) =
      (ρ_ (Row.of a)).inv ≫ Row.of a ◁ pieceGraph (.cup a.1 a.2) ≫
        (α_ (Row.of a) (Row.of a) (Row.of (a.1, !a.2))).inv ≫
          pieceGraph (.crossing a a !o) ▷ Row.of (a.1, !a.2) ≫
            (α_ (Row.of a) (Row.of a) (Row.of (a.1, !a.2))).hom ≫
              Row.of a ◁ pieceGraph (.cap a.1 a.2) ≫ (ρ_ (Row.of a)).hom := by
  obtain ⟨V, ε⟩ := a
  have h : pieceGraph (.cup V false) =
      (η_ (Row.pos V) (Row.neg V) ≫ (β_ (Row.neg V) (Row.pos V)).inv) ≫
        Row.neg V ◁ (Row.twist.app (Row.pos V)).inv :=
    (Row.isRibbon.twistedPairing_coevaluation_eq (Row.pos V)).symm.trans (Category.assoc _ _ _).symm
  cases ε <;> cases o
  · rw [h]
    exact (Row.isRibbon.rightPartialTrace_braiding_self_dual (Row.pos V)).symm
  · rw [h]
    exact (Row.isRibbon.rightPartialTrace_braiding_inv_self_dual (Row.pos V)).symm
  · exact (Pivotal.rightPartialTrace_braiding_self (Row.pos V) (Row.neg V)
      (Row.twist.app (Row.pos V))).symm
  · exact (Row.isRibbon.rightPartialTrace_braiding_inv_self (Row.pos V)).symm

end Curl

/-- An elementary ribbon graph between rebracketings, next to strands on its right, is one slice. -/
theorem isComposed_single {X Y : Row C} {l m : List (C × Bool)} (p : Piece C l m)
    (r : List (C × Bool)) {a : X ⟶ row l ⊗ Row.flat r} (ha : Row.IsStruct a)
    {b : row m ⊗ Row.flat r ⟶ Y} (hb : Row.IsStruct b) :
    IsComposed (a ≫ pieceGraph p ▷ Row.flat r ≫ b) [⟨[], l, m, p, r⟩] := by
  have h : a ≫ pieceGraph p ▷ Row.flat r ≫ b = (a ≫ (λ_ _).inv) ≫
      𝟙_ (Row C) ◁ (pieceGraph p ▷ Row.flat r) ≫ ((λ_ _).hom ≫ b) := by simp
  rw [h]
  exact .cons (s := ⟨[], l, m, p, r⟩) (ha.comp (.leftUnitor_inv _))
    (.nil ((Row.IsStruct.leftUnitor_hom _).comp hb))

/-- **The graph of an event is composed of its slices**: the diagram of a cup, a cap or a crossing
next to other strands is the official graph of one slice, and that of a curl is isotopic to the
composite of its three slices. -/
theorem isComposed_diagram : ∀ {r r' : List (C × Bool)} (t : SweepStep C r r'),
    IsComposed (X := Row.flat r) (Y := Row.flat r') (Row.mk t.diagram) (slices t)
  | _, _, .cup V r =>
    isComposed_single (.cup V true) r (.leftUnitor_inv _) (.associator_hom _ _ _)
  | _, _, .cap V r =>
    isComposed_single (.cap V false) r (.associator_inv _ _ _) (.leftUnitor_hom _)
  | _, _, .cross false a b r =>
    isComposed_single (.crossing a b true) r (.associator_inv _ _ _) (.associator_hom _ _ _)
  | _, _, .cross true a b r =>
    isComposed_single (.crossing a b false) r (.associator_inv _ _ _) (.associator_hom _ _ _)
  | _, _, .curl o a r => by
    have h : Row.mk (X := Row.flat (a :: r)) (Y := Row.flat (a :: r))
        (SweepStep.curl o a r).diagram =
          Row.mk (X := Row.of a) (Y := Row.of a)
            (if o then RibbonDiagramB.twistInv (FreeMonoidalCategory.of a)
              else RibbonDiagramB.twist (FreeMonoidalCategory.of a)) ▷ Row.flat r := by
      cases o <;> rfl
    rw [h, whiskerRight_curl (curl_eq o a)]
    refine .cons (s := ⟨[a], _, _, .cup a.1 a.2, r⟩) ?_ (.cons
      (s := ⟨[], _, _, .crossing a a !o, (a.1, !a.2) :: r⟩) ?_ (.cons
        (s := ⟨[a], _, _, .cap a.1 a.2, r⟩) ?_ (.nil ?_))) <;>
    repeat' first | assumption | constructor
  | _, _, .shift x t => (isComposed_diagram t).shift x

/-- The elementary ribbon graphs that are events of sweeps: the crossings, the minima that are
directed upwards on their left side and the maxima that are directed upwards on their right side. -/
def IsEvent : {l m : List (C × Bool)} → Piece C l m → Prop
  | _, _, .crossing _ _ _ => True
  | _, _, .cup _ ε => ε = true
  | _, _, .cap _ ε => ε = false
  | _, _, .coupon _ => False

/-- **The slices that are events**: a slice is the only slice of an event from `r` to `r'` exactly
when `r` and `r'` are the rows below and above it and its piece is a crossing, a minimum directed
upwards on its left side, or a maximum directed upwards on its right side. -/
theorem exists_slices_eq_singleton_iff (s : Slice C) {r r' : List (C × Bool)} :
    (∃ t : SweepStep C r r', slices t = [s]) ↔ s.left ++ (s.source ++ s.right) = r ∧
      s.left ++ (s.target ++ s.right) = r' ∧ IsEvent s.piece := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing s with
    | cup V r | cap V r | cross o a b r =>
      obtain rfl := List.singleton_injective ht
      exact ⟨rfl, rfl, by trivial⟩
    | curl o a r => exact absurd (congrArg List.length ht) (by simp [slices])
    | shift x t ih =>
      obtain ⟨s', hs', rfl⟩ := List.map_eq_singleton_iff.1 ht
      obtain ⟨h, h', hp⟩ := ih s' hs'
      exact ⟨congrArg (x :: ·) h, congrArg (x :: ·) h', hp⟩
  · obtain ⟨left, l, m, p, right⟩ := s
    rintro ⟨rfl, rfl, hp⟩
    induction left with
    | nil =>
      cases p with
      | crossing x y front => exact ⟨.cross (!front) x y right, by simp [slices]⟩
      | cup X ε =>
        obtain rfl : ε = true := hp
        exact ⟨.cup X right, rfl⟩
      | cap X ε =>
        obtain rfl : ε = false := hp
        exact ⟨.cap X right, rfl⟩
      | coupon f => exact hp.elim
    | cons x left ih =>
      obtain ⟨t, ht⟩ := ih hp
      exact ⟨.shift x t, by rw [slices, ht]; rfl⟩

/-- An event at the left end of the row is not one shifted past a strand. -/
theorem slices_ne_map_shift {s : Slice C} {L L' : List (Slice C)} (hs : s ∈ L) (h : s.left = [])
    (x : C × Bool) : L ≠ L'.map (shift x) := by
  rintro rfl
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hs
  exact List.cons_ne_nil _ _ h

/-- An event is determined by its slices. -/
theorem slices_injective {r r' : List (C × Bool)} :
    Function.Injective (slices : SweepStep C r r' → List (Slice C)) := by
  intro t t' h
  induction t with
  | cup V r =>
    cases t' with
    | cup => rfl
    | shift x t => exact (slices_ne_map_shift (List.mem_singleton_self _) rfl _ h).elim
  | cap V r =>
    cases t' with
    | cap => rfl
    | shift x t => exact (slices_ne_map_shift (List.mem_singleton_self _) rfl _ h).elim
  | cross o a b r =>
    cases t' with
    | cross o' => simpa [slices] using h
    | curl => simp [slices] at h
    | shift x t => exact (slices_ne_map_shift (List.mem_singleton_self _) rfl _ h).elim
  | curl o a r =>
    cases t' with
    | cross => simp [slices] at h
    | curl => simpa [slices] using h
    | shift x t =>
      exact (slices_ne_map_shift (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ h).elim
  | shift x t ih =>
    cases t' with
    | cup | cap | cross =>
      exact (slices_ne_map_shift (List.mem_singleton_self _) rfl _ h.symm).elim
    | curl =>
      exact (slices_ne_map_shift (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ h.symm).elim
    | shift x t' =>
      refine congrArg _ (ih (List.map_injective_iff.2 (fun s s' e => ?_) h))
      cases s
      cases s'
      simpa [shift] using e

end Published2.Links.SweepStep

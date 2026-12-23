/-
A coupon without bottom legs below three coupons with one top leg each.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.LatticeConjectures.Skein.UnitInterval
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# A coupon below three coupons

In the middle plane of the cube a rectangle, whose lanes all leave it upwards, stands below three
rectangles at one height, each of which receives its share of the lanes and sends one line to a
place on the top. Any two such drawings are joined by the drawings between them, so each has the
value of the expression of the composite.

## Main definitions

* `LatticeConjectures.Skein.FusedData`: the levels, rectangles and lines.
* `LatticeConjectures.Skein.FusedData.figure`: their figure with given colours.
* `LatticeConjectures.Skein.fusedExpr`: the expression of the composite.

## Main results

* `LatticeConjectures.Skein.FusedData.IsGood.mix`: between two drawings are drawings.
* `LatticeConjectures.Skein.FusedData.IsGood.isGood_planar`: the data are drawings in the plane.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonDiagramB Filter
open TangleB (combo_lt_combo)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} (W : Fin 3 → FreeMonoidalCategory (C × Bool)) (t : Fin 3 → C × Bool)

/-- The lanes between the lower and the upper coupons: the entries of the three rows. -/
abbrev LaneIndex : Type :=
  Σ i : Fin 3, Fin (ends (W i)).length

/-- The lanes from left to right. -/
def laneList : List (LaneIndex W) :=
  (List.finRange 3).flatMap fun i => (List.finRange _).map fun j => ⟨i, j⟩

variable {W} in
/-- One lane is left of another. -/
def laneLt (a b : LaneIndex W) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 < b.2.1

/-- Every lane is listed. -/
theorem mem_laneList (a : LaneIndex W) : a ∈ laneList W :=
  List.mem_flatMap.2 ⟨a.1, List.mem_finRange _, List.mem_map.2 ⟨a.2, List.mem_finRange _, rfl⟩⟩

/-- The lanes are listed from left to right. -/
theorem pairwise_laneList : (laneList W).Pairwise laneLt := by
  refine List.pairwise_flatMap.2 ⟨fun i _ => List.pairwise_map.2 ?_, ?_⟩
  · exact (List.pairwise_lt_finRange _).imp fun h => Or.inr ⟨rfl, h⟩
  · refine (List.pairwise_lt_finRange 3).imp fun h a ha b hb => Or.inl ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
    exact h

variable {W} in
/-- Distinct lanes are ordered. -/
theorem laneLt_or {a b : LaneIndex W} (h : a ≠ b) : laneLt a b ∨ laneLt b a := by
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · obtain ⟨i, j⟩ := a
    obtain ⟨i', j'⟩ := b
    obtain rfl : i = i' := h1
    rcases lt_trichotomy j.1 j'.1 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨rfl, h2⟩)
    · exact absurd (by rw [Fin.ext h2]) h
    · exact Or.inr (Or.inr ⟨rfl, h2⟩)
  · exact Or.inr (Or.inl h1)

/-- The row below the three coupons. -/
abbrev bottomRow : FreeMonoidalCategory (C × Bool) :=
  (W 0).tensor ((W 1).tensor (W 2))

/-- The row of the three top lines. -/
abbrev topRow : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (t 0)).tensor
    ((FreeMonoidalCategory.of (t 1)).tensor (FreeMonoidalCategory.of (t 2)))

/-- The places of the three top lines. -/
def topPlace : Fin 3 → ℝ :=
  ![1 / 4, 5 / 8, 7 / 8]

/-- The points on the top are the places of the three lines. -/
theorem mem_boundary_topRow_iff {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (boundary (topRow t)).pts ↔
      ∃ i, a = ((1 / 2, topPlace i), (1, 0), (t i).1, (t i).2) := by
  have key : ∀ j : Fin (ends (topRow t)).length,
      rowY (topRow t) j = topPlace ⟨j.1, j.2.trans_eq rfl⟩ ∧
        rowEnd (topRow t) j = t ⟨j.1, j.2.trans_eq rfl⟩ := by
    rintro ⟨j, hj⟩
    change j < 3 at hj
    rcases j with _ | _ | _ | j <;>
      first
      | omega
      | (refine ⟨?_, rfl⟩
         simp [rowY, topPlace, places, Block.comp, Block.app, Block.lin, Block.lHalf, Block.rHalf,
           Block.rect, Block.one]
         try norm_num)
  rw [mem_boundary_pts_iff]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, by rw [(key j).1, (key j).2]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.1, i.2⟩, by rw [(key _).1, (key _).2]⟩

/-- The ribbons: the lanes and the three top lines. -/
def fusedEnum : LaneIndex W ⊕ Fin 3 ≃ Fin (Fintype.card (LaneIndex W ⊕ Fin 3)) :=
  Fintype.equivFin _

/-- The graph of a coupon below three coupons. -/
def fusedGraph : RibbonGraphB where
  ribbons := Fintype.card (LaneIndex W ⊕ Fin 3)
  coupons := 4
  dir r := Sum.elim (fun a => (rowEnd (W a.1) a.2).2) (fun i => (t i).2) ((fusedEnum W).symm r)
  annular _ := false
  legs c top := Fin.cases
    (if top then (laneList W).map fun a => (fusedEnum W (.inl a), false) else [])
    (fun i => if top then [(fusedEnum W (.inr i), false)]
      else (List.finRange _).map fun j => (fusedEnum W (.inl ⟨i, j⟩), true)) c
  legs_nodup c top := by
    induction c using Fin.cases with
    | zero =>
      cases top
      · simp
      · refine List.Nodup.map (fun a b h => ?_) ?_
        · exact Sum.inl_injective ((fusedEnum W).injective (congrArg Prod.fst h))
        · exact (pairwise_laneList W).imp fun {a b} h e => by
            subst e
            rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
    | succ i =>
      cases top
      · refine List.Nodup.map (fun a b h => ?_) (List.nodup_finRange _)
        simpa using congrArg Prod.fst h
      · simp
  legs_disjoint c top c' top' h := by
    let home : Fin (Fintype.card (LaneIndex W ⊕ Fin 3)) × Bool → Fin 4 × Bool := fun b =>
      Sum.elim (fun a => bif b.2 then (a.1.succ, false) else (0, true))
        (fun i => (i.succ, true)) ((fusedEnum W).symm b.1)
    have key : ∀ (c : Fin 4) (top : Bool) b, b ∈ Fin.cases
        (motive := fun _ => List (Fin (Fintype.card (LaneIndex W ⊕ Fin 3)) × Bool))
        (if top then (laneList W).map fun a => (fusedEnum W (.inl a), false) else [])
        (fun i => if top then [(fusedEnum W (.inr i), false)]
          else (List.finRange _).map fun j => (fusedEnum W (.inl ⟨i, j⟩), true)) c →
        home b = (c, top) := by
      intro c top b hb
      induction c using Fin.cases with
      | zero =>
        cases top
        · simp at hb
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb
          simp [home]
      | succ i =>
        cases top
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
          simp [home]
        · obtain rfl := List.mem_singleton.1 hb
          simp [home]
    exact fun {b} hx hy => h ((key _ _ b hx).symm.trans (key _ _ b hy))
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

/-- A base is at a coupon unless it is the upper end of a top line. -/
theorem isFree_fusedGraph_iff (b : Fin (fusedGraph W t).ribbons × Bool) :
    (fusedGraph W t).IsFree b ↔ ∃ i, b = (fusedEnum W (.inr i), true) := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨r, e⟩ := b
    obtain ⟨x, rfl⟩ := (fusedEnum W).surjective r
    rcases x with a | i
    · cases e
      · exact absurd (List.mem_map.2 ⟨a, mem_laneList W a, rfl⟩) (h (0 : Fin 4) true)
      · exact absurd (List.mem_map.2 ⟨a.2, List.mem_finRange _, rfl⟩) (h a.1.succ false)
    · cases e
      · exact absurd (List.mem_singleton.2 rfl) (h i.succ true)
      · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨rfl, fun c top => ?_⟩
    change Fin 4 at c
    induction c using Fin.cases <;> cases top <;> intro hb <;>
      simp only [fusedGraph, Fin.cases_zero, Fin.cases_succ] at hb
    · exact List.not_mem_nil hb
    · obtain ⟨a, -, e⟩ := List.mem_map.1 hb
      exact Bool.false_ne_true (congrArg Prod.snd e)
    · obtain ⟨a, -, e⟩ := List.mem_map.1 hb
      exact Sum.inl_ne_inr ((fusedEnum W).injective (congrArg Prod.fst e))
    · exact Bool.false_ne_true (congrArg Prod.snd (List.mem_singleton.1 hb)).symm

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of the ribbons. -/
def fusedRibbonColour (r : Fin (fusedGraph W t).ribbons) : C :=
  Sum.elim (fun a => (rowEnd (W a.1) a.2).1) (fun i => (t i).1) ((fusedEnum W).symm r)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The directions and colours of the lanes and the top lines. -/
theorem fusedGraph_ribbon (x : LaneIndex W ⊕ Fin 3) :
    (fusedGraph W t).dir (fusedEnum W x) =
        Sum.elim (fun a => (rowEnd (W a.1) a.2).2) (fun i => (t i).2) x ∧
      fusedRibbonColour W t (fusedEnum W x) =
        Sum.elim (fun a => (rowEnd (W a.1) a.2).1) (fun i => (t i).1) x :=
  ⟨congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ x),
    congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ x)⟩

/-- The objects of a base are those of its row. -/
theorem baseColour_fusedGraph :
    (fusedGraph W t).baseColour (fusedRibbonColour W t) (0 : Fin 4) true =
        tensorList (endObjs (bottomRow W)) ∧
      ∀ i : Fin 3,
        (fusedGraph W t).baseColour (fusedRibbonColour W t) i.succ false =
            tensorList (endObjs (W i)) ∧
          (fusedGraph W t).baseColour (fusedRibbonColour W t) i.succ true =
            tensorList (endObjs (FreeMonoidalCategory.of (t i))) := by
  have gen : ∀ (r : Fin (fusedGraph W t).ribbons) (e : Bool),
      (fusedGraph W t).legColour (fusedRibbonColour W t) e (r, e) =
        signedObj (fusedRibbonColour W t r, (fusedGraph W t).dir r) := fun r e => by
    cases h : (fusedGraph W t).dir r <;> cases e <;> simp [legColour, upward, signedObj, h]
  have key : ∀ (x : LaneIndex W ⊕ Fin 3) (e : Bool),
      (fusedGraph W t).legColour (fusedRibbonColour W t) e (fusedEnum W x, e) =
        signedObj (Sum.elim (fun a => rowEnd (W a.1) a.2) t x) := fun x e => by
    refine (gen _ e).trans ((congrArg₂ (fun X d => signedObj (X, d))
      (fusedGraph_ribbon W t x).2 (fusedGraph_ribbon W t x).1).trans ?_)
    cases x <;> rfl
  have keys : ∀ i : Fin 3, ((List.finRange (ends (W i)).length).map fun j =>
      signedObj (rowEnd (W i) j)) = endObjs (W i) := fun i => by
    rw [endObjs_eq_map]
    exact List.ext_getElem (by simp) fun n h1 h2 => by simp [rowEnd]
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · change tensorList (((laneList W).map fun a => (fusedEnum W (.inl a), false)).map
      ((fusedGraph W t).legColour (fusedRibbonColour W t) false)) = _
    refine congrArg tensorList ?_
    refine List.map_map.trans ((List.map_congr_left
      (g := fun a => signedObj (rowEnd (W a.1) a.2)) ?_).trans ?_)
    · exact fun a _ => key (.inl a) false
    simp only [laneList, List.map_flatMap, List.map_map, Function.comp_def, keys]
    simp [List.finRange_succ, endObjs]
  · change tensorList (((List.finRange _).map fun j => (fusedEnum W (.inl ⟨i, j⟩), true)).map
      ((fusedGraph W t).legColour (fusedRibbonColour W t) true)) = _
    refine congrArg tensorList ?_
    refine List.map_map.trans ((List.map_congr_left
      (g := fun j => signedObj (rowEnd (W i) j)) ?_).trans (keys i))
    exact fun j _ => key (.inl ⟨i, j⟩) true
  · change tensorList [(fusedGraph W t).legColour (fusedRibbonColour W t) false
      (fusedEnum W (.inr i), false)] = _
    rw [key (.inr i) false]
    rfl

/-- The colours: a morphism from nothing to the row below and one from each of the three rows to
its top line. -/
def fusedColouring (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    (fusedGraph W t).Colouring C where
  ribbon := fusedRibbonColour W t
  coupon c := Fin.cases
    (motive := fun c => (fusedGraph W t).baseColour (fusedRibbonColour W t) c false ⟶
      (fusedGraph W t).baseColour (fusedRibbonColour W t) c true)
    (((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫ φ ≫
        (rowIso (bottomRow W)).inv) ≫ eqToHom (baseColour_fusedGraph W t).1.symm)
    (fun i => eqToHom ((baseColour_fusedGraph W t).2 i).1 ≫
      ((rowIso (W i)).hom ≫ f i ≫ (rowIso (FreeMonoidalCategory.of (t i))).inv) ≫
        eqToHom ((baseColour_fusedGraph W t).2 i).2.symm) c

/-- The expression of a coupon below three coupons. -/
def fusedExpr (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    RibbonDiagramB C FreeMonoidalCategory.unit (topRow t) :=
  (RibbonDiagramB.coupon FreeMonoidalCategory.unit (bottomRow W) φ).comp
    ((RibbonDiagramB.coupon (W 0) _ (f 0)).tensor
      ((RibbonDiagramB.coupon (W 1) _ (f 1)).tensor (RibbonDiagramB.coupon (W 2) _ (f 2))))

/-- The height of the parameter `s` on a line between two levels. -/
def levelLine (a b s : ℝ) : ℝ :=
  a + (b - a) * s

/-- The levels of a drawing, the rows of its four rectangles, the lanes and the top lines. -/
structure FusedData where
  /-- The bottom and top of the lower rectangle, then of the upper ones. -/
  level : Fin 4 → ℝ
  /-- The lower rectangle along the row. -/
  root : ℝ → ℝ
  /-- The upper rectangles along the row. -/
  coupon : Fin 3 → ℝ → ℝ
  /-- The lanes along the row. -/
  lane : LaneIndex W → ℝ → ℝ
  /-- The top lines along the row. -/
  topLine : Fin 3 → ℝ → ℝ

namespace FusedData

variable {W} {t} (F G : FusedData W)

/-- The point of a lane at a parameter. -/
def laneCurve (a : LaneIndex W) (s : ℝ) : ℝ × ℝ :=
  (F.lane a s, levelLine (F.level 1) (F.level 2) s)

/-- The point of a top line at a parameter. -/
def topCurve (i : Fin 3) (s : ℝ) : ℝ × ℝ :=
  (F.topLine i s, levelLine (F.level 3) 1 s)

/-- The drawing in the plane. -/
def planar (t : Fin 3 → C × Bool) : PlanarCurves (fusedGraph W t) where
  curve r := Sum.elim F.laneCurve F.topCurve ((fusedEnum W).symm r)
  across c q := Fin.cases (F.root q.1) (fun i => F.coupon i q.1) c
  low c := Fin.cases (F.level 0) (fun _ => F.level 2) c
  high c := Fin.cases (F.level 1 - F.level 0) (fun _ => F.level 3 - F.level 2) c

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes and top lines of the drawing. -/
theorem planar_curve (x : LaneIndex W ⊕ Fin 3) :
    (F.planar t).curve (fusedEnum W x) = Sum.elim F.laneCurve F.topCurve x :=
  congrArg (Sum.elim F.laneCurve F.topCurve) (Equiv.symm_apply_apply _ x)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lower square of the drawing. -/
theorem planar_square_zero (q : ℝ × ℝ) :
    (F.planar t).square (0 : Fin 4) q =
      (F.root q.1, levelLine (F.level 0) (F.level 1) q.2) :=
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The upper squares of the drawing. -/
theorem planar_square_succ (i : Fin 3) (q : ℝ × ℝ) :
    (F.planar t).square i.succ q =
      (F.coupon i q.1, levelLine (F.level 2) (F.level 3) q.2) :=
  rfl

/-- The figure of a drawing with given colours. -/
def figure (t : Fin 3 → C × Bool) (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) : Figure C :=
  (⨆ a, curveFigure (fun s => ((1 / 2 : ℝ), F.laneCurve a s)) (fun _ => (1, 0, 0))
      (outward (rowEnd (W a.1) a.2).2) (rowEnd (W a.1) a.2).1) ⊔
    (⨆ i, curveFigure (fun s => ((1 / 2 : ℝ), F.topCurve i s)) (fun _ => (1, 0, 0))
      (outward (t i).2) (t i).1) ⊔
    (∅, insert (unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), F.root q.1, levelLine (F.level 0) (F.level 1) q.2),
        Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫ φ ≫
          (rowIso (bottomRow W)).inv))
      (range fun i => (unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), F.coupon i q.1, levelLine (F.level 2) (F.level 3) q.2),
        Arrow.mk ((rowIso (W i)).hom ≫ f i ≫ (rowIso (FreeMonoidalCategory.of (t i))).inv))))

/-- The figure of the drawing is the figure of the data. -/
theorem shapeFigure_planar (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    shapeFigure ((F.planar t).shape (fusedColouring W t φ f)) = F.figure t φ f := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [figure, Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, union_empty,
      mem_union, mem_iUnion]
    have key : ∀ x : LaneIndex W ⊕ Fin 3,
        ((F.planar t).shape (fusedColouring W t φ f)).strand (fusedEnum W x) =
            (fun s => ((1 / 2 : ℝ), Sum.elim F.laneCurve F.topCurve x s)) ∧
          (fusedGraph W t).dir (fusedEnum W x) =
            Sum.elim (fun a => (rowEnd (W a.1) a.2).2) (fun i => (t i).2) x ∧
          fusedRibbonColour W t (fusedEnum W x) =
            Sum.elim (fun a => (rowEnd (W a.1) a.2).1) (fun i => (t i).1) x := fun x =>
      ⟨congrArg (fun γ : ℝ → ℝ × ℝ => fun s => ((1 / 2 : ℝ), γ s)) (F.planar_curve x),
        congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ x),
        congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ x)⟩
    have hmem : ∀ x : LaneIndex W ⊕ Fin 3, ∀ s : ℝ, ∀ (p q c : ℝ),
        (((F.planar t).shape (fusedColouring W t φ f)).strand (fusedEnum W x) s,
          (p * outward ((fusedGraph W t).dir (fusedEnum W x))) •
            deriv (((F.planar t).shape (fusedColouring W t φ f)).strand (fusedEnum W x)) s,
          q • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c •
            deriv (((F.planar t).shape (fusedColouring W t φ f)).strand (fusedEnum W x)) s,
          fusedRibbonColour W t (fusedEnum W x)) =
        (((1 / 2 : ℝ), Sum.elim F.laneCurve F.topCurve x s),
          (p * outward (Sum.elim (fun a => (rowEnd (W a.1) a.2).2) (fun i => (t i).2) x)) •
            deriv (fun s => ((1 / 2 : ℝ), Sum.elim F.laneCurve F.topCurve x s)) s,
          q • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c •
            deriv (fun s => ((1 / 2 : ℝ), Sum.elim F.laneCurve F.topCurve x s)) s,
          Sum.elim (fun a => (rowEnd (W a.1) a.2).1) (fun i => (t i).1) x) := fun x s p q c => by
      rw [(key x).1, (key x).2.1, (key x).2.2]
    constructor
    · rintro ⟨r, s, hs, x, hx, y, hy, c, rfl⟩
      obtain ⟨a | i, rfl⟩ := (fusedEnum W).surjective r
      · exact Or.inl ⟨a, s, hs, x, hx, y, hy, c, hmem _ s x y c⟩
      · exact Or.inr ⟨i, s, hs, x, hx, y, hy, c, hmem _ s x y c⟩
    · rintro (⟨a, s, hs, x, hx, y, hy, c, rfl⟩ | ⟨i, s, hs, x, hx, y, hy, c, rfl⟩)
      · exact ⟨fusedEnum W (.inl a), s, hs, x, hx, y, hy, c, (hmem (.inl a) s x y c).symm⟩
      · exact ⟨fusedEnum W (.inr i), s, hs, x, hx, y, hy, c, (hmem (.inr i) s x y c).symm⟩
  · have hroot : Arrow.mk ((fusedColouring W t φ f).coupon (0 : Fin 4)) =
        Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫
          φ ≫ (rowIso (bottomRow W)).inv) := Arrow.arrow_mk_comp_eqToHom _ _
    have hsucc : ∀ i : Fin 3, Arrow.mk ((fusedColouring W t φ f).coupon i.succ) =
        Arrow.mk ((rowIso (W i)).hom ≫ f i ≫
          (rowIso (FreeMonoidalCategory.of (t i))).inv) := fun i =>
      (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)
    simp only [figure, Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd, sup_eq_union,
      iSup_eq_iUnion, iUnion_empty, empty_union]
    refine (congrArg range (funext fun c : Fin 4 => ?_ : _ = Fin.cases
      (motive := fun _ => ({q : ℝ × ℝ // q ∈ unitSquare} → ℝ × ℝ × ℝ) × Arrow C)
      (unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), F.root q.1, levelLine (F.level 0) (F.level 1) q.2),
        Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫ φ ≫
          (rowIso (bottomRow W)).inv))
      (fun i => (unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), F.coupon i q.1, levelLine (F.level 2) (F.level 3) q.2),
        Arrow.mk ((rowIso (W i)).hom ≫ f i ≫ (rowIso (FreeMonoidalCategory.of (t i))).inv))))).trans
      (Fin.range_cons _ _)
    induction c using Fin.cases with
    | zero => exact Prod.ext rfl hroot
    | succ i => exact Prod.ext rfl (hsucc i)

/-- The drawing between two drawings. -/
def mix (u : ℝ) : FusedData W where
  level i := (1 - u) * F.level i + u * G.level i
  root x := (1 - u) * F.root x + u * G.root x
  coupon i x := (1 - u) * F.coupon i x + u * G.coupon i x
  lane a s := (1 - u) * F.lane a s + u * G.lane a s
  topLine i s := (1 - u) * F.topLine i s + u * G.topLine i s

/-- The conditions that make the data a drawing: levels in order inside the cube, the rectangles
beside each other, the lines ordered, ending on their rectangles and on their places. -/
structure IsGood : Prop where
  level_strictMono : StrictMono F.level
  level_mem : ∀ i, F.level i ∈ Ioo (0 : ℝ) 1
  contDiff_root : ContDiff ℝ ∞ F.root
  contDiff_coupon : ∀ i, ContDiff ℝ ∞ (F.coupon i)
  contDiff_lane : ∀ a, ContDiff ℝ ∞ (F.lane a)
  contDiff_topLine : ∀ i, ContDiff ℝ ∞ (F.topLine i)
  deriv_root_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv F.root x
  deriv_coupon_pos : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (F.coupon i) x
  root_mem : 0 < F.root 0 ∧ F.root 1 < 1
  coupon_mem : ∀ i, 0 < F.coupon i 0 ∧ F.coupon i 1 < 1
  coupon_lt : ∀ i j, i < j → F.coupon i 1 < F.coupon j 0
  lane_mem : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, F.lane a s ∈ Ioo (0 : ℝ) 1
  lane_lt : ∀ a b, laneLt a b → ∀ s ∈ Icc (0 : ℝ) 1, F.lane a s < F.lane b s
  lane_zero : ∀ a, F.lane a 0 ∈ Ioo (F.root 0) (F.root 1)
  lane_one : ∀ a, F.lane a 1 ∈ Ioo (F.coupon a.1 0) (F.coupon a.1 1)
  topLine_mem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, F.topLine i s ∈ Ioo (0 : ℝ) 1
  topLine_lt : ∀ i j, i < j → ∀ s ∈ Icc (0 : ℝ) 1, F.topLine i s < F.topLine j s
  topLine_zero : ∀ i, F.topLine i 0 ∈ Ioo (F.coupon i 0) (F.coupon i 1)
  topLine_one : ∀ i, ∀ᶠ s in 𝓝[Icc 0 1] 1, F.topLine i s = topPlace i

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Convex combinations stay between strict bounds. -/
theorem mix_mem {a b c a' b' c' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : b ∈ Ioo a c)
    (h' : b' ∈ Ioo a' c') :
    (1 - u) * b + u * b' ∈ Ioo ((1 - u) * a + u * a') ((1 - u) * c + u * c') :=
  ⟨combo_lt_combo hu h.1 h'.1, combo_lt_combo hu h.2 h'.2⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
variable {F G} in
/-- Between two drawings are drawings. -/
theorem IsGood.mix (hF : F.IsGood) (hG : G.IsGood) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (F.mix G u).IsGood := by
  have hd : ∀ {f g : ℝ → ℝ} {x : ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → 0 < deriv f x →
      0 < deriv g x → 0 < deriv (fun x => (1 - u) * f x + u * g x) x := by
    intro f g x hf hg h h'
    rw [(((hf.differentiable (by simp) x).hasDerivAt.const_mul (1 - u)).fun_add
      ((hg.differentiable (by simp) x).hasDerivAt.const_mul u)).deriv]
    simpa using combo_lt_combo hu (x := 0) (x' := 0) h h'
  have hmem : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
      (1 - u) * a + u * b ∈ Ioo (0 : ℝ) 1 := fun ha hb => by
    simpa using mix_mem hu ha hb
  have hc : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x => (1 - u) * f x + u * g x := fun hf hg =>
    (contDiff_const.mul hf).add (contDiff_const.mul hg)
  exact {
    level_strictMono := fun i j h =>
      combo_lt_combo hu (hF.level_strictMono h) (hG.level_strictMono h)
    level_mem := fun i => hmem (hF.level_mem i) (hG.level_mem i)
    contDiff_root := hc hF.contDiff_root hG.contDiff_root
    contDiff_coupon := fun i => hc (hF.contDiff_coupon i) (hG.contDiff_coupon i)
    contDiff_lane := fun a => hc (hF.contDiff_lane a) (hG.contDiff_lane a)
    contDiff_topLine := fun i => hc (hF.contDiff_topLine i) (hG.contDiff_topLine i)
    deriv_root_pos := fun x hx => hd hF.contDiff_root hG.contDiff_root (hF.deriv_root_pos x hx)
      (hG.deriv_root_pos x hx)
    deriv_coupon_pos := fun i x hx => hd (hF.contDiff_coupon i) (hG.contDiff_coupon i)
      (hF.deriv_coupon_pos i x hx) (hG.deriv_coupon_pos i x hx)
    root_mem := ⟨(by simpa [FusedData.mix] using combo_lt_combo hu hF.root_mem.1 hG.root_mem.1),
      (by simpa [FusedData.mix] using combo_lt_combo hu hF.root_mem.2 hG.root_mem.2)⟩
    coupon_mem := fun i =>
      ⟨(by simpa [FusedData.mix] using combo_lt_combo hu (hF.coupon_mem i).1 (hG.coupon_mem i).1),
        (by simpa [FusedData.mix] using combo_lt_combo hu (hF.coupon_mem i).2 (hG.coupon_mem i).2)⟩
    coupon_lt := fun i j h => combo_lt_combo hu (hF.coupon_lt i j h) (hG.coupon_lt i j h)
    lane_mem := fun a s hs => hmem (hF.lane_mem a s hs) (hG.lane_mem a s hs)
    lane_lt := fun a b h s hs => combo_lt_combo hu (hF.lane_lt a b h s hs) (hG.lane_lt a b h s hs)
    lane_zero := fun a => mix_mem hu (hF.lane_zero a) (hG.lane_zero a)
    lane_one := fun a => mix_mem hu (hF.lane_one a) (hG.lane_one a)
    topLine_mem := fun i s hs => hmem (hF.topLine_mem i s hs) (hG.topLine_mem i s hs)
    topLine_lt := fun i j h s hs =>
      combo_lt_combo hu (hF.topLine_lt i j h s hs) (hG.topLine_lt i j h s hs)
    topLine_zero := fun i => mix_mem hu (hF.topLine_zero i) (hG.topLine_zero i)
    topLine_one := fun i => by
      filter_upwards [hF.topLine_one i, hG.topLine_one i] with s h h'
      simp [FusedData.mix, h, h']
      ring }

variable {F}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point between two levels lies between them. -/
theorem levelLine_mem_Icc {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    levelLine a b s ∈ Icc a b :=
  ⟨by rw [levelLine]; nlinarith [hs.1], by rw [levelLine]; nlinarith [hs.2]⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The parameter between two levels is determined by the point. -/
theorem levelLine_inj {a b s s' : ℝ} (hab : a < b) (e : levelLine a b s = levelLine a b s') :
    s = s' :=
  mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel e)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- At the parameter `0` lies the first level. -/
theorem levelLine_zero (a b : ℝ) : levelLine a b 0 = a := by
  simp [levelLine]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- At the parameter `1` lies the second level. -/
theorem levelLine_one (a b : ℝ) : levelLine a b 1 = b := by
  simp [levelLine]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The velocity between two levels. -/
theorem hasDerivAt_levelLine (a b s : ℝ) : HasDerivAt (levelLine a b) (b - a) s :=
  (((hasDerivAt_id s).const_mul (b - a)).const_add a).congr_deriv (mul_one _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The rectangles keep to their intervals. -/
theorem IsGood.rect_mem (h : F.IsGood) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    F.root x ∈ Icc (F.root 0) (F.root 1) ∧
      ∀ i, F.coupon i x ∈ Icc (F.coupon i 0) (F.coupon i 1) := by
  have key : ∀ {g : ℝ → ℝ}, StrictMonoOn g (Icc 0 1) → g x ∈ Icc (g 0) (g 1) := fun hg =>
    ⟨hg.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1,
      hg.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  exact ⟨key (strictMonoOn_of_deriv_pos_Icc h.contDiff_root h.deriv_root_pos),
    fun i => key (strictMonoOn_of_deriv_pos_Icc (h.contDiff_coupon i) (h.deriv_coupon_pos i))⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The intervals of the upper rectangles are disjoint. -/
theorem IsGood.coupon_eq (h : F.IsGood) {i j : Fin 3} {y : ℝ}
    (hi : y ∈ Icc (F.coupon i 0) (F.coupon i 1))
    (hj : y ∈ Icc (F.coupon j 0) (F.coupon j 1)) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · linarith [h.coupon_lt i j e, hi.2, hj.1]
  · exact e
  · linarith [h.coupon_lt j i e, hj.2, hi.1]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The height of a lane changes at a constant rate. -/
theorem deriv_laneCurve_snd (h : F.IsGood) (a : LaneIndex W) (s : ℝ) :
    (deriv (F.laneCurve a) s).2 = F.level 2 - F.level 1 :=
  congrArg Prod.snd (((h.contDiff_lane a).differentiable (by simp) s).hasDerivAt.prodMk
    (hasDerivAt_levelLine _ _ s)).deriv

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The height of a top line changes at a constant rate. -/
theorem deriv_topCurve_snd (h : F.IsGood) (i : Fin 3) (s : ℝ) :
    (deriv (F.topCurve i) s).2 = 1 - F.level 3 :=
  congrArg Prod.snd (((h.contDiff_topLine i).differentiable (by simp) s).hasDerivAt.prodMk
    (hasDerivAt_levelLine _ _ s)).deriv

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines of the drawing do not meet. -/
theorem IsGood.planar_injective (h : F.IsGood) (r r' : Fin (fusedGraph W t).ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (F.planar t).curve r s = (F.planar t).curve r' s') : r = r' ∧ s = s' := by
  have h12 : F.level 1 < F.level 2 := h.level_strictMono (by decide)
  have h23 : F.level 2 < F.level 3 := h.level_strictMono (by decide)
  have h3 := (h.level_mem 3).2
  obtain ⟨a | i, rfl⟩ := (fusedEnum W).surjective r <;>
    obtain ⟨b | j, rfl⟩ := (fusedEnum W).surjective r' <;>
    rw [planar_curve, planar_curve] at e <;>
    simp only [Sum.elim_inl, Sum.elim_inr, laneCurve, topCurve, Prod.mk.injEq] at e <;>
    obtain ⟨e1, e2⟩ := e
  · obtain rfl := levelLine_inj h12 e2
    refine ⟨?_, rfl⟩
    by_contra hne
    rcases laneLt_or (fun e : a = b => hne (congrArg (fun x => fusedEnum W (.inl x)) e))
      with e' | e'
    · linarith [h.lane_lt _ _ e' s hs]
    · linarith [h.lane_lt _ _ e' s hs]
  · linarith [(levelLine_mem_Icc h12.le hs).2, (levelLine_mem_Icc h3.le hs').1]
  · linarith [(levelLine_mem_Icc h12.le hs').2, (levelLine_mem_Icc h3.le hs).1]
  · obtain rfl := levelLine_inj h3 e2
    refine ⟨?_, rfl⟩
    rcases lt_trichotomy i j with e' | e' | e'
    · linarith [h.topLine_lt _ _ e' s hs]
    · rw [e']
    · linarith [h.topLine_lt _ _ e' s hs]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The rectangles of the drawing lie in the open square and do not meet. -/
theorem IsGood.planar_squares (h : F.IsGood) :
    (∀ c, ∀ q ∈ unitSquare, (F.planar t).square c q ∈ openSquare) ∧
      ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
        (F.planar t).square c q = (F.planar t).square c' q' → c = c' := by
  have h01 : F.level 0 < F.level 1 := h.level_strictMono (by decide)
  have h12 : F.level 1 < F.level 2 := h.level_strictMono (by decide)
  have h23 : F.level 2 < F.level 3 := h.level_strictMono (by decide)
  have h0 := (h.level_mem 0).1
  have h3 := (h.level_mem 3).2
  refine ⟨fun c q hq => ?_, fun c c' q hq q' hq' e => ?_⟩
  · change Fin 4 at c
    induction c using Fin.cases with
    | zero =>
      obtain ⟨h4, h5⟩ := (h.rect_mem hq.1).1
      obtain ⟨h6, h7⟩ := levelLine_mem_Icc h01.le hq.2
      exact ⟨⟨h.root_mem.1.trans_le h4, h5.trans_lt h.root_mem.2⟩, ⟨h0.trans_le h6,
        show levelLine (F.level 0) (F.level 1) q.2 < 1 by linarith⟩⟩
    | succ i =>
      obtain ⟨h4, h5⟩ := (h.rect_mem hq.1).2 i
      obtain ⟨h6, h7⟩ := levelLine_mem_Icc h23.le hq.2
      exact ⟨⟨(h.coupon_mem i).1.trans_le h4, h5.trans_lt (h.coupon_mem i).2⟩,
        ⟨show 0 < levelLine (F.level 2) (F.level 3) q.2 by linarith, h7.trans_lt h3⟩⟩
  · change Fin 4 at c c'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    induction c using Fin.cases <;> induction c' using Fin.cases
    · rfl
    · change levelLine (F.level 0) (F.level 1) q.2 = levelLine (F.level 2) (F.level 3) q'.2 at e2
      linarith [(levelLine_mem_Icc h01.le hq.2).2, (levelLine_mem_Icc h23.le hq'.2).1]
    · change levelLine (F.level 2) (F.level 3) q.2 = levelLine (F.level 0) (F.level 1) q'.2 at e2
      linarith [(levelLine_mem_Icc h23.le hq.2).1, (levelLine_mem_Icc h01.le hq'.2).2]
    · rename_i i j
      have e1' : F.coupon i q.1 = F.coupon j q'.1 := e1
      rw [h.coupon_eq ((h.rect_mem hq.1).2 i) (e1' ▸ (h.rect_mem hq'.1).2 j)]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines of the drawing meet the rectangles only at their ends. -/
theorem IsGood.planar_avoids (h : F.IsGood) (r : Fin (fusedGraph W t).ribbons)
    (c : Fin (fusedGraph W t).coupons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (e : (F.planar t).curve r s = (F.planar t).square c q) :
    ∃ b top, (r, b) ∈ (fusedGraph W t).legs c top ∧ s = RibbonGraphB.level b ∧
      q.2 = RibbonGraphB.level top := by
  have h01 : F.level 0 < F.level 1 := h.level_strictMono (by decide)
  have h12 : F.level 1 < F.level 2 := h.level_strictMono (by decide)
  have h23 : F.level 2 < F.level 3 := h.level_strictMono (by decide)
  have h3 := (h.level_mem 3).2
  change Fin 4 at c
  obtain ⟨a | i, rfl⟩ := (fusedEnum W).surjective r <;> induction c using Fin.cases <;>
    rw [planar_curve] at e <;>
    first
      | rw [planar_square_zero] at e
      | rw [planar_square_succ] at e
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, laneCurve, topCurve, Prod.mk.injEq] at e
  all_goals obtain ⟨e1, e2⟩ := e
  · have hh : levelLine (F.level 1) (F.level 2) s = levelLine (F.level 0) (F.level 1) q.2 := e2
    have hs0 : s = 0 := levelLine_inj h12 (by
      rw [levelLine_zero];
      linarith [(levelLine_mem_Icc h01.le hq.2).2, (levelLine_mem_Icc h12.le hs).1])
    have hq1 : q.2 = 1 := levelLine_inj h01 (by
      rw [levelLine_one, ← hh, hs0, levelLine_zero])
    exact ⟨false, true, List.mem_map.2 ⟨a, mem_laneList W a, rfl⟩, hs0, hq1⟩
  · rename_i i
    have hh : levelLine (F.level 1) (F.level 2) s = levelLine (F.level 2) (F.level 3) q.2 := e2
    have hs1 : s = 1 := levelLine_inj h12 (by
      rw [levelLine_one];
      linarith [(levelLine_mem_Icc h23.le hq.2).1, (levelLine_mem_Icc h12.le hs).2])
    have hq0 : q.2 = 0 := levelLine_inj h23 (by rw [levelLine_zero, ← hh, hs1, levelLine_one])
    rw [hs1] at e1
    obtain rfl := h.coupon_eq (Ioo_subset_Icc_self (h.lane_one a)) (e1 ▸ (h.rect_mem hq.1).2 i)
    exact ⟨true, false, List.mem_map.2 ⟨a.2, List.mem_finRange _, rfl⟩, hs1, hq0⟩
  · have hh : levelLine (F.level 3) 1 s = levelLine (F.level 0) (F.level 1) q.2 := e2
    linarith [(levelLine_mem_Icc h3.le hs).1, (levelLine_mem_Icc h01.le hq.2).2]
  · rename_i j
    have hh : levelLine (F.level 3) 1 s = levelLine (F.level 2) (F.level 3) q.2 := e2
    have hs0 : s = 0 := levelLine_inj h3 (by
      rw [levelLine_zero];
      linarith [(levelLine_mem_Icc h23.le hq.2).2, (levelLine_mem_Icc h3.le hs).1])
    have hq1 : q.2 = 1 := levelLine_inj h23 (by rw [levelLine_one, ← hh, hs0, levelLine_zero])
    rw [hs0] at e1
    obtain rfl := h.coupon_eq (Ioo_subset_Icc_self (h.topLine_zero i)) (e1 ▸ (h.rect_mem hq.1).2 j)
    exact ⟨false, true, List.mem_singleton.2 rfl, hs0, hq1⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines of the drawing end on their rectangles in order, upright. -/
theorem IsGood.planar_attached (h : F.IsGood) (c : Fin (fusedGraph W t).coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => (F.planar t).curve b.1 (RibbonGraphB.level b.2) =
          (F.planar t).square c (x, RibbonGraphB.level top) ∧
        0 < outward top * (-outward b.2 *
          (deriv ((F.planar t).curve b.1) (RibbonGraphB.level b.2)).2))
        ((fusedGraph W t).legs c top) xs := by
  have h12 : F.level 1 < F.level 2 := h.level_strictMono (by decide)
  have h3 := (h.level_mem 3).2
  have hroot := strictMonoOn_of_deriv_pos_Icc h.contDiff_root h.deriv_root_pos
  have hcoup := fun i => strictMonoOn_of_deriv_pos_Icc (h.contDiff_coupon i) (h.deriv_coupon_pos i)
  have hpre : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ {y : ℝ}, y ∈ Ioo (g 0) (g 1) →
      ∃ x ∈ Ioo (0 : ℝ) 1, g x = y := fun {g} hg {y} hy =>
    intermediate_value_Ioo zero_le_one hg.continuous.continuousOn hy
  choose xr hxr hxre using fun a => hpre h.contDiff_root (h.lane_zero a)
  choose xl hxl hxle using fun a => hpre (h.contDiff_coupon (a : LaneIndex W).1) (h.lane_one a)
  choose xt hxt hxte using fun i => hpre (h.contDiff_coupon i) (h.topLine_zero i)
  change Fin 4 at c
  induction c using Fin.cases with
  | zero =>
    cases top
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, List.Forall₂.nil⟩
    · refine ⟨(laneList W).map xr, ?_, fun x hx => ?_, ?_⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
        refine (pairwise_laneList W).imp fun {a b} hab => ?_
        by_contra hle
        have := hroot.monotoneOn (Ioo_subset_Icc_self (hxr b)) (Ioo_subset_Icc_self (hxr a))
          (not_lt.1 hle)
        rw [hxre, hxre] at this
        linarith [h.lane_lt a b hab 0 (left_mem_Icc.2 zero_le_one)]
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        exact hxr a
      · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
          (List.forall₂_same.2 fun a _ => ⟨?_, ?_⟩))
        · rw [planar_curve, planar_square_zero]
          simp [laneCurve, RibbonGraphB.level, hxre, levelLine]
        · rw [planar_curve, Sum.elim_inl, deriv_laneCurve_snd h]
          simpa [outward, RibbonGraphB.level] using sub_pos.2 h12
  | succ i =>
    cases top
    · refine ⟨(List.finRange _).map fun j => xl ⟨i, j⟩, ?_, fun x hx => ?_, ?_⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
        refine (List.pairwise_lt_finRange _).imp fun {a b} hab => ?_
        by_contra hle
        have := (hcoup i).monotoneOn (Ioo_subset_Icc_self (hxl ⟨i, b⟩))
          (Ioo_subset_Icc_self (hxl ⟨i, a⟩)) (not_lt.1 hle)
        rw [hxle ⟨i, b⟩, hxle ⟨i, a⟩] at this
        linarith [h.lane_lt ⟨i, a⟩ ⟨i, b⟩ (Or.inr ⟨rfl, hab⟩) 1 (right_mem_Icc.2 zero_le_one)]
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        exact hxl _
      · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
          (List.forall₂_same.2 fun a _ => ⟨?_, ?_⟩))
        · have := hxle ⟨i, a⟩
          rw [planar_curve, planar_square_succ]
          simp [laneCurve, RibbonGraphB.level, levelLine, this]
        · rw [planar_curve, Sum.elim_inl, deriv_laneCurve_snd h]
          simpa [outward, RibbonGraphB.level] using sub_pos.2 h12
    · refine ⟨[xt i], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
        fun x hx => ?_, ?_⟩
      · rw [List.mem_singleton.1 hx]
        exact hxt i
      · refine List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil
        · rw [planar_curve, planar_square_succ]
          simp [topCurve, RibbonGraphB.level, levelLine, hxte]
        · rw [planar_curve, Sum.elim_inr, deriv_topCurve_snd h]
          simpa [outward, RibbonGraphB.level] using sub_pos.2 h3

/-- Data with these conditions are a drawing in the plane. -/
theorem IsGood.isGood_planar (h : F.IsGood) (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    (F.planar t).IsGood (fusedColouring W t φ f) (boundary FreeMonoidalCategory.unit)
      (boundary (topRow t)) := by
  have h01 : F.level 0 < F.level 1 := h.level_strictMono (by decide)
  have h12 : F.level 1 < F.level 2 := h.level_strictMono (by decide)
  have h23 : F.level 2 < F.level 3 := h.level_strictMono (by decide)
  have h0 := (h.level_mem 0).1
  have h3 := (h.level_mem 3).2
  have hlvl : ∀ a b : ℝ, ContDiff ℝ ∞ (levelLine a b) := fun a b =>
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hfree : ∀ i, (fusedGraph W t).IsFree (fusedEnum W (.inr i), true) := fun i =>
    (isFree_fusedGraph_iff W t _).2 ⟨i, rfl⟩
  refine
    { annular := fun _ => rfl
      contDiff := fun r => ?_
      regular := fun r s hs => ?_
      injective := fun r r' s hs s' hs' e => h.planar_injective r r' hs hs' e
      contDiff_across := fun c => ?_
      across_increases := fun c q hq => ?_
      high_pos := fun c => ?_
      square_mem := h.planar_squares.1
      square_injective := h.planar_squares.2
      avoids := fun r c s hs q hq e => h.planar_avoids r c hs hq e
      attached := h.planar_attached
      mem := fun r s hs hs' => ?_
      free := fun b hb => ?_
      covered := fun top a ha => ?_ }
  · obtain ⟨a | i, rfl⟩ := (fusedEnum W).surjective r <;> rw [planar_curve]
    · exact (h.contDiff_lane a).prodMk (hlvl _ _)
    · exact (h.contDiff_topLine i).prodMk (hlvl _ _)
  · obtain ⟨a | i, rfl⟩ := (fusedEnum W).surjective r <;> rw [planar_curve] <;> intro h0 <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h0
    · have := deriv_laneCurve_snd h a s
      rw [h0] at this
      linarith [show (0 : ℝ) = F.level 2 - F.level 1 from this]
    · have := deriv_topCurve_snd h i s
      rw [h0] at this
      linarith [show (0 : ℝ) = 1 - F.level 3 from this]
  · change Fin 4 at c
    induction c using Fin.cases with
    | zero => exact h.contDiff_root.comp contDiff_fst
    | succ i => exact (h.contDiff_coupon i).comp contDiff_fst
  · have key : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → 0 < deriv g q.1 →
        0 < fderiv ℝ (fun q : ℝ × ℝ => g q.1) q (1, 0) := fun {g} hg hpos => by
      rw [show (fun q : ℝ × ℝ => g q.1) = g ∘ Prod.fst from rfl,
        ((hg.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst).fderiv]
      simpa using hpos
    change Fin 4 at c
    induction c using Fin.cases with
    | zero => exact key h.contDiff_root (h.deriv_root_pos _ hq.1)
    | succ i => exact key (h.contDiff_coupon i) (h.deriv_coupon_pos i _ hq.1)
  · change Fin 4 at c
    induction c using Fin.cases with
    | zero => exact sub_pos.2 h01
    | succ i => exact sub_pos.2 h23
  · obtain ⟨a | i, rfl⟩ := (fusedEnum W).surjective r <;>
      rw [planar_curve]
    · obtain ⟨h4, h5⟩ := levelLine_mem_Icc h12.le hs
      exact ⟨h.lane_mem a s hs, ⟨show 0 < levelLine (F.level 1) (F.level 2) s by linarith,
        show levelLine (F.level 1) (F.level 2) s < 1 by linarith⟩⟩
    · obtain ⟨h4, h5⟩ := levelLine_mem_Icc h3.le hs
      refine ⟨h.topLine_mem i s hs, ⟨show 0 < levelLine (F.level 3) 1 s by linarith, ?_⟩⟩
      refine lt_of_le_of_ne h5 fun e => hs' true (hfree i) ?_
      exact (levelLine_inj h3 (e.trans (levelLine_one _ _).symm)).trans
        (by simp [RibbonGraphB.level])
  · obtain ⟨i, rfl⟩ := (isFree_fusedGraph_iff W t b).1 hb
    refine ⟨true, ((1 / 2, topPlace i), (1, 0), (t i).1, (t i).2),
      (mem_boundary_topRow_iff t).2 ⟨i, rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact congrArg (Sum.elim _ _) (Equiv.symm_apply_apply (fusedEnum W) (.inr i))
    · have hd : (fusedGraph W t).dir (fusedEnum W (.inr i)) = (t i).2 :=
        congrArg (Sum.elim _ _) (Equiv.symm_apply_apply (fusedEnum W) (.inr i))
      simp [upward, hd]
    · rw [planar_curve]
      simp [topCurve, RibbonGraphB.level, levelLine,
        (h.topLine_one i).self_of_nhdsWithin (right_mem_Icc.2 zero_le_one)]
    · filter_upwards [show ∀ᶠ s in 𝓝[Icc 0 1] (RibbonGraphB.level true),
        F.topLine i s = topPlace i from h.topLine_one i] with s hs
      rw [planar_curve]
      exact hs
  · cases top
    · simp [boundary, Boundary.empty] at ha
    · obtain ⟨i, rfl⟩ := (mem_boundary_topRow_iff t).1 ha
      refine ⟨(fusedEnum W (.inr i), true), hfree i, ?_⟩
      rw [planar_curve]
      simp [topCurve, RibbonGraphB.level, levelLine,
        (h.topLine_one i).self_of_nhdsWithin (right_mem_Icc.2 zero_le_one)]


end FusedData

end LatticeConjectures.Skein

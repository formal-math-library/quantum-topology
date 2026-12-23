/-
The classes of framed tangles of the elementary ribbon graphs without coupons.
-/
import Canon.Lemmas.Links2.Proofs.RibbonTangle.TangleClass
import Canon.Lemmas.FurtherNotions.CouponGraphs.Proofs.ReversedClasses
import Canon.Lemmas.FurtherNotions.RibbonMoves
import Canon.Lemmas.RibbonGraph.DeformationTangle
import Canon.Lemmas.RibbonGraph.EvalLaws.TwistClass
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Generators

/-!
# Elementary ribbon graphs as framed tangles

An expression in elementary ribbon graphs without coupons is drawn by a framed tangle.  Stacks are
composites, juxtapositions are tensor products, and crossings, full turns, cups and caps are the
framed tangles of these names.

## Main definitions and results

* `FurtherNotions.CouponGraphs.Reads T f`: the framed tangle drawn by the expression `T` has the
  class `f`.
* `FurtherNotions.CouponGraphs.Reads.comp`, `FurtherNotions.CouponGraphs.Reads.tensor`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB TangleB Published2.RibbonTangle
open Published2.Links.RibbonTangle

noncomputable section

universe v u

namespace FurtherNotions.CouponGraphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Diagrams

variable {A B E A' B' : Boundary C} {F : Diagram A B} {s t w z : List Bool}

/-- A ribbon diagram with a class of framed tangles has no coupons. -/
theorem coupons_eq_zero_of_isTangleClass {f : FramedHom s t} (h : IsTangleClass F f) :
    F.graph.coupons = 0 := by
  obtain ⟨a, c, T, -, h, -⟩ := h
  exact (Diagram.coupons_eq_zero_iff_figure F).2 (Set.image_eq_empty.1 h)

/-- A tangle whose components run against the ribbons of a diagram gives the class of the diagram,
run backwards. -/
theorem isTangleClass_of_isTangle (h0 : F.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)
    {f : FramedHom s t} {f' : FramedHom w z} {a c : ℕ} {S : FramedTangleB a c} (hS : F.IsTangle S)
    (hf' : f'.IsClassOf S) (h : IsReverse f f') : IsTangleClass F f :=
  (isTangleClass_iff h0 hA hB).2 ⟨a, c, _, h.symm.isClassOf hf',
    (reversed_reversed S).symm ▸ hS.isClassOf h0 hA hB⟩

/-- A ribbon diagram has one class of framed tangles between given words. -/
theorem isTangleClass_unique (hA : A.IsCentred) (hB : B.IsCentred) {f g : FramedHom s t}
    (hf : IsTangleClass F f) (hg : IsTangleClass F g) : f = g := by
  have h0 := coupons_eq_zero_of_isTangleClass hf
  obtain ⟨a, c, T, hT, hT'⟩ := (isTangleClass_iff h0 hA hB).1 hf
  have h := IsReverse.isClassOf (IsReverse.symm ((isTangleClass_iff h0 hA hB).1 hg)) hT'
  rw [reversed_reversed] at h
  exact hT.eq h

/-- Deformations keep the class of framed tangles. -/
theorem isTangleClass_of_isDeformableTo {F' : Diagram A B} (hA : A.IsCentred) (hB : B.IsCentred)
    (h : F.IsDeformableTo F') {f : FramedHom s t} (hf : IsTangleClass F f) :
    IsTangleClass F' f := by
  have h0 := coupons_eq_zero_of_isTangleClass hf
  have h0' := h.coupons_eq_zero_iff.1 h0
  refine (isTangleClass_iff h0' hA hB).2 ?_
  rw [← h.tangleClass_eq h0 h0' hA hB]
  exact (isTangleClass_iff h0 hA hB).1 hf

/-- **Stacks are composites.** -/
theorem isTangleClass_comp {G : Diagram B E} {H : Diagram A E} (hA : A.IsCentred)
    (hB : B.IsCentred) (hE : E.IsCentred) {f : FramedHom s t} {g : FramedHom t w}
    (hf : IsTangleClass F f) (hg : IsTangleClass G g) (hH : F.IsStack G H) :
    IsTangleClass H (FramedHom.comp f g) := by
  have h0 := coupons_eq_zero_of_isTangleClass hf
  have h0' := coupons_eq_zero_of_isTangleClass hg
  have h1 := hH.coupons_eq_zero h0 h0'
  exact (isTangleClass_iff h1 hA hE).2 (IsReverse.isComp ((isTangleClass_iff h0 hA hB).1 hf)
    ((isTangleClass_iff h0' hB hE).1 hg) (hH.isComp_tangleClass h0 h0' h1 hA hB hE))

/-- **Juxtapositions are tensor products.** -/
theorem isTangleClass_tensor {G : Diagram A' B'} {H : Diagram (A.tensor A') (B.tensor B')}
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred)
    {f : FramedHom s t} {g : FramedHom w z} (hf : IsTangleClass F f) (hg : IsTangleClass G g)
    (hH : F.IsTensor G H) : IsTangleClass H (FramedHom.tensor f g) := by
  have h0 := coupons_eq_zero_of_isTangleClass hf
  have h0' := coupons_eq_zero_of_isTangleClass hg
  have h1 := hH.coupons_eq_zero h0 h0'
  exact (isTangleClass_iff h1 (hA.tensor hA') (hB.tensor hB')).2 (IsReverse.isTensor
    ((isTangleClass_iff h0 hA hB).1 hf) ((isTangleClass_iff h0' hA' hB').1 hg)
    (hH.isTensor_tangleClass h0 h0' h1 hA hB hA' hB'))

end Diagrams

variable {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)} {s t w z : List Bool}

/-- The expression `T` is drawn by a ribbon graph that is a framed tangle of the class `f`. -/
def Reads (T : RibbonDiagramB C X Y) (f : FramedHom s t) : Prop :=
  ∃ E : Diagram (boundary X) (boundary Y), E.figure = T.figure ∧ IsTangleClass E f

theorem Reads.comp {T : RibbonDiagramB C X Y} {T' : RibbonDiagramB C Y Z} {f : FramedHom s t}
    {g : FramedHom t w} (h : Reads T f) (h' : Reads T' g) :
    Reads (T.comp T') (FramedHom.comp f g) := by
  obtain ⟨E, hE, hf⟩ := h
  obtain ⟨E', hE', hg⟩ := h'
  obtain ⟨H, hH⟩ := E.exists_isStack E'
  refine ⟨H, Prod.ext ?_ ?_, isTangleClass_comp (isCentred_boundary X) (isCentred_boundary Y)
    (isCentred_boundary Z) hf hg hH⟩
  · rw [hH.1, hE, hE']
    rfl
  · rw [hH.2, hE, hE']
    rfl

theorem Reads.tensor {T : RibbonDiagramB C X Y} {T' : RibbonDiagramB C X' Y'} {f : FramedHom s t}
    {g : FramedHom w z} (h : Reads T f) (h' : Reads T' g) :
    Reads (T.tensor T') (FramedHom.tensor f g) := by
  obtain ⟨E, hE, hf⟩ := h
  obtain ⟨E', hE', hg⟩ := h'
  obtain ⟨H, hH⟩ := E.exists_isTensor E'
  refine ⟨H, ?_, isTangleClass_tensor (isCentred_boundary X) (isCentred_boundary Y)
    (isCentred_boundary X') (isCentred_boundary Y') hf hg hH⟩
  refine (show H.figure = _ from hH).trans ?_
  rw [hE, hE']
  rfl

/-! ### Elementary ribbon graphs -/

/-- An expression whose drawing has a tangle that runs against its ribbons. -/
theorem reads_of_isTangle {T : RibbonDiagramB C X Y} {E : Diagram (boundary X) (boundary Y)}
    (hE : E.figure = T.figure) (h0 : E.graph.coupons = 0) {f : FramedHom s t} {f' : FramedHom w z}
    {a c : ℕ} {S : FramedTangleB a c} (hS : E.IsTangle S) (hf' : f'.IsClassOf S)
    (h : IsReverse f f') : Reads T f :=
  ⟨E, hE, isTangleClass_of_isTangle h0 (isCentred_boundary X) (isCentred_boundary Y) hS hf' h⟩

/-- Rebracketings are vertical strands. -/
theorem reads_struct (r : X ⟶ Y) (hs : (ends X).map (fun a => !a.2) = s) :
    Reads (.struct r : RibbonDiagramB C X Y) (FramedHom.strands s) := by
  subst hs
  obtain ⟨E, hE⟩ := isDrawn_struct (C := C) r
  obtain ⟨h0, n, c, S, hS, hcl⟩ := isClassOf_strands_struct hE
  refine reads_of_isTangle hE h0 hS hcl ?_
  have h := isReverse_strands ((ends X).map fun a => !a.2)
  rwa [List.map_map, show not ∘ (fun a : C × Bool => !a.2) = Prod.snd from
    funext fun a => Bool.not_not a.2, ← signs_boundary] at h

theorem reads_cup (V : C) : Reads (.cup V : RibbonDiagramB C _ _) (FramedHom.cup false) := by
  obtain ⟨E, hE⟩ := isDrawn_cup V
  obtain ⟨S, hS, hcl⟩ := isTangle_cup hE
  refine reads_of_isTangle hE ?_ hS hcl (isReverse_cup false)
  rw [Diagram.coupons_eq_zero_iff_figure, hE]
  simp [figure, Boundary.arcsFigure, arcFigure, point]

theorem reads_cap (V : C) : Reads (.cap V : RibbonDiagramB C _ _) (FramedHom.cap false) := by
  obtain ⟨E, hE⟩ := isDrawn_cap V
  obtain ⟨S, hS, hcl⟩ := isTangle_cap hE
  refine reads_of_isTangle hE ?_ hS hcl (isReverse_cap false)
  rw [Diagram.coupons_eq_zero_iff_figure, hE]
  simp [figure, Boundary.arcsFigure, arcFigure, point]

theorem reads_twist (V : C) : Reads (.twist (.of (V, true)) : RibbonDiagramB C _ _)
    (FramedHom.stacking.real (RibbonCat.twistPt false).hom) := by
  obtain ⟨E, hE⟩ := isDrawn_twist (FreeMonoidalCategory.of (V, true))
  have h0 : E.graph.coupons = 0 := by
    rw [Diagram.coupons_eq_zero_iff_figure, hE]
    exact Boundary.tubeFigure_snd _ _
  have hA := isCentred_boundary (FreeMonoidalCategory.of (V, true))
  have hS := E.isTangle_tangle h0 hA hA
  have hcl := hS.isClassOf_twistApp FramedHom.stacking rfl hE
  rw [RibbonCat.twistApp_pt] at hcl
  exact reads_of_isTangle hE h0 hS hcl (isReverse_twist false)

theorem reads_crossing (V W : C) (s t : Bool) :
    Reads (.crossing (.of (V, !s)) (.of (W, !t)) : RibbonDiagramB C _ _)
      (FramedHom.crossing true s t) := by
  obtain ⟨E, hE⟩ := isDrawn_crossing (FreeMonoidalCategory.of (V, !s))
    (FreeMonoidalCategory.of (W, !t))
  have h0 : E.graph.coupons = 0 := Diagram.coupons_eq_zero_of_figure_eq_braidFigure hE
  have hA := isCentred_boundary
    ((FreeMonoidalCategory.of (V, !s)).tensor (FreeMonoidalCategory.of (W, !t)))
  have hB := isCentred_boundary
    ((FreeMonoidalCategory.of (W, !t)).tensor (FreeMonoidalCategory.of (V, !s)))
  have hcl := Diagram.isClassOf_crossing_of_figure_eq_braidFigure (E := E) rfl rfl hE h0 hA hB
  refine ⟨E, hE, (isTangleClass_iff h0 hA hB).2 ⟨_, _, _,
    (isReverse_crossing true s t).symm.isClassOf (FramedHom.isClassOf_mk _ _), ?_⟩⟩
  rw [reversed_reversed]
  exact hcl

/-- The class of framed tangles of an expression depends on its isotopy class only. -/
theorem Reads.of_isotopicB {T T' : RibbonDiagramB C X Y} (hT : IsotopicB T T') {f : FramedHom s t}
    (h : Reads T f) : Reads T' f := by
  obtain ⟨E, hE, hf⟩ := h
  obtain ⟨E', hE'⟩ := isDrawn T'
  exact ⟨E', hE', isTangleClass_of_isDeformableTo (isCentred_boundary X) (isCentred_boundary Y)
    ((RibbonPresentation.isotopicB_iff_isDeformableTo hE hE').1 hT) hf⟩

/-- An expression has one class of framed tangles between given words. -/
theorem Reads.eq {T : RibbonDiagramB C X Y} {f g : FramedHom s t} (hf : Reads T f)
    (hg : Reads T g) : f = g := by
  obtain ⟨E, hE, hf⟩ := hf
  obtain ⟨E', hE', hg⟩ := hg
  exact isTangleClass_unique (isCentred_boundary X) (isCentred_boundary Y) hf
    (isTangleClass_of_isDeformableTo (isCentred_boundary X) (isCentred_boundary Y)
      (Diagram.isDeformableTo_of_figure_eq (hE'.trans hE.symm)) hg)

theorem reads_crossingInv (V W : C) (s t : Bool) :
    Reads (.crossingInv (.of (V, !s)) (.of (W, !t)) : RibbonDiagramB C _ _)
      (FramedHom.crossing false t s) := by
  obtain ⟨E, hE⟩ := isDrawn (.crossingInv (.of (V, !s)) (.of (W, !t)) : RibbonDiagramB C _ _)
  have h0 : E.graph.coupons = 0 := by
    rw [Diagram.coupons_eq_zero_iff_figure, hE]
    exact Set.union_empty_iff.2 ⟨Boundary.tubeFigure_snd _ _, Boundary.tubeFigure_snd _ _⟩
  obtain ⟨a, c, T, hT⟩ := exists_isTangleOf E h0 (isCentred_boundary _) (isCentred_boundary _)
  have hT' : T.HasEnds [t, s] [s, t] := by
    constructor
    · rw [botWord_eq h0 (isCentred_boundary _) (isCentred_boundary _) hT, signs_boundary]
      simp [ends]
    · rw [topWord_eq h0 (isCentred_boundary _) (isCentred_boundary _) hT, signs_boundary]
      simp [ends]
  have h : Reads (.crossingInv (.of (V, !s)) (.of (W, !t)) : RibbonDiagramB C _ _)
      (FramedHom.mk T hT') := ⟨E, hE, a, c, T, FramedHom.isClassOf_mk _ _, hT⟩
  have h1 := (Reads.comp (reads_crossing V W s t) h).of_isotopicB (.crossing_crossingInv _ _)
  have h2 := (reads_struct (𝟙 ((FreeMonoidalCategory.of (V, !s)).tensor (.of (W, !t))))
    (s := [s, t]) (by simp [ends])).of_isotopicB (.struct_id _)
  have e : FramedHom.comp (FramedHom.crossing true s t) (FramedHom.mk T hT') =
      FramedHom.strands [s, t] := h1.eq h2
  have e' : FramedHom.comp (FramedHom.crossing false t s) (FramedHom.crossing true s t) =
      FramedHom.strands [t, s] := FramedHom.stacking.crossing_inv false t s
  have key : FramedHom.mk T hT' = FramedHom.crossing false t s := by
    rw [← FramedHom.strands_comp (FramedHom.mk T hT'), ← e', FramedHom.comp_assoc, e,
      FramedHom.comp_strands]
  exact key ▸ h

end FurtherNotions.CouponGraphs

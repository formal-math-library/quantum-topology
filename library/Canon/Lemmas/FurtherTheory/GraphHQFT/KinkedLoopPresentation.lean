/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkedLoopSlots
import Canon.Lemmas.FurtherTheory.GraphHQFT.LoopPresentation

/-!
# The surgery presentation of the loop with a kink

The loop with a kink, over a loop in the target, is drawn in the sphere with one crossing on two
strands.  This is a presentation with a crossing at which the degrees are not neutral.

## Main definitions

* `FurtherTheory.GraphHQFT.kinkedLoop.plainPresentation`
-/

open Set Braid DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval Real

universe v' w'

noncomputable section

namespace FurtherTheory.GraphHQFT.kinkedLoop

variable (e : Bool) {G : Type w'} [Group G]

/-- A crossing leads from the labels above the coupon back to those below it. -/
theorem wordRow_word {ι : Type} {d : ι → G} {i : ι} {g : G} (h : d i = g) :
    wordRow d (word e) [(bif e then g⁻¹ else g, i), (bif e then g⁻¹ else 1, i)] =
      [(1, i), (bif e then g⁻¹ else 1, i)] := by
  subst h
  cases e <;> simp [wordRow, crossRow, strandDegree]

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element of the upper leg of the coupon. -/
def legElem : G :=
  bif e then (φ (FundamentalGroup.Concat.mk p))⁻¹ else φ (FundamentalGroup.Concat.mk p)

/-- The element of the strand that passes the coupon. -/
def passElem : G :=
  bif e then (φ (FundamentalGroup.Concat.mk p))⁻¹ else 1

/-- The tracks of the coupon and of the arc, from the base point. -/
abbrev tracks : (xGraph e p).toGGraph.TrackSystem :=
  fun s => ⟨point e p, track e p s⟩

theorem isLoop :
    (xGraph e p).IsLoop φ (track e p) fun top => bif top then legElem e p φ else 1 where
  isUpright := isUpright e
  eq_arc _ _ := Subsingleton.elim (α := Fin 1) _ _
  length_legs _ top := by cases top <;> rfl
  elem_eq c top i := by
    cases top
    exacts [elem_track_false e p φ c i, elem_track_true e p φ c i]

theorem labels_eq {l : ℕ} (top : Bool) (c : Fin (xGraph e p).graph.coupons) :
    GGraph.plainLabels φ (tracks e p) (l := l) top (.inl c) =
      [(bif top then legElem e p φ else 1, .inl (0 : Fin 1))] :=
  (isLoop e p φ).labels_eq (0 : Fin 1) c top

/-- The page: the coupon, and the strand that passes it. -/
def page {l : ℕ} :
    List (Fin (xGraph e p).graph.coupons ⊕ (G × (Fin (xGraph e p).graph.arcs ⊕ Fin l))) :=
  [.inl (0 : Fin 1), .inr (passElem e p φ, .inl (0 : Fin 1))]

theorem pageLabels_eq {l : ℕ} (top : Bool) :
    pageLabels (fun c => GGraph.plainLabels φ (tracks e p) (l := l) top (.inl c)) (page e p φ) =
      [(bif top then legElem e p φ else 1, .inl (0 : Fin 1)), (passElem e p φ, .inl (0 : Fin 1))] :=
  congrArg (· ++ [_]) (labels_eq e p φ top (0 : Fin 1))

theorem firstSlot_eq {l : ℕ}
    (f : Fin (xGraph e p).graph.coupons → List (G × (Fin (xGraph e p).graph.arcs ⊕ Fin l)))
    (c : Fin (xGraph e p).graph.coupons) : firstSlot f (page e p φ) c = 0 := by
  rw [show c = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) c 0]
  exact firstSlot_cons_self _

/-- The labels of the two slots. -/
def label {l : ℕ} : Fin 2 → G × (Fin (xGraph e p).graph.arcs ⊕ Fin l) :=
  ![(1, .inl (0 : Fin 1)), (passElem e p φ, .inl (0 : Fin 1))]

theorem strandDegree_label {l : ℕ} (i : Fin 2) :
    strandDegree (fun _ => φ (.mk p)) (label e p φ (l := l) i) = φ (.mk p) := by
  rw [strandDegree]
  fin_cases i <;> cases e <;> simp [label, passElem]

/-- The loop with a kink is drawn with one crossing on two strands. -/
def plainPresentation : PlainPresentation φ (xGraph e p).toGGraph where
  isUpright := isUpright e
  components := 0
  link := spaceEmptyLink
  tube := sphereTube
  surgery := sphereSurgery
  isSurgeryMap := isSurgeryMap_sphereSurgery
  map := (xGraph e p).rep
  viewed := (xGraph e p).map
  homotopy := .refl _
  viewed_high q hq h := view_of_high e p hq h
  slots := 2
  word := word e
  tracks := tracks e p
  page := page e p φ
  page_perm := .refl _
  degree _ := φ (FundamentalGroup.Concat.mk p)
  degree_arc r := (degree_track e p φ r).symm
  label := label e p φ
  row_eq := pageLabels_eq e p φ false
  wordRow_eq := (congrArg (wordRow _ (word e)) (pageLabels_eq e p φ true)).trans
    ((wordRow_word e rfl).trans rfl)
  componentSlot c := c.elim0
  label_componentSlot c := c.elim0
  link_eq c := c.elim0
  framing_eq c := c.elim0
  slot _ := 0
  turns _ := 2
  slot_eq c i := (congrArg₂ (· + ·) (firstSlot_eq e p φ _ c) (Nat.lt_one_iff.1 i.isLt)).symm
  slot_end c i := ((isLaidOut e).slot_end c i).trans
    (congrArg (· + _) (firstSlot_eq e p φ _ c).symm)
  turns_pos _ := two_pos
  slot_ne := (isLaidOut e).slot_ne
  cover i := .inl ⟨(0 : Fin 1), i, i.isLt, by
    rw [strandPerm_word]
    fin_cases i <;> simp⟩
  coupon_eq c q _ := by
    rw [firstSlot_eq]
    rfl
  arc_eq r q _ := rfl
  meridian i := by
    obtain ⟨q, hq, h⟩ := exists_path_slotLoop e p i
    refine ⟨q, fun s => ⟨slotLoop_notMem e i s, h s⟩, ?_⟩
    exact (congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) (Quotient.sound hq)).trans
      (strandDegree_label e p φ i).symm
  track_eq c := by
    have hx : view e p ⟨base, base_notMem e⟩ = x := view_of_high e p dropPoint_zero _
    refine ⟨((drop e c).map (view e p).continuous).cast hx.symm rfl, fun s => ?_, ?_⟩
    · rw [firstSlot_eq]
      exact ⟨dropPoint_notMem e s, rfl⟩
    · have key : ∀ {y : X} (γ : Path x y), Path.Homotopic.Quotient.mk γ =
          .mk (γ.trans (Path.refl y).symm) := fun γ => by
        rw [Path.refl_symm]
        exact (Path.Homotopic.Quotient.trans_refl (.mk γ)).symm
      exact key _

end FurtherTheory.GraphHQFT.kinkedLoop

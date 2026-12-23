/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantColouring
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.LoopView
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reverse
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Strands

/-!
# The drawing of a loop that runs up

The round loop through one coupon, with its arc run from the upper edge of the coupon to the lower
one.  In the sphere, with the constant map, it is drawn on one strand, which runs up.

## Main definitions

* `FurtherTheory.GraphHQFT.risingPresentation`: the surgery presentation.
* `FurtherTheory.GraphHQFT.risingDrawing`: its drawing.
-/

open DefectTQFT Set FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The round loop through one coupon, whose arc runs up. -/
def risingLoop : RibbonGraph sphereBare.toCobordism :=
  roundLoop.reverse

theorem legs_risingLoop (c : Fin risingLoop.coupons) (top : Bool) :
    risingLoop.legs c top = [((0 : Fin 1), top)] := by
  rw [Subsingleton.elim (α := Fin 1) c 0]
  cases top <;> rfl

/-- The arc of the round loop is drawn on one strand. -/
theorem arc_roundLoop (r : Fin roundLoop.arcs) (q : ℝ × ℝ × ℝ) : RibbonGraph.arc roundLoop r q =
    spaceSphere (drawnArc ([] : List (Fin (1 - 1) × Bool)) (0 : Fin 1) 1 q) := by
  rw [Subsingleton.elim (α := Fin 1) r 0]
  change turnBox _ _ _ _ q = _
  rw [turnBox_eq]
  refine congrArg spaceSphere ?_
  have hv : ∀ θ, drawnPoint ([] : List (Fin (1 - 1) × Bool)) (0 : Fin 1) θ = 0 := fun θ => by
    simp [drawnPoint, Braid.strand, Fin.val_eq_zero]
  simp only [drawnArc, spacePoint, hv, drawnAngle, Braid.ClosedBraid.pagePos]
  congr 1
  · refine Prod.ext ?_ ?_ <;> simp
    ring
  · simp
    ring

theorem risingLoop_low (e) (q) (hq : q ∈ box) : ∃ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 ∧
    risingLoop.thick e q = spaceSphere p := by
  have h : q.2.2 / 8 < 1 := by linarith [hq.2.2.2]
  rcases e with r | c
  exacts [⟨_, h, rfl⟩, ⟨_, h, rfl⟩]

/-- The points above the loop are off it. -/
theorem cyl_notMem_risingLoop {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    spaceSphere (Braid.ClosedBraid.cyl (1, h) θ) ∈ risingLoop.supportᶜ :=
  roundLoop.support_reverse.symm ▸ roundLoop.above_notMem hh θ

theorem one_le_cyl_two : 1 ≤ Braid.ClosedBraid.cyl (1, 1) 0 2 := by
  simp [Braid.ClosedBraid.cyl]

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The sphere with this graph and the constant map. -/
def risingGraph : GGraph X x :=
  constantGraph (Γ := risingLoop) risingLoop_low one_le_cyl_two x
    ⟨_, roundLoop.support_reverse.symm ▸ roundLoop.cyl_mem_support 0⟩

/-- **It is presented by the empty link.** -/
def risingPresentation : SurgeryPresentation (risingGraph x) :=
  constantPresentation ..

/-- The coupon. -/
def risingC : Fin (risingGraph x).graph.coupons :=
  (0 : Fin 1)

/-- The arc. -/
def risingR : Fin (risingGraph x).graph.arcs :=
  (0 : Fin 1)

theorem eq_risingC (c : Fin (risingGraph x).graph.coupons) : c = risingC x :=
  Subsingleton.elim (α := Fin 1) _ _

theorem legs_risingGraph (c : Fin (risingGraph x).graph.coupons) (top : Bool) :
    (risingGraph x).graph.legs c top = [(risingR x, top)] :=
  legs_risingLoop c top

/-- No arc turns. -/
theorem isEmpty_turn : IsEmpty (risingGraph x).graph.Turn := by
  refine ⟨fun a => ?_⟩
  obtain ⟨c, hc⟩ := a.2 !a.1.2
  rw [legs_risingGraph, List.mem_singleton] at hc
  exact Bool.not_ne_self _ (congrArg Prod.snd hc)

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
  (t : (risingGraph x).TrackSystem) {l : ℕ}

/-- The strand runs up. -/
theorem labels_risingGraph (turn) (top : Bool) (c) : GGraph.labels φ t turn (l := l) top
    (.inl (.inl c)) = [(1, .inl (risingR x), false)] := by
  have h : ∀ p q (β : (risingGraph x).Detour p q), GGraph.elem φ β = 1 := fun p q β =>
    elem_constantGraph (Γ := risingLoop) _ _ x _ φ β
  simp only [GGraph.labels, h]
  rw [eq_risingC x c]
  cases top <;> rfl

/-- The drawn box over the only slot of a page. -/
theorem drawnBox_single {κ : Type*} [DecidableEq κ] (w : Bool → κ → ℕ) (c : κ)
    (hw : ∀ top, w top c = 1) (q : ℝ × ℝ × ℝ) : Supplements.drawnBox [some c] c 1 w q =
      Braid.ClosedBraid.cyl (11 / 8 - 3 / 4 * q.1, q.2.2 / 8)
        (Real.pi / 4 - Real.pi / 2 * q.2.1) := by
  have h : ∀ top s, Supplements.boxEdge (w top) [some c] c s = s * (3 / 4) - 3 / 8 := by
    intro top s
    rw [Supplements.boxEdge, hw]
    simp [Supplements.slotsBefore, Supplements.leftBoxes]
  first
    | rw [Supplements.drawnBox, h, h, AffineMap.lineMap_same_apply, spacePoint,
        Braid.ClosedBraid.pagePos]
    | (change spacePoint 1 (((AffineMap.lineMap (k := ℝ)
          (Supplements.boxEdge (w false) [some c] c q.1)
          (Supplements.boxEdge (w true) [some c] c q.1) _ : ℝ) : ℂ) - _ * _) _ = _
       rw [h, h, AffineMap.lineMap_same_apply, spacePoint, Braid.ClosedBraid.pagePos])
  congr 1
  · refine Prod.ext ?_ ?_ <;> simp
    ring
  · ring

/-- The drawn coupon. -/
theorem drawnBox_risingC (q : ℝ × ℝ × ℝ) : Supplements.drawnBox
    ([some (.inl (.inl (risingC x)))] : List (Option ((risingGraph x).Box l)))
    (.inl (.inl (risingC x))) 1 (Supplements.boxWidth (risingGraph x)) q =
      Braid.ClosedBraid.cyl (11 / 8 - 3 / 4 * q.1, q.2.2 / 8)
        (Real.pi / 4 - Real.pi / 2 * q.2.1) :=
  drawnBox_single _ _ (fun top => by cases top <;> rfl) q

theorem pageBox_risingC (turn) (q : ℝ × ℝ × ℝ) : pageBox [.inl (.inl (.inl (risingC x)))]
    (.inl (.inl (risingC x))) 1 (GGraph.labels φ t turn (l := l)) q =
      Braid.ClosedBraid.cyl (11 / 8 - 3 / 4 * q.1, q.2.2 / 8)
        (Real.pi / 4 - Real.pi / 2 * q.2.1) := by
  exact drawnBox_single (fun top a => (GGraph.labels φ t turn (l := l) top a).length)
    (.inl (.inl (risingC x)))
    (fun top => congrArg List.length (labels_risingGraph x φ t turn top (risingC x))) q

/-- The coupon is the only box on the page. -/
theorem existsUnique_risingBox (c : (risingGraph x).Box (risingPresentation x).components) :
    ∃! i : ℕ, [some (.inl (.inl (risingC x)))][i]? = some (some c) := by
  rcases c with (c | a) | i
  · rw [eq_risingC x c]
    refine ⟨0, rfl, fun k hk => ?_⟩
    rcases k with _ | k
    · rfl
    · simp at hk
  · exact ((isEmpty_turn x).false a).elim
  · exact i.elim0

/-- **The drawing**: one strand, which runs up through the coupon. -/
def risingDrawing : (risingPresentation x).Drawing φ where
  slots := 1
  word := []
  tracks e := ⟨_, ((risingGraph x).exists_track e).choose_spec.some⟩
  turn a := ((isEmpty_turn x).false a).elim
  page := [.inl (.inl (.inl (risingC x)))]
  boxes := [some (.inl (.inl (risingC x)))]
  page_eq := rfl
  existsUnique_boxes := existsUnique_risingBox x
  sum_width := by
    intro top
    cases top <;> rfl
  coupon_eq := by
    rintro (c | i) q -
    · rw [eq_risingC x c]
      refine Eq.trans ?_ (congrArg spaceSphere (drawnBox_risingC x q).symm)
      exact turnBox_eq ..
    · exact i.elim0
  exists_standsIn := open Supplements in
    DiagramPicture.exists_standsIn (existsUnique_risingBox x)
      fun top => by cases top <;> rfl
  arc_eq := by
    rintro (r | i) _ _ h -
    · obtain ⟨c, k, hc, -⟩ := open Supplements in DiagramPicture.exists_leg_of_standsIn h
      have hc := List.mem_of_getElem? hc
      rw [legs_risingGraph, List.mem_singleton] at hc
      exact absurd (congrArg Prod.snd hc) (by simp)
    · exact i.elim0
  arc_eq_up := by
    rintro (r | c) i j - -
    · refine ⟨1, Subsingleton.elim _ _, fun q _ => (arc_roundLoop r _).trans
        (congrArg spaceSphere ?_)⟩
      rw [Subsingleton.elim i 0]
      refine congrArg (drawnArc _ _ _) ?_
      first
        | (simp [subBox, sub_eq_add_neg]; done)
        | (open Supplements in simp [subBox, sub_eq_add_neg])
    · exact c.elim0
  turn_eq a := ((isEmpty_turn x).false a).elim
  linkTrack i := i.elim0
  strand_mem i := by
    rw [Subsingleton.elim i 0]
    refine roundLoop.support_reverse.ge ?_
    convert roundLoop.cyl_mem_support (Real.pi / 2)
    simp only [spacePoint, Braid.ClosedBraid.pagePos]
    simp
    rfl
  link_eq c := c.elim0
  label _ := (1, .inl (risingR x), false)
  row_eq := by
    simp [pageLabels, labels_risingGraph]
  wordRow_eq := by
    simp [pageLabels, labels_risingGraph, wordRow]
  meridian i := by
    refine ⟨.refl x, fun s => ⟨?_, rfl⟩, ?_⟩
    · rw [Subsingleton.elim i 0]
      exact fun h => roundLoop.slotLoop_notMem s (roundLoop.support_reverse.le h)
    · have hd : ∀ r t u, (risingPresentation x).degree φ t u (.inl r) = 1 := fun r t u =>
        elem_constantGraph (Γ := risingLoop) _ _ x _ φ _
      rw [mk_refl_eq_one]
      simp [strandDegree, signedDegree, hd]
  linkTrack_eq i := i.elim0
  track_eq c := by
    rw [eq_risingC x c]
    try simp only [drawnBox_risingC]
    refine ⟨(.refl x : Path x x), fun s => ⟨?_, rfl⟩, ?_⟩
    · have h : Braid.ClosedBraid.cyl (11 / 8 - 3 / 4 * (1 / 2), (8 - 7 * s) / 8)
          (Real.pi / 4 - Real.pi / 2 * (1 / 2)) =
            Braid.ClosedBraid.cyl (1, 1 - 7 / 8 * s) 0 := by
        congr 1
        · refine Prod.ext ?_ ?_ <;> simp <;> ring
        · ring
      have h' := cyl_notMem_risingLoop (h := 1 - 7 / 8 * s) (by linarith [s.2.2]) 0
      rw [← h] at h'
      first
        | exact h'
        | exact (congrArg (fun p => spaceSphere p ∈ risingLoop.supportᶜ)
            (drawnBox_risingC x (l := 0) (1 / 2, 1 / 2, 8 - 7 * (s : ℝ)))).mpr h'
    · obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
        ((risingGraph x).exists_track (.inr (risingC x))).choose_spec.some
      rw [← hγ]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
      refine Eq.trans ?_ (Path.trans_apply _ _ s).symm
      split_ifs <;> rfl

end FurtherTheory.GraphHQFT

end

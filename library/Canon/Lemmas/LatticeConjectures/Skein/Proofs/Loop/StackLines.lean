/-
The moved loop and a state between the boxes of the vertices, as lanes of the bands.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedPieces
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackOuter
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackTop

/-!
# The lines between the boxes of the vertices

Between the tops of the boxes of the vertices the moved loop consists of one lane for every chord
that it leaves over an edge, and a state of the middle lines of the edges. Each lane has an edge,
a distance from the middle, a colour and a direction along the edge, and its two ends are points
of the tops of the boxes.

## Main definitions

* `LatticeConjectures.Skein.LineIndex`: the lines between the boxes.
* `LatticeConjectures.Skein.ThickGraph.lineEdge`, `LatticeConjectures.Skein.ThickGraph.lineU`,
  `LatticeConjectures.Skein.ThickGraph.lineDir`: their edges, places and directions.

## Main results

* `LatticeConjectures.Skein.ThickGraph.injective_lineU`: the lines are apart.
* `LatticeConjectures.Skein.ThickGraph.iSup_laneLayer`: the lanes over the edges are the lines.
* `LatticeConjectures.Skein.ThickGraph.mem_boundary_topRow_iff_line`: the top row consists of the
  ends of the lines.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
  Real
open LatticeConjectures.Modular (isExit pointCurve)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

open ThickGraph (loopLength loopPoint)

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*}

/-- The lines between the boxes of the vertices: the chords that are left over an edge and the
edges. -/
abbrev LineIndex (L : PlaquetteCurves Γ P) (p : P) : Type _ :=
  {k : Fin (loopLength L p) // (L.chord (loopPoint L p (k : ℤ))).2.1 = false} ⊕ E

namespace ThickGraph

variable (G : ThickGraph Γ) (L : PlaquetteCurves Γ P) (p : P)

/-- The edge of a line. -/
def lineEdge : LineIndex L p → E :=
  Sum.elim (fun k => Γ.edge (L.chord (loopPoint L p (k.1 : ℤ))).1) id

/-- The distance of a line from the middle of its edge, to the left. -/
def lineU : LineIndex L p → ℝ :=
  Sum.elim (fun k => G.laneU L (L.chord (loopPoint L p (k.1 : ℤ)))) fun _ => 0

/-- The direction of a line along its edge: that of the loop is `dir` away from the vertex that
it leaves. -/
def lineDir (dir : Bool) (up : E → Bool) : LineIndex L p → Bool :=
  Sum.elim (fun k => dir == decide (G.tail (Γ.edge (L.chord (loopPoint L p (k.1 : ℤ))).1) =
    (L.chord (loopPoint L p (k.1 : ℤ))).1)) up

variable {G L p}

/-- A dart is at the tail of its edge when it is not at the head. -/
theorem decide_tail_eq (d : D) : decide (G.tail (Γ.edge d) = d) = !G.isHead d := by
  simp [isHead, eq_comm]

/-- The other end of the edge of a dart. -/
theorem endDart_not_isHead (d : D) : G.endDart (Γ.edge d) (!G.isHead d) = Γ.flip d := by
  have h := G.endDart_isHead d
  cases hb : G.isHead d <;> rw [hb] at h <;>
    simp only [endDart, cond_false, cond_true, Bool.not_false, Bool.not_true] at h ⊢
  · rw [h]
  · nth_rewrite 2 [← h]
    rw [Γ.flip_flip]

/-- The other dart of an edge is at its other end. -/
theorem isHead_flip (d : D) : G.isHead (Γ.flip d) = !G.isHead d := by
  rw [← endDart_not_isHead (G := G) d, G.isHead_endDart]

/-- The place of an end of a lane is the slot of the point there. -/
theorem laneEndPlace_laneU (q : Γ.SidePoint L.mid L.corner) :
    G.laneEndPlace (Γ.edge q.1) (G.laneU L q) (G.isHead q.1) = G.legSlot L q := by
  rw [laneEndPlace, G.endDart_isHead]
  by_cases ht : G.tail (Γ.edge q.1) = q.1
  · have : G.isHead q.1 = false := by simp [isHead, ht]
    simp only [this, outward, laneU, bandFactor, if_pos ht, Bool.false_eq_true, if_false]
    ring
  · have : G.isHead q.1 = true := by simpa [isHead] using fun h => ht h.symm
    simp only [this, outward, laneU, bandFactor, if_neg ht, if_true]
    ring

/-- The two ends of the lane that leaves a chord: the end of the chord and the start of the next
one. -/
theorem lane_ends (k : ℤ) (hk : (L.chord (loopPoint L p k)).2.1 = false) :
    let y := L.chord (loopPoint L p k)
    let z := loopPoint L p (k + 1)
    Γ.edge z.1 = Γ.edge y.1 ∧ G.laneU L z = G.laneU L y ∧ G.isHead z.1 = !G.isHead y.1 ∧
      z.2.1 = false ∧ z = joinPoint y := by
  intro y z
  have hz : z = joinPoint y := (joinPoint_chord_loopPoint p k).symm
  obtain ⟨h₁, h₂, -⟩ := joinPoint_mid hk
  refine ⟨by rw [hz, h₁]; exact Γ.edge_flip_apply _, by rw [hz]; exact laneU_joinPoint hk,
    by rw [hz, h₁, isHead_flip], by rw [hz, h₂], hz⟩

/-- The lines are apart. -/
theorem injective_lineU : Injective fun i : LineIndex L p => (lineEdge L p i, G.lineU L p i) := by
  have hpos : ∀ k : {k : Fin (loopLength L p) // (L.chord (loopPoint L p (k : ℤ))).2.1 = false},
      G.laneU L (L.chord (loopPoint L p (k.1 : ℤ))) ≠ 0 := fun k => by
    linarith [(laneU_mem_Ioo (G := G) k.2).1]
  rintro (k | e) (k' | e') h <;>
    simp only [lineEdge, lineU, Sum.elim_inl, Sum.elim_inr, id_eq, Prod.mk.injEq] at h
  · obtain ⟨he, hu⟩ := h
    set y := L.chord (loopPoint L p (k.1 : ℤ)) with hy
    set y' := L.chord (loopPoint L p (k'.1 : ℤ)) with hy'
    rcases (Γ.edge_eq_iff y.1 y'.1).1 he with hd | hd
    · have := laneU_inj k.2 k'.2 hd hu
      exact congrArg Sum.inl (Subtype.ext (loopPoint_fin_injective p
        ((L.chord_chord _).symm.trans ((congrArg L.chord this).trans (L.chord_chord _)))))
    · exfalso
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := lane_ends (G := G) (L := L) (p := p) _ k'.2
      rw [← hy'] at h₂ h₅
      have hz : y = loopPoint L p ((k'.1 : ℤ) + 1) := by
        refine laneU_inj (G := G) k.2 h₄ ?_ (hu.trans h₂.symm)
        rw [h₅, (joinPoint_mid k'.2).1, hd]
        simp [Γ.flip_flip]
      have := isExit_chord_loopPoint (L := L) p (k.1 : ℤ)
      rw [← hy, hz, isExit_loopPoint] at this
      exact Bool.false_ne_true this
  · exact absurd h.2 (hpos k)
  · exact absurd h.2.symm (hpos k')
  · exact congrArg Sum.inr h.1

variable {C : Type w} [Category.{v} C]

/-- The lanes over all edges are the figures of the lines. -/
theorem iSup_laneLayer (X : C) (dir : Bool) (up : E → Bool) (col : E → C) (top : ℝ) :
    ⨆ e, G.laneLayer L top p X dir up col e =
      ⨆ i, curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4))
        (G.lanePoint (lineEdge L p i) (G.lineU L p i))
        (G.laneFraming (lineEdge L p i) (G.lineU L p i))
        (outward (G.lineDir L p dir up i)) (Sum.elim (fun _ => X) col i) := by
  refine le_antisymm (iSup_le fun e => sup_le (le_iSup_of_le (.inr e) le_rfl)
    (iSup_le ?_)) (iSup_le ?_)
  · rintro ⟨k, hk, rfl⟩
    exact le_iSup_of_le (.inl ⟨k, hk⟩) le_rfl
  · rintro (k | e)
    · exact le_iSup_of_le (Γ.edge (L.chord (loopPoint L p (k.1 : ℤ))).1)
        (le_sup_of_le_right (le_iSup_of_le ⟨k.1, k.2, rfl⟩ le_rfl))
    · exact le_iSup_of_le e le_sup_left

variable {vt : V} {X : C} {dir : Bool} {up : E → Bool} {col : E → C}

omit [Category.{v} C] in
/-- **The top row of a stack consists of the ends of the lines** at its vertex. -/
theorem mem_boundary_topRow_iff_line {K : StackProfile}
    (hK : ∀ i : TopLabel L p vt, K.across (G.topPlace L p vt i) = G.topPosition i.1)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    a ∈ (boundary (G.topRow L p vt X dir up col)).pts ↔ ∃ i b,
      Γ.vert (G.endDart (lineEdge L p i) b) = vt ∧
        a = ((1 / 2, K.rowAt (G.laneEndPlace (lineEdge L p i) (G.lineU L p i) b)), (1, 0),
          Sum.elim (fun _ => X) col i, !(b == G.lineDir L p dir up i)) := by
  rw [G.mem_boundary_topRow hK]
  constructor
  · rintro ⟨⟨q | d, hq⟩, rfl⟩
    · obtain ⟨⟨q, hqp, hqv⟩, rfl⟩ : ∃ q' : LoopEnd L p vt, q' = q := ⟨q, rfl⟩
      have hmid : q.2.1 = false := hq
      rcases LatticeConjectures.Modular.entersAt_pointCurve q with hin | hout
      · -- an entry: the far end of the lane from the chord before
        obtain ⟨n, hn⟩ := exists_loopPoint_eq (hqp ▸ hin)
        obtain ⟨k, hk⟩ := exists_loopPoint_eq
          (entersAt_loopPoint (L := L) p ((n : ℤ) - 1))
        have hz : joinPoint (L.chord (loopPoint L p (k : ℤ))) = q := by
          rw [hk, joinPoint_chord_loopPoint, sub_add_cancel, hn]
        have hkm : (L.chord (loopPoint L p (k : ℤ))).2.1 = false := by
          by_contra hc
          simp only [Bool.not_eq_false] at hc
          rw [← hz, (joinPoint_corner hc).2.1] at hmid
          exact Bool.false_ne_true hmid.symm
        obtain ⟨h₁, h₂, h₃, -, h₅⟩ := lane_ends (G := G) (L := L) (p := p) _ hkm
        rw [h₅, hz] at h₁ h₂ h₃
        refine ⟨.inl ⟨k, hkm⟩, G.isHead q.1, ?_, ?_⟩
        · simp only [lineEdge, Sum.elim_inl]
          rw [← h₁, G.endDart_isHead, hqv]
        · simp only [lineEdge, lineU, lineDir, decide_tail_eq, Sum.elim_inl, topPosition,
            stackPoint, slotEnd, hmid, Bool.false_eq_true, if_false]
          rw [← h₁, ← h₂, laneEndPlace_laneU, h₃,
            show isExit L q = false by rw [← hn]; exact isExit_loopPoint (L := L) p _]
          cases dir <;> cases G.isHead (L.chord (loopPoint L p (k : ℤ))).1 <;> rfl
      · -- an exit: the near end of its lane
        obtain ⟨k, hk⟩ := exists_loopPoint_eq (hqp ▸ hout)
        have hy : L.chord (loopPoint L p (k : ℤ)) = q := by rw [hk, L.chord_chord]
        refine ⟨.inl ⟨k, hy ▸ hmid⟩, G.isHead q.1, ?_, ?_⟩
        · simp only [lineEdge, Sum.elim_inl, hy]
          rw [G.endDart_isHead, hqv]
        · simp only [lineEdge, lineU, lineDir, decide_tail_eq, Sum.elim_inl, topPosition,
            stackPoint, slotEnd, hmid, Bool.false_eq_true, if_false, hy, laneEndPlace_laneU]
          rw [show isExit L q = true by rw [← hy]; exact isExit_chord_loopPoint p _]
          cases dir <;> cases G.isHead q.1 <;> rfl
    · refine ⟨.inr (Γ.edge d.1), G.isHead d.1, ?_, ?_⟩
      · simp only [lineEdge, Sum.elim_inr, id_eq]
        rw [G.endDart_isHead, d.2]
      · simp only [lineEdge, lineU, lineDir, Sum.elim_inr, id_eq, laneEndPlace, G.endDart_isHead,
          zero_div, mul_zero, add_zero, topPosition, stackPoint, legEnd]
  · rintro ⟨k | e, b, hv, rfl⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := lane_ends (G := G) (L := L) (p := p) _ k.2
      obtain ⟨y, hy⟩ : ∃ y, L.chord (loopPoint L p (k.1 : ℤ)) = y := ⟨_, rfl⟩
      have hym : y.2.1 = false := hy ▸ k.2
      rw [hy] at h₁ h₂ h₃
      simp only [lineEdge, lineU, lineDir, decide_tail_eq, Sum.elim_inl, hy] at hv ⊢
      by_cases hb : b = G.isHead y.1
      · subst hb
        rw [G.endDart_isHead] at hv
        refine ⟨⟨.inl ⟨y, LatticeConjectures.Modular.eq_pointCurve
          (Or.inr (by rw [← hy, L.chord_chord]; exact entersAt_loopPoint p _)), hv⟩, hym⟩, ?_⟩
        simp only [topPosition, stackPoint, Sum.elim_inl, slotEnd, hym, Bool.false_eq_true,
          if_false, laneEndPlace_laneU]
        rw [show isExit L y = true by rw [← hy]; exact isExit_chord_loopPoint p _]
        cases dir <;> cases G.isHead y.1 <;> rfl
      · have hb' : b = G.isHead (loopPoint L p ((k.1 : ℤ) + 1)).1 := by
          rw [h₃]; revert hb; cases b <;> cases G.isHead y.1 <;> simp
        subst hb'
        rw [← h₁, G.endDart_isHead] at hv
        refine ⟨⟨.inl ⟨_, LatticeConjectures.Modular.eq_pointCurve
          (Or.inl (entersAt_loopPoint p _)), hv⟩, h₄⟩, ?_⟩
        simp only [topPosition, stackPoint, Sum.elim_inl, slotEnd, h₄, Bool.false_eq_true,
          if_false]
        rw [← h₁, ← h₂, laneEndPlace_laneU, isExit_loopPoint, h₃]
        cases dir <;> cases G.isHead y.1 <;> rfl
    · simp only [lineEdge, lineU, lineDir, Sum.elim_inr, id_eq] at hv ⊢
      refine ⟨⟨.inr ⟨G.endDart e b, hv⟩, trivial⟩, ?_⟩
      simp only [topPosition, stackPoint, Sum.elim_inr, legEnd, laneEndPlace, zero_div, mul_zero,
        add_zero, G.edge_endDart, G.isHead_endDart]

end ThickGraph

end LatticeConjectures.Skein

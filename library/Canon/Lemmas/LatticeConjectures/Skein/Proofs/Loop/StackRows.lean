/-
The rows of the layers at a vertex at the end of the move, and the arcs of the moved loop.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexStack
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.VertexRow
import Canon.Lemmas.RibbonGraph.CurveFigure

/-!
# The rows of the layers at a vertex

The rows between the layers at a vertex have a point for every point of the loop at the vertex
and for every leg. Below the crossing these stand at their places in the body, the bottom sheet
left of the top sheet and that left of the legs, above it at their slots. In the crossing the top
sheet is in front, then the legs, then the bottom sheet.

## Main definitions

* `LatticeConjectures.Skein.StackLabel`: the points of the rows.
* `LatticeConjectures.Skein.ChordAt`: the chords of a loop at a vertex.
* `LatticeConjectures.Skein.ThickGraph.lowPosition`,
  `LatticeConjectures.Skein.ThickGraph.topPosition`: their positions below and above the crossing.
* `LatticeConjectures.Skein.ThickGraph.stackPoint`,
  `LatticeConjectures.Skein.ThickGraph.stackLevel`: their signed colours and their layers.
* `LatticeConjectures.Skein.ThickGraph.loopArc`: the figure of an arc of the loop at the end of
  the move.

## Main results

* `LatticeConjectures.Skein.exists_chordAt`: a point of a loop at a vertex ends one of its
  chords there.
* `LatticeConjectures.Skein.ThickGraph.lowPosition_mem_box`,
  `LatticeConjectures.Skein.ThickGraph.topPosition_mem_box`: the positions lie in the box.
* `LatticeConjectures.Skein.ThickGraph.lowPosition_injective`,
  `LatticeConjectures.Skein.ThickGraph.topPosition_injective`: different points are apart.
-/

open CombinatorialMapB Set RibbonGraphB
open LatticeConjectures.Modular (isExit pointCurve)

noncomputable section

namespace LatticeConjectures.Skein

open ThickGraph (loopLength loopPoint loopLength_pos loopPoint_eq_iff exists_loopPoint_eq)

universe u w v

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The points of the rows between the layers at a vertex: the points of the loop there and the
legs. -/
abbrev StackLabel (p : P) (v : V) : Type _ :=
  LoopEnd L p v ⊕ {d : D // Γ.vert d = v}

/-- The chords of the loop of a plaquette at a vertex, by their numbers. -/
abbrev ChordAt (p : P) (v : V) : Type :=
  {k : Fin (loopLength L p) // Γ.vert (loopPoint L p (k : ℤ)).1 = v}

variable {L}

/-- The chord numbers below the length tell the points apart. -/
theorem loopPoint_fin_injective (p : P) :
    Function.Injective fun k : Fin (loopLength L p) => loopPoint L p (k : ℤ) := by
  intro k k' h
  obtain ⟨-, c, hc⟩ := loopPoint_eq_iff.1 h
  have := k.2
  have := k'.2
  rcases lt_trichotomy c 0 with hc' | hc' | hc'
  · nlinarith
  · subst hc'; exact Fin.ext (by omega)
  · nlinarith

/-- A point of a loop at a vertex is an end of one of its chords there. -/
theorem exists_chordAt {p : P} {v : V} (q : LoopEnd L p v) :
    ∃ k : ChordAt L p v, q.1 = loopPoint L p (k.1 : ℤ) ∨
      q.1 = L.chord (loopPoint L p (k.1 : ℤ)) := by
  obtain ⟨q, rfl, hv⟩ := q
  rcases LatticeConjectures.Modular.entersAt_pointCurve q with h | h <;>
    obtain ⟨k, hk⟩ := exists_loopPoint_eq h
  · exact ⟨⟨k, by rw [hk]; exact hv⟩, Or.inl hk.symm⟩
  · refine ⟨⟨k, ?_⟩, Or.inr ?_⟩
    · rw [hk, L.chord_vert, hv]
    · change q = L.chord _
      rw [hk, L.chord_chord]

variable (L)

/-- The time of the middle of a chord of a loop. -/
def chordMidTime (k : ℤ) : ℝ :=
  k * (41 / 10)

namespace ThickGraph

variable {L} (G : ThickGraph Γ) {p : P} {v : V}

/-- The position below the crossing of a point of the rows. -/
def lowPosition : StackLabel L p v → ℝ :=
  Sum.elim (fun q => bodySlot q.1.2.2.1 (G.pointAcross q.1))
    fun d => legPosition Γ G.base d.1

/-- The position above the crossing of a point of the rows. -/
def topPosition : StackLabel L p v → ℝ :=
  Sum.elim (fun q => G.slotEnd L q.1) fun d => legPosition Γ G.base d.1

/-- The signed colour of a point of the rows: the loop runs up where it leaves the vertex in its
direction. -/
def stackPoint {C : Type w} (X : C) (dir : Bool) (up : E → Bool) (col : E → C) :
    StackLabel L p v → C × Bool :=
  Sum.elim (fun q => (X, isExit L q.1 == dir)) fun d => G.legEnd up col d.1

/-- The layer in the crossing of a point of the rows. -/
def stackLevel : StackLabel L p v → ℝ :=
  Sum.elim (fun q => if q.1.2.2.1 then 2 else -1) fun _ => 1 / 2

/-- The figure of an arc of the loop of a plaquette at the end of the move. -/
def loopArc {C : Type w} [CategoryTheory.Category.{v} C] (L : PlaquetteCurves Γ P) (p : P) (X : C)
    (dir : Bool) (J : Set ℝ) : Figure C :=
  curveFigureOn J (G.movedLoop L p 1) (G.movedFraming L p 1) (outward dir) X

variable {G}

/-- Below the crossing the positions lie in the box, those of the loop left of the middle. -/
theorem lowPosition_mem_box (i : StackLabel L p v) :
    G.lowPosition i ∈ Ioo (-(95 / 64) : ℝ) (11 / 8) ∧
      (i.isLeft → G.lowPosition i < -(39 / 32)) ∧ (i.isRight → -(39 / 32) < G.lowPosition i) := by
  rcases i with q | d
  · have h := bodySlot_mem_box q.1.2.2.1 (X := G.pointAcross q.1)
      ⟨by linarith [(G.pointAcross_mem q.1).1], by linarith [(G.pointAcross_mem q.1).2]⟩
    exact ⟨⟨h.1, by simp only [lowPosition, Sum.elim_inl]; linarith [h.2]⟩, fun _ => h.2,
      by simp⟩
  · obtain ⟨h₁, h₂⟩ := legPosition_mem (Γ := Γ) G.base d.1
    exact ⟨⟨by simp only [lowPosition, Sum.elim_inr]; linarith,
        by simp only [lowPosition, Sum.elim_inr]; linarith⟩, by simp,
      fun _ => by simp only [lowPosition, Sum.elim_inr]; linarith⟩

/-- Above the crossing the positions lie in the box. -/
theorem topPosition_mem_box (i : StackLabel L p v) :
    G.topPosition i ∈ Ioo (-(95 / 64) : ℝ) (11 / 8) := by
  rcases i with q | d
  · exact slotEnd_mem_box q.1
  · obtain ⟨h₁, h₂⟩ := legPosition_mem (Γ := Γ) G.base d.1
    constructor <;> simp only [topPosition, Sum.elim_inr] <;> linarith

/-- Below the crossing different points are apart. -/
theorem lowPosition_injective :
    Function.Injective (G.lowPosition : StackLabel L p v → ℝ) := by
  intro i j h
  have hi := lowPosition_mem_box (G := G) i
  have hj := lowPosition_mem_box (G := G) j
  rcases i with q | d <;> rcases j with q' | d'
  · obtain ⟨q, hp, hv⟩ := q
    obtain ⟨q', hp', hv'⟩ := q'
    have hm : ∀ x : Γ.SidePoint L.mid L.corner, G.pointAcross x ∈ Ioo (-2 : ℝ) 2 := fun x =>
      ⟨by linarith [(G.pointAcross_mem x).1], by linarith [(G.pointAcross_mem x).2]⟩
    simp only [lowPosition, Sum.elim_inl] at h
    refine congrArg Sum.inl (Subtype.ext ?_)
    by_cases hs : q'.2.2.1 = q.2.2.1
    · simp only [hs, bodySlot] at h
      exact G.pointAcross_injective L.trivalent (hv'.trans hv.symm) hs (by linarith)
    · exfalso
      have h₁ := bodySlot_false_lt_true (hm q) (hm q')
      have h₂ := bodySlot_false_lt_true (hm q') (hm q)
      revert h hs h₁ h₂
      cases q.2.2.1 <;> cases q'.2.2.1 <;> simp only [not_true_eq_false, imp_false, not_lt,
        IsEmpty.forall_iff, implies_true, Bool.true_eq_false, not_false_eq_true, forall_const,
        Bool.false_eq_true] <;> intros <;> linarith
  · have h₁ := hi.2.1 rfl
    have h₂ := hj.2.2 rfl
    exact absurd h (by intro h; linarith)
  · have h₁ := hi.2.2 rfl
    have h₂ := hj.2.1 rfl
    exact absurd h (by intro h; linarith)
  · exact congrArg Sum.inr (Subtype.ext (legPosition_injective L.trivalent G.vert_base
      (d.2.trans d'.2.symm) h))

/-- Above the crossing different points are apart. -/
theorem topPosition_injective :
    Function.Injective (G.topPosition : StackLabel L p v → ℝ) := by
  rintro (q | d) (q' | d') h <;> simp only [topPosition, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Subtype.ext (slotEnd_injective (q'.2.2.trans q.2.2.symm) h))
  · exact absurd h (slotEnd_ne_legPosition q.1 (d'.2.trans q.2.2.symm))
  · exact absurd h.symm (slotEnd_ne_legPosition q'.1 (d.2.trans q'.2.2.symm))
  · exact congrArg Sum.inr (Subtype.ext (legPosition_injective L.trivalent G.vert_base
      (d.2.trans d'.2.symm) h))

end ThickGraph

end LatticeConjectures.Skein

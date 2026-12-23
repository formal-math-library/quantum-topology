/-
Switched diagrams outside and inside a disc.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.FoamCategories.Lasagna.MovieMap

/-!
# Switched diagrams outside and inside a disc

Switching keeps the segments, the plain segments, the corners and the crossing points of a diagram.
So switched diagrams fit the same discs, agree outside a disc when they are switched at the same
crossings there, and an isotopy that carries one diagram onto another carries the switched one onto
the other switched at the images.

## Main results

* `FurtherProofs.LasagnaBraid.agreeOutside_switchAt`, `sameInside_switchAt`: two switched
  diagrams are equal outside, or inside, a disc.
* `FurtherProofs.LasagnaBraid.carriesDiagram_switchAt`: carried switched diagrams.
-/

noncomputable section

open GlFoam FoamCat

namespace FurtherProofs.LasagnaBraid

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- The segments of a switched crossing. -/
theorem switchAt_of_mem {P : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings} (hc : c ∈ P) :
    (switchAt D P).overEdge c = D.underEdge c ∧ (switchAt D P).underEdge c = D.overEdge c :=
  ⟨if_pos hc, if_pos hc⟩

/-- The segments of a crossing that is not switched. -/
theorem switchAt_of_notMem {P : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hc : c ∉ P) :
    (switchAt D P).overEdge c = D.overEdge c ∧ (switchAt D P).underEdge c = D.underEdge c :=
  ⟨if_neg hc, if_neg hc⟩

/-- The ends of a switched crossing. -/
theorem switchAt_ends_of_mem {P : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hc : c ∈ P) :
    (switchAt D P).tail ((switchAt D P).overEdge c) = D.tail (D.underEdge c) ∧
      (switchAt D P).head ((switchAt D P).overEdge c) = D.head (D.underEdge c) ∧
      (switchAt D P).tail ((switchAt D P).underEdge c) = D.tail (D.overEdge c) ∧
      (switchAt D P).head ((switchAt D P).underEdge c) = D.head (D.overEdge c) :=
  ⟨congrArg D.tail (switchAt_of_mem hc).1, congrArg D.head (switchAt_of_mem hc).1,
    congrArg D.tail (switchAt_of_mem hc).2, congrArg D.head (switchAt_of_mem hc).2⟩

/-- The ends of a crossing that is not switched. -/
theorem switchAt_ends_of_notMem {P : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hc : c ∉ P) :
    (switchAt D P).tail ((switchAt D P).overEdge c) = D.tail (D.overEdge c) ∧
      (switchAt D P).head ((switchAt D P).overEdge c) = D.head (D.overEdge c) ∧
      (switchAt D P).tail ((switchAt D P).underEdge c) = D.tail (D.underEdge c) ∧
      (switchAt D P).head ((switchAt D P).underEdge c) = D.head (D.underEdge c) :=
  ⟨congrArg D.tail (switchAt_of_notMem hc).1, congrArg D.head (switchAt_of_notMem hc).1,
    congrArg D.tail (switchAt_of_notMem hc).2, congrArg D.head (switchAt_of_notMem hc).2⟩

/-- Switching keeps the plain segments. -/
theorem isPlain_switchAt (P : Finset (Fin D.numCrossings)) (e : Fin D.numEdges) :
    (switchAt D P).IsPlain e ↔ D.IsPlain e := by
  suffices h : ∀ c : Fin D.numCrossings,
      ((switchAt D P).overEdge c ≠ e ∧ (switchAt D P).underEdge c ≠ e) ↔
        D.overEdge c ≠ e ∧ D.underEdge c ≠ e from
    ⟨fun he c => (h c).1 (he c), fun he c => (h c).2 (he c)⟩
  intro c
  by_cases hc : c ∈ P
  · rw [(switchAt_of_mem hc).1, (switchAt_of_mem hc).2]
    exact and_comm
  · rw [(switchAt_of_notMem hc).1, (switchAt_of_notMem hc).2]
    exact Iff.rfl

/-- Switching keeps the corners of every crossing. -/
theorem corners_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    corners (switchAt D P) c = corners D c := by
  by_cases hc : c ∈ P <;> simp only [corners, switchAt, hc, if_true, if_false]
  exact switch_corners _ _ _ _

/-- Switching keeps the plain part of the diagram. -/
theorem plainSupport_switchAt (P : Finset (Fin D.numCrossings)) :
    plainSupport (switchAt D P) = plainSupport D := by
  ext z
  simp only [plainSupport, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact exists_congr fun e =>
    ⟨fun ⟨he, hz⟩ => ⟨(isPlain_switchAt P e).1 he, hz⟩,
      fun ⟨he, hz⟩ => ⟨(isPlain_switchAt P e).2 he, hz⟩⟩

/-- Switching keeps the points of the diagram. -/
theorem diagramSupport_switchAt (P : Finset (Fin D.numCrossings)) :
    diagramSupport (switchAt D P) = diagramSupport D := rfl

/-- Switching keeps what an isotopy has to follow. -/
theorem markedSupport_switchAt (P : Finset (Fin D.numCrossings)) :
    markedSupport (switchAt D P) = markedSupport D :=
  congrArg (Set.range D.tail ∪ ·) (plainSupport_switchAt P)

/-- Switching keeps the point of every crossing. -/
theorem isCrossPoint_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (p : ℝ × ℝ) :
    Placement.IsCrossPoint (switchAt D P) c p ↔ Placement.IsCrossPoint D c p := by
  by_cases hc : c ∈ P <;>
    simp only [Placement.IsCrossPoint, switchAt, hc, if_true, if_false, and_comm]

/-- A switched crossing is positive exactly if the crossing was negative. -/
theorem isPositive_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (switchAt D P).IsPositive c ↔ if c ∈ P then ¬D.IsPositive c else D.IsPositive c := by
  have hne := (D.crosses c).1
  by_cases hc : c ∈ P
  · simp only [DrawnDiagram.IsPositive, switchAt, hc, if_true, det2, not_lt] at hne ⊢
    constructor <;> intro h
    · linarith
    · rcases lt_or_eq_of_le h with h | h
      · linarith
      · exact absurd h hne
  · simp only [DrawnDiagram.IsPositive, switchAt, hc, if_false]

/-- A switched diagram fits the discs that the diagram fits. -/
theorem fitsDisc_switchAt (h : FitsDisc D U m) (P : Finset (Fin D.numCrossings)) :
    FitsDisc (switchAt D P) U m := by
  refine ⟨h.1, h.2.1, fun c hc => ?_, fun c hc => ?_⟩
  · rw [corners_switchAt P c]
    exact h.2.2.1 c hc
  · obtain ⟨ho, hu⟩ := h.2.2.2 c hc
    by_cases hc' : c ∈ P
    · rw [(switchAt_of_mem hc').1, (switchAt_of_mem hc').2]
      exact ⟨hu, ho⟩
    · rw [(switchAt_of_notMem hc').1, (switchAt_of_notMem hc').2]
      exact ⟨ho, hu⟩

/-- Two diagrams that agree outside a disc still do when switched at the same crossings there. -/
theorem agreeOutside_switchAt (h : AgreeOutside D D' U m) {P : Finset (Fin D.numCrossings)}
    {P' : Finset (Fin D'.numCrossings)}
    (hP : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' → (c : ℕ) < m →
      (c ∈ P ↔ c' ∈ P')) :
    AgreeOutside (switchAt D P) (switchAt D' P') U m := by
  obtain ⟨hs, hk, hi, hD, hD', hf, hf', hseg, hout⟩ := h
  refine ⟨hs, hk, hi, hD, hD', fitsDisc_switchAt hf P, fitsDisc_switchAt hf' P', hseg,
    fun c c' he hlt => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hout c c' he hlt
  by_cases hc : c ∈ P
  · have hc' := (hP c c' he hlt).1 hc
    rw [(switchAt_of_mem hc).1, (switchAt_of_mem hc).2, (switchAt_of_mem hc').1,
      (switchAt_of_mem hc').2]
    exact ⟨h₃, h₄, h₁, h₂⟩
  · have hc' := fun e => hc ((hP c c' he hlt).2 e)
    rw [(switchAt_of_notMem hc).1, (switchAt_of_notMem hc).2, (switchAt_of_notMem hc').1,
      (switchAt_of_notMem hc').2]
    exact ⟨h₁, h₂, h₃, h₄⟩

/-- Two diagrams that are the same inside a disc still are when switched at the same crossings
there. -/
theorem sameInside_switchAt (h : SameInside D D' U m m') {P : Finset (Fin D.numCrossings)}
    {P' : Finset (Fin D'.numCrossings)}
    (hP : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), m ≤ (c : ℕ) →
      (c : ℕ) + m' = c' + m → (c ∈ P ↔ c' ∈ P')) :
    SameInside (switchAt D P) (switchAt D' P') U m m' := by
  obtain ⟨hseg, hnum, hin⟩ := h
  refine ⟨hseg, hnum, fun c c' hge he => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hin c c' hge he
  by_cases hc : c ∈ P
  · have hc' := (hP c c' hge he).1 hc
    rw [(switchAt_of_mem hc).1, (switchAt_of_mem hc).2, (switchAt_of_mem hc').1,
      (switchAt_of_mem hc').2]
    exact ⟨h₃, h₄, h₁, h₂⟩
  · have hc' := fun e => hc ((hP c c' hge he).2 e)
    rw [(switchAt_of_notMem hc).1, (switchAt_of_notMem hc).2, (switchAt_of_notMem hc').1,
      (switchAt_of_notMem hc').2]
    exact ⟨h₁, h₂, h₃, h₄⟩

/-- An isotopy carrying one diagram onto another carries the switched one onto the switched
other. -/
theorem carriesDiagram_switchAt {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : CarriesDiagram D D' ψ σ)
    {P : Finset (Fin D.numCrossings)} {P' : Finset (Fin D'.numCrossings)}
    (hP : ∀ c, c ∈ P ↔ σ c ∈ P') :
    CarriesDiagram (switchAt D P) (switchAt D' P') ψ σ := by
  obtain ⟨hc₀, hpos, himg, hord⟩ := h
  refine ⟨fun (c : Fin D.numCrossings) => ?_, fun (c : Fin D.numCrossings) => ?_, ?_,
    fun e e' he he' => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hc₀ c
    by_cases hc : c ∈ P
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := switchAt_ends_of_mem hc
      obtain ⟨b₁, b₂, b₃, b₄⟩ := switchAt_ends_of_mem ((hP c).1 hc)
      exact ⟨(congrArg _ a₁).trans (h₃.trans b₁.symm), (congrArg _ a₂).trans (h₄.trans b₂.symm),
        (congrArg _ a₃).trans (h₁.trans b₃.symm), (congrArg _ a₄).trans (h₂.trans b₄.symm)⟩
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := switchAt_ends_of_notMem hc
      obtain ⟨b₁, b₂, b₃, b₄⟩ := switchAt_ends_of_notMem (mt (hP c).2 hc)
      exact ⟨(congrArg _ a₁).trans (h₁.trans b₁.symm), (congrArg _ a₂).trans (h₂.trans b₂.symm),
        (congrArg _ a₃).trans (h₃.trans b₃.symm), (congrArg _ a₄).trans (h₄.trans b₄.symm)⟩
  · refine (isPositive_switchAt P' (σ c)).trans (Iff.trans ?_ (isPositive_switchAt P c).symm)
    by_cases hc : c ∈ P
    · rw [if_pos hc, if_pos ((hP c).1 hc)]
      exact not_congr (hpos c)
    · rw [if_neg hc, if_neg (mt (hP c).2 hc)]
      exact hpos c
  · rw [plainSupport_switchAt P, plainSupport_switchAt P']
    exact himg
  · exact hord e e' ((isPlain_switchAt P e).1 he) ((isPlain_switchAt P' e').1 he')

end FurtherProofs.LasagnaBraid

end

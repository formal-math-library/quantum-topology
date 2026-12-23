/-
Relabellings and curls of tangle codes in the cubes of their closings.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedCube

/-!
# Relabellings and curls in the cubes of closed tangle codes

A relabelling of tangle codes gives, for every crossingless pairing of the end points, a face
without further crossings of the cubes of the closed codes.  A curl gives a curl of the cubes:
the small circle consists of the two ends of the loop of the curl, whatever the pairing is, and
the map of points keeps the end points.

## Main definitions and results

* `TangleB.RawPD.pointMap`: the map of points of an erasure.
* `TangleB.RawPD.isFace_closedCircle_of_relabel`: a relabelling.
* `TangleB.RawPD.curlMark`, `TangleB.RawPD.isCurl_closedCircle`: a curl.
-/

open Equiv TemperleyLiebB Function

namespace TangleB

namespace RawPD

variable {a b : ℕ} {κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hκ : IsDiagram κ) {D D' : RawPD a b}

/-- The map of points of an erasure: a dart goes to the dart it is relabelled to, a component
without crossings of the larger code to itself, and the other components, the strands that close
up, to the given ends at erased crossings. -/
def pointMap (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (z : Fin D.loops → D'.Crossing × ZMod 4) : D.Point → D'.Point :=
  Sum.elim (fun d => Sum.inl (dartMap f r d))
    fun l => if h : l.val < D'.loops then Sum.inr ⟨l.val, h⟩ else Sum.inl (Sum.inl (z l))

/-- A crossing in the image of the extended map of crossings comes from a crossing of the tangle
code or is a kink. -/
theorem exists_closedCrossing_eq {f : D.Crossing → D'.Crossing}
    (c : Fin (D'.numCrossings + capCount κ))
    (h : ∀ c', c = Fin.castAdd _ c' → ∃ x, f x = c') : ∃ x, closedCrossing κ f x = c := by
  induction c using Fin.addCases with
  | left c =>
    obtain ⟨x, rfl⟩ := h c rfl
    exact ⟨Fin.castAdd _ x, by simp [closedCrossing]⟩
  | right c => exact ⟨Fin.natAdd _ c, by simp [closedCrossing]⟩

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The map of points follows the relabelling of the closed codes. -/
theorem closedPoint_pointMap_inl (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (z : Fin D.loops → D'.Crossing × ZMod 4) (d : D.Dart) :
    D'.closedPoint hκ hD' (pointMap f r z (Sum.inl d)) =
      (D'.closeWith hκ hD').edgeOf (Diagram.PD.relabelDart (D := D.closeWith hκ hD)
        (D' := D'.closeWith hκ hD') (closedCrossing κ f) (closedRotation κ r)
        (D.closedDart hκ (Sum.inl d))) := by
  rw [relabelDart_closedDart]
  rfl

open KhovanovB.CubeFace in
/-- **A relabelling** of tangle codes gives faces without further crossings of the cubes of all
their closings. -/
theorem isFace_closedCircle_of_relabel {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia [] D f r) (σ : D'.State)
    (z : Fin D.loops → D'.Crossing × ZMod 4) :
    IsFace (D.closedCircle hκ hD) D.markFirst D.markSecond (D'.closedCircle hκ hD') D'.markFirst
      D'.markSecond f (extendState f σ) (pointMap f r z) ∅ := by
  have hE := h.closeWith hκ hD hD'
  let ext : (D.closeWith hκ hD).State → (D'.closeWith hκ hD').State := fun t =>
    Function.extend (closedCrossing κ f) t (D'.closedState κ σ)
  have hextf : ∀ t x, ext t (closedCrossing κ f x) = t x := fun t x => hE.2.1.extend_apply _ _ _
  obtain ⟨φ, hF, hφd, hφl, -⟩ := hE.exists_isFace_relabelDart List.nodup_nil
    (D'.closedState κ σ) ext hextf (fun t c hc => absurd hc List.not_mem_nil) (Equiv.refl _)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun u hu => absurd hu List.not_mem_nil)
  have hl : D.loops = D'.loops := by
    have := h.1
    rwa [closedStrands_nil] at this
  refine isFace_closedCircle_of_closeWith hκ hD hD' hF h.2.1 (σ := σ) (fun t => funext fun c => ?_)
    _ fun t x => ?_
  · obtain ⟨x, rfl⟩ := exists_closedCrossing_eq c fun c' _ => by
      by_contra hne
      exact List.not_mem_nil ((h.2.2.1 c').2 fun x hx => hne ⟨x, hx⟩)
    rw [hextf, closedState_extendState h.2.1]
  · rcases x with d | l
    · rw [closedPoint_pointMap_inl hκ hD hD']
      exact hφd _ _
    · have hlt : l.val < D'.loops := hl ▸ l.isLt
      refine congrArg ((D'.closeWith hκ hD').circleOf _) ((hφl l hlt).trans ?_)
      rw [pointMap, Sum.elim_inr, dif_pos hlt]
      rfl

/-- The marked point of a curl outside its loop: of the ends `0` and `2` at the crossing of the
end `d`, the one that is neither `d` nor the end after it. -/
def curlMark (D : RawPD a b) (d : D.Crossing × ZMod 4) : D.Point :=
  Sum.inl (Sum.inl (d.1, if d.2 = 0 ∨ d.2 = 3 then 2 else 0))

open KhovanovB.CubeFace in
/-- **A curl** of tangle codes gives curls of the cubes of all their closings, with the same
small circle, map of points and states for every closing. -/
theorem isCurl_closedCircle {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    {d : D'.Crossing × ZMod 4} (hd : D'.edge (Sum.inl d) = Sum.inl (D'.rot d))
    (h : D'.ErasesVia [d.1] D f r) :
    IsCurl (D.closedCircle hκ hD) D.markFirst D.markSecond (D'.closedCircle hκ hD') D'.markFirst
      D'.markSecond f d.1 (fun v => extendState f fun _ => v)
      (pointMap f r fun _ => D'.opp d) {Sum.inl (Sum.inl d), Sum.inl (Sum.inl (D'.rot d))}
      (D'.curlMark d) (D'.isOver d) := by
  have hf := h.2.1
  have hκd : ∀ x, f x ≠ d.1 := (h.2.2.1 d.1).1 (List.mem_singleton.2 rfl)
  have hcases : ∀ c', c' = d.1 ∨ ∃ x, f x = c' := fun c' => by
    by_contra hne
    rw [not_or] at hne
    exact hne.1 (List.mem_singleton.1 ((h.2.2.1 c').2 fun x hx => hne.2 ⟨x, hx⟩))
  have hdE : (D'.closeWith hκ hD').edge (D'.closedDart hκ (Sum.inl (Sum.inl d))) =
      (D'.closeWith hκ hD').rot (D'.closedDart hκ (Sum.inl (Sum.inl d))) := by
    show D'.closedEdge hκ _ = _
    rw [D'.closedEdge_closedDart hκ, Sum.map_inl, hd]
    rfl
  obtain ⟨ext, φ, Z, hC, hφd, hφl, hφc, -⟩ :=
    Diagram.PD.exists_isCurl_of_erasesVia_relabelDart hdE (h.closeWith hκ hD hD')
  rw [isOver_closeWith] at hC hφd hφc
  have hext : ∀ v t, ext v (D.closedState κ t) =
      D'.closedState κ (extendState f (fun _ => v) t) := by
    intro v t
    funext c
    induction c using Fin.addCases with
    | left c =>
      rcases hcases c with rfl | ⟨x, rfl⟩
      · refine (hC.ext_κ v _).trans ?_
        simp [closedState, extendState, extend_apply' _ _ _ fun ⟨x, hx⟩ => hκd x hx]
      · have h1 := hC.ext_j v (D.closedState κ t) (Fin.castAdd _ x)
        rw [show closedCrossing κ f (Fin.castAdd _ x) = Fin.castAdd _ (f x) by
          simp [closedCrossing]] at h1
        rw [h1]
        simp [closedState, extendState, hf.extend_apply]
    | right c =>
      have h1 := hC.ext_j v (D.closedState κ t) (Fin.natAdd _ c)
      rw [show closedCrossing κ f (Fin.natAdd _ c) = Fin.natAdd _ c by simp [closedCrossing]] at h1
      rw [h1]
      simp [closedState]
  have hφ : ∀ t x, (D'.closeWith hκ hD').circleOf (ext (!D'.isOver d) (D.closedState κ t))
      (φ (D.closedPoint hκ hD x)) =
      (D'.closeWith hκ hD').circleOf (ext (!D'.isOver d) (D.closedState κ t))
        (D'.closedPoint hκ hD' (pointMap f r (fun _ => D'.opp d) x)) := by
    intro t x
    rcases x with u | l
    · rw [closedPoint_pointMap_inl hκ hD hD']
      exact hφd _ _
    · by_cases hlt : l.val < D'.loops
      · refine congrArg ((D'.closeWith hκ hD').circleOf _) ((hφl l hlt).trans ?_)
        rw [pointMap, Sum.elim_inr, dif_pos hlt]
        rfl
      · refine (hφc l hlt _).trans ?_
        simp only [closedPoint, pointMap, Sum.elim_inr, dif_neg hlt]
        rfl
  have hW : ∀ y : D'.Point, D'.closedPoint hκ hD' y ∈
      ({(D'.closeWith hκ hD').edgeOf (D'.closedDart hκ (Sum.inl (Sum.inl d)))} : Set _) ↔
        y ∈ ({Sum.inl (Sum.inl d), Sum.inl (Sum.inl (D'.rot d))} : Set D'.Point) := by
    rintro (u | l)
    · simp only [Set.mem_singleton_iff, Set.mem_insert_iff, Sum.inl.injEq]
      show (D'.closeWith hκ hD').edgeOf (D'.closedDart hκ (Sum.inl u)) = _ ↔ _
      rw [ReidemeisterII.edgeOf_eq_edgeOf_iff,
        show (D'.closeWith hκ hD').edge = D'.closedEdge hκ from rfl, D'.closedEdge_closedDart hκ,
        Sum.map_inl, (D'.closedDart hκ).injective.eq_iff, (D'.closedDart hκ).injective.eq_iff,
        Sum.inl.injEq, Sum.inl.injEq]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1.symm
        · right
          rw [← hd, h1, D'.edge_edge]
      · rintro (h1 | h1)
        · exact Or.inl h1.symm
        · right
          rw [h1, ← hd, D'.edge_edge]
    · exact iff_of_false Sum.inr_ne_inl (by simp)
  have hkey : ∀ i : ZMod 4,
      (((0 : ZMod 4) = i ∨ (0 : ZMod 4) = i + 1) ∧ (if i = 0 ∨ i = 3 then 2 else 0) = (2 : ZMod 4)) ∨
      (((2 : ZMod 4) = i ∨ (2 : ZMod 4) = i + 1) ∧ (if i = 0 ∨ i = 3 then 2 else 0) = (0 : ZMod 4)) :=
    by decide
  have hZ : ∀ i : ZMod 4, (if i = 0 ∨ i = 3 then 2 else 0) ≠ i ∧
      (if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) ≠ i + 1 := by decide
  refine
    { face := isFace_closedCircle_of_closeWith hκ hD hD' hC.face hf (hext _) _ hφ
      ext_κ := fun v t => extend_apply' _ _ _ fun ⟨x, hx⟩ => hκd x hx
      ext_j := fun v t c => hf.extend_apply _ _ _
      cases := hcases
      surj' := fun s => D'.closedCircle_surjective hκ hD' _
      nonempty := ⟨_, Or.inl rfl⟩
      Z_notMem := ?_
      notMem := fun x => ?_
      small := fun s w hw y => ?_
      pq_κ := ?_
      pq_other := fun c => ⟨?_, ?_⟩ }
  · rintro (h1 | h1)
    · exact (hZ d.2).1 (Prod.ext_iff.1 (Sum.inl_injective (Sum.inl_injective h1))).2
    · exact (hZ d.2).2 (Prod.ext_iff.1 (Sum.inl_injective (Sum.inl_injective h1))).2
  · have hopp : ∀ i : ZMod 4, i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide
    rcases x with (⟨c, i⟩ | p) | l
    · rintro (h1 | h1) <;>
        exact hκd c (congrArg Prod.fst (Sum.inl_injective (Sum.inl_injective h1)))
    · rintro (h1 | h1) <;> exact Sum.inr_ne_inl (Sum.inl_injective h1)
    · by_cases hlt : l.val < D'.loops
      · simp [pointMap, hlt]
      · simp only [pointMap, Sum.elim_inr, dif_neg hlt]
        rintro (h1 | h1)
        · exact (hopp d.2).1 (Prod.ext_iff.1 (Sum.inl_injective (Sum.inl_injective h1))).2
        · exact (hopp d.2).2 (Prod.ext_iff.1 (Sum.inl_injective (Sum.inl_injective h1))).2
  · rw [← hW]
    have h1 := hC.small (D.closedState κ s) (D'.closedPoint hκ hD' w) ((hW w).2 hw)
      (D'.closedPoint hκ hD' y)
    rw [hext] at h1
    exact h1
  · rcases hkey d.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, by simp only [markSecond, curlMark, h2]⟩
      rcases h1 with h1 | h1
      · exact Or.inl (congrArg (fun i => Sum.inl (Sum.inl (d.1, i))) h1)
      · exact Or.inr (congrArg (fun i => Sum.inl (Sum.inl (d.1, i))) h1)
    · refine Or.inr ⟨?_, by simp only [markFirst, curlMark, h2]⟩
      rcases h1 with h1 | h1
      · exact Or.inl (congrArg (fun i => Sum.inl (Sum.inl (d.1, i))) h1)
      · exact Or.inr (congrArg (fun i => Sum.inl (Sum.inl (d.1, i))) h1)
  · rintro (h1 | h1) <;>
      exact hκd c (congrArg Prod.fst (Sum.inl_injective (Sum.inl_injective h1)))
  · rintro (h1 | h1) <;>
      exact hκd c (congrArg Prod.fst (Sum.inl_injective (Sum.inl_injective h1)))

end RawPD

end TangleB

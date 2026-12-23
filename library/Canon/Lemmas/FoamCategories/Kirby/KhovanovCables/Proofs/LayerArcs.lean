/-
Arcs on the parallels of the strands of a layer.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CodeLines
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LaneRuns

/-!
# Arcs beside a layer

The arcs of a code are given on the parallels of the strands at each level, the parallels being
counted along the strands.  Straight strands, cups and caps keep these arcs, and in a crossing they
form a grid; then the layer reads as the code.

## Main definitions

* `FoamCat.lineArcs`: the arcs at a level, strand by strand.

## Main results

* `FoamCat.layerReads_lineArcs`: a layer that reads as the code.
-/

open Canon (LinkDiagram)
open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {D : LinkDiagram} {m : Fin r → ℕ}

/-- The arcs on the parallels of the strands `w`, if `e s n` is the arc on the parallel `n` of the
strand number `s`, counted along it. -/
def lineArcs (m : Fin r → ℕ) (w : List (TangleStrand r)) (e : ℕ → ℕ → CodeArc D) :
    List (List (CodeArc D)) :=
  w.mapIdx fun s y =>
    (List.range (cableBase m y.1)).map fun a => e s (laneIndex (cableBase m y.1) y.2 a)

theorem map_length_lineArcs {w : List (TangleStrand r)} {e : ℕ → ℕ → CodeArc D} :
    (lineArcs m w e).map List.length = w.map fun y => cableBase m y.1 := by
  refine List.ext_getElem (by simp [lineArcs]) fun s _ _ => ?_
  simp [lineArcs]

theorem lineArcs_append {w w' : List (TangleStrand r)} {e : ℕ → ℕ → CodeArc D} :
    lineArcs m (w ++ w') e = lineArcs m w e ++ lineArcs m w' fun s => e (w.length + s) := by
  simp only [lineArcs, List.mapIdx_append, Nat.add_comm]

theorem lineArcs_congr {w : List (TangleStrand r)} {e e' : ℕ → ℕ → CodeArc D}
    (h : ∀ s y, w[s]? = some y → ∀ n < cableBase m y.1, e s n = e' s n) :
    lineArcs m w e = lineArcs m w e' := by
  refine List.ext_getElem (by simp [lineArcs]) fun s h₁ h₂ => ?_
  have hs : s < w.length := by simpa [lineArcs] using h₁
  simp only [lineArcs, List.getElem_mapIdx]
  exact List.map_congr_left fun a ha => h s _ (List.getElem?_eq_getElem hs) _
    (laneIndex_lt _ (List.mem_range.1 ha))

/-- Parallels counted along a strand and against it. -/
theorem map_laneIndex_reverse {N : ℕ} {up : Bool} {e e' : ℕ → CodeArc D}
    (h : ∀ n < N, e n = e' n) :
    ((List.range N).map fun a => e (laneIndex N (!up) a)) =
      ((List.range N).map fun a => e' (laneIndex N up a)).reverse := by
  refine List.ext_getElem (by simp) fun a h₁ h₂ => ?_
  have ha : a < N := by simpa using h₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
    List.length_range]
  rw [h _ (laneIndex_lt _ ha)]
  congr 1
  cases up
  · simp [laneIndex]
    omega
  · simp [laneIndex]

/-- **A layer reads as the code** if straight strands, cups and caps keep the arcs on the parallels
and the arcs at a crossing form a grid. -/
theorem layerReads_lineArcs {l : TangleLayer r} {B C : ℕ → ℕ → CodeArc D}
    {x : ℕ → ℕ → Option (Fin D.numCrossings)} {slot : Fin D.numCrossings → Fin 4}
    (hl : ∀ s y, l.1[s]? = some y → ∀ n < cableBase m y.1, B s n = C s n)
    (hr : ∀ s y, l.2.2[s]? = some y → ∀ n < cableBase m y.1,
      B (l.1.length + (l.2.1.dom TangleStrand.reverse PEmpty.elim).length + s) n =
        C (l.1.length + (l.2.1.cod TangleStrand.reverse PEmpty.elim).length + s) n)
    (hp : match l.2.1 with
      | .inl f => f.elim
      | .inr (.inl y) => ∀ n < cableBase m y.1, B l.1.length n = B (l.1.length + 1) n
      | .inr (.inr (.inl y)) => ∀ n < cableBase m y.1, C l.1.length n = C (l.1.length + 1) n
      | .inr (.inr (.inr (y, y', o))) => ∃ ξ η : ℕ → ℕ → CodeArc D,
          (∀ a < cableBase m y.1, ξ a 0 = B l.1.length (laneIndex (cableBase m y.1) y.2 a) ∧
            ξ a (cableBase m y'.1) = C (l.1.length + 1) (laneIndex (cableBase m y.1) y.2 a)) ∧
          (∀ b < cableBase m y'.1,
            η b (cableBase m y.1) = B (l.1.length + 1) (laneIndex (cableBase m y'.1) y'.2 b) ∧
              η b 0 = C l.1.length (laneIndex (cableBase m y'.1) y'.2 b)) ∧
          ∀ a < cableBase m y.1, ∀ b < cableBase m y'.1, ∃ c, x a b = some c ∧
            IsCornered D c (slot c) o ![ξ a b, η b (a + 1), ξ a (b + 1), η b a]) :
    LayerReads D l (lineArcs m (l.dom TangleStrand.reverse PEmpty.elim) B)
      (lineArcs m (l.cod TangleStrand.reverse PEmpty.elim) C) x slot := by
  refine ⟨lineArcs m l.1 B, lineArcs m l.2.2 fun s =>
    B (l.1.length + (l.2.1.dom TangleStrand.reverse PEmpty.elim).length + s), by simp [lineArcs],
    by simp [lineArcs], ?_⟩
  have h1 : lineArcs m l.1 C = lineArcs m l.1 B := (lineArcs_congr hl).symm
  have h2 := lineArcs_congr hr
  rw [Layer.dom, Layer.cod, lineArcs_append, lineArcs_append, lineArcs_append, lineArcs_append, h1]
  simp only [List.length_append]
  rw [← h2]
  obtain ⟨p, f | y | y | ⟨y, y', o⟩, q⟩ := l
  · exact f.elim
  · refine ⟨(List.range (cableBase m y.1)).map fun a =>
      B (p.length + 1) (laneIndex (cableBase m y.1) y.2 a), ?_, ?_⟩
    · rw [← map_laneIndex_reverse hp]
      rfl
    · exact congrArg (· ++ _) (List.append_nil _)
  · refine ⟨(List.range (cableBase m y.1)).map fun a =>
      C p.length (laneIndex (cableBase m y.1) y.2 a), ?_, ?_⟩
    · exact congrArg (· ++ _) (List.append_nil _)
    · rw [← map_laneIndex_reverse fun n hn => (hp n hn).symm]
      rfl
  · obtain ⟨ξ, η, hξ, hη, hc⟩ := hp
    refine ⟨_, _, ξ, η, ?_, ?_, hc⟩
    · rw [List.map_congr_left fun a ha => (hξ a (List.mem_range.1 ha)).1,
        List.map_congr_left fun b hb => (hη b (List.mem_range.1 hb)).1]
      rfl
    · rw [List.map_congr_left fun a ha => (hξ a (List.mem_range.1 ha)).2,
        List.map_congr_left fun b hb => (hη b (List.mem_range.1 hb)).2]
      rfl

end FoamCat

import Canon.Diagram.Resolve
import Canon.Lemmas.BarNatan.SaddleCutRecord
import Canon.Lemmas.Links3.Proofs.Khovanov.RecordMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.WindowCurves

/-!
# A crossing cut open as a window

The arcs and regions of a record outside one of its crossings are those outside a window with four
ends. If the directions alternate around the crossing, this is a cut along which a saddle acts.

## Main definitions

* `Published3.Links.MovieSteps.windowDart`: the darts of the record as ends and darts of the cut;
* `Published3.Links.MovieSteps.crossingCut`: the cut.
-/

open BarNatan ArcDiagram OrientedTangleDiagram CombinatorialMapB
open Canon (LinkDiagram)
open Diagram.PD (skip unskip skip_unskip unskip_skip skip_ne)

namespace Published3.Links.MovieSteps

variable {R X : OrientedTangleDiagram []} (c : R.toPD.Crossing)
  (κ : Fin X.numCrossings ≃ Fin (R.numCrossings - 1))

/-- The ends of a window in place of a crossing, counted from a dart on its upper strand. -/
def windowPos : Fin 4 ≃ ZMod 4 :=
  Equiv.addRight (if R.oddOver c then (1 : ZMod 4) else 0)

/-- The darts of a record: the ends of a window in place of the crossing `c` and the darts at the
other crossings. -/
def windowDart : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) ≃ R.toPD.Dart where
  toFun := Sum.elim (fun q => (c, windowPos c q)) fun d => (skip c (κ d.1), d.2)
  invFun d := if h : d.1 = c then Sum.inl ((windowPos c).symm d.2) else
    Sum.inr (κ.symm (unskip c d.1 h), d.2)
  left_inv x := by
    rcases x with q | d
    · exact (dif_pos rfl).trans (congrArg Sum.inl ((windowPos c).symm_apply_apply q))
    · refine (dif_neg (skip_ne c _)).trans (congrArg Sum.inr (Prod.ext ?_ rfl))
      exact (congrArg κ.symm (unskip_skip c _)).trans (κ.symm_apply_apply _)
  right_inv d := by
    by_cases h : d.1 = c
    · simp only [dif_pos h]
      exact Prod.ext h.symm ((windowPos c).apply_symm_apply d.2)
    · simp only [dif_neg h]
      exact Prod.ext ((congrArg (skip c) (κ.apply_symm_apply _)).trans (skip_unskip c _ h)) rfl

/-- The ends and darts follow each other around the crossings. -/
theorem windowDart_windowRot (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    windowDart c κ (windowRot x) = ((windowDart c κ x).1, (windowDart c κ x).2 + 1) := by
  rcases x with q | d
  · exact Prod.ext rfl (add_right_comm (G := ZMod 4) q 1 _)
  · rfl

/-- The marked point at an end or dart. -/
abbrev windowPoint (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨(windowDart c κ x).1, (windowDart c κ x).2⟩

theorem exists_windowPoint_eq (y : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0) :
    ∃ x, windowPoint c κ x = y := by
  rcases y with q | ⟨i, p⟩
  · exact q.elim0
  · obtain ⟨x, hx⟩ := (windowDart c κ).surjective (i, p)
    exact ⟨x, congrArg (fun d : Fin R.numCrossings × Fin 4 =>
      (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0)) hx⟩

theorem windowPoint_windowRot (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    windowPoint c κ (windowRot x) = rotPerm _ _ _ (windowPoint c κ x) := by
  unfold windowPoint
  rw [windowDart_windowRot]
  exact congrArg (fun p : Fin 4 => (Sum.inr ⟨_, p⟩ : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0))
    (finRotate_apply _).symm

/-- The arc outside the window at an end or dart. -/
def windowNext (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) :=
  (windowDart c κ).symm (R.toPD.edge (windowDart c κ x))

theorem windowDart_windowNext (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    windowDart c κ (windowNext c κ x) = R.toPD.edge (windowDart c κ x) :=
  (windowDart c κ).apply_symm_apply _

theorem windowPoint_windowNext (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    windowPoint c κ (windowNext c κ x) = R.arcs.pair (windowPoint c κ x) :=
  (congrArg (fun d : Fin R.numCrossings × Fin 4 =>
    (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0))
      (windowDart_windowNext c κ x)).trans (inr_dartOf _)

theorem bijective_windowPoint : Function.Bijective (windowPoint c κ) :=
  ⟨fun _ _ h => (windowDart c κ).injective (congrArg dartOf h), exists_windowPoint_eq c κ⟩

/-- A flow on the arcs outside the window that is balanced at the window and at the crossings is the
difference of values of the regions. -/
theorem exists_potential {z : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) → ZMod 2}
    (hz : ∀ x, z (windowNext c κ x) = z x) (hsum : ∀ j, ∑ p : ZMod 4, z (Sum.inr (j, p)) = 0)
    (h₀ : ∑ q, z (Sum.inl q) = 0) (m : Fin R.arcs.loops → ZMod 2) : ∃ f : Fin R.regions → ZMod 2,
      (∀ x, f (R.region (windowPoint c κ x)) + f (R.region (windowPoint c κ (windowNext c κ x))) =
        z x) ∧ ∀ l, sideSum f (R.sides l) = m l := by
  obtain ⟨hG, hface, -, hconn, hcard⟩ := R.isRegions
  have hz₀ : ∀ x, z ((windowDart c κ).symm (dartOf (windowPoint c κ x))) = z x := fun x =>
    congrArg z ((windowDart c κ).symm_apply_apply x)
  have hmem : (fun y => z ((windowDart c κ).symm (dartOf y))) ∈
      oneCycles (ZMod 2) (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) R.arcs.pairPerm := by
    refine mem_oneCycles R.arcs.pair_pair R.arcs.pair_ne (fun y => ?_) fun u hu => ?_
    · obtain ⟨x, rfl⟩ := exists_windowPoint_eq c κ y
      show z ((windowDart c κ).symm (dartOf (R.arcs.pair (windowPoint c κ x)))) = -_
      rw [← windowPoint_windowNext, hz₀, hz₀, hz, CharTwo.neg_eq]
    · have hrot : ∀ x, u (windowPoint c κ (windowRot x)) = u (windowPoint c κ x) := fun x => by
        rw [windowPoint_windowRot, hu]
      have h4 : ∀ g : Fin 4 → ZMod 2, (∀ q, g (q + 1) = g q) → ∀ q, g q = g 0 := fun g hg q => by
        fin_cases q
        exacts [rfl, hg 0, (hg 1).trans (hg 0), (hg 2).trans ((hg 1).trans (hg 0))]
      rw [← (bijective_windowPoint c κ).sum_comp]
      simp only [hz₀, Fintype.sum_sum_type, Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun q _ => congrArg (· * z (Sum.inl q))
          (h4 (fun q => u (windowPoint c κ (Sum.inl q))) (fun q => hrot (Sum.inl q)) q),
        ← Finset.mul_sum, h₀, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_congr rfl fun p _ => congrArg (· * z (Sum.inr (j, p)))
          (h4 (fun p => u (windowPoint c κ (Sum.inr (j, p)))) (fun p => hrot (Sum.inr (j, p))) p),
        ← Finset.mul_sum, hsum, mul_zero]
  obtain ⟨f, hf⟩ := exists_regionCoboundary_eq (sides := R.sides) hG (R.base none) hface hconn hcard
    hmem m
  refine ⟨f, fun x => ?_, fun l => ?_⟩
  · have h := congrFun (congrArg Prod.fst hf) (windowPoint c κ x)
    rw [windowPoint_windowNext]
    exact h.trans (hz₀ x)
  · exact congrFun (congrArg Prod.snd hf) l

variable {out : R.toPD.Dart → Bool} {enters : Bool} (hout : ∀ d, out (R.toPD.edge d) = !out d)
  (hc : ∀ q, out (windowDart c κ (Sum.inl q)) = ![!enters, enters, !enters, enters] q)
  (hX : ∀ d, out (windowDart c κ (Sum.inr d)) = X.start (Sum.inr ⟨d.1, d.2⟩))

/-- The record `R` cut open along a window in place of the crossing `c`. -/
def crossingCut : SaddleCut X where
  enters := enters
  next := windowNext c κ
  next_next x := (windowDart c κ).injective <| by
    rw [windowDart_windowNext, windowDart_windowNext]
    exact R.toPD.edge_edge _
  start x := out (windowDart c κ x)
  start_inl := hc
  start_inr := hX
  start_next x := (congrArg out (windowDart_windowNext c κ x)).trans (hout _)
  loops := R.arcs.loops
  regions := R.regions
  region x := R.region (windowPoint c κ x)
  outer := R.base none
  sides := R.sides
  left := R.left
  left_mem := R.left_mem
  face x := by
    rw [windowPoint_windowRot, windowPoint_windowNext]
    exact R.isRegions.2.1 _
  connected f hf hl := R.isRegions.2.2.2.1 f (fun y => by
    obtain ⟨x, rfl⟩ := exists_windowPoint_eq c κ y
    rw [← windowPoint_windowNext]
    exact hf x) hl
  potential _ hz hsum h₀ := exists_potential c κ hz hsum h₀

end Published3.Links.MovieSteps

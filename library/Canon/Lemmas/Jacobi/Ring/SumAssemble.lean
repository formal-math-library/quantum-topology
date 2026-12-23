/-
Named diagrams on the circle made of pieces and a diagram of one line.
-/
import Canon.Jacobi.KnotSeries
import Canon.Lemmas.Jacobi.Ring.SumLine
import Canon.Lemmas.Jacobi.StrandResolution.Closure

/-!
# Assembled diagrams

Pieces and a diagram of one line, with strands for its legs, give a named diagram on the circle
once the vertices and legs are numbered, the legs along the circle that runs through the strands in
the order of a list.  For given parameters exactly one numbering of the legs does so, and then the
class is the closure of the lift; so the classes of these diagrams add up to the closure of the
product of the pieces times the parallels.

## Main definitions

* `Jacobi.ThinRing.assemble`: the named diagram.
* `Jacobi.ThinRing.IsPlaced`: the numbering follows the parameters.

## Main results

* `Jacobi.ThinRing.existsUnique_isPlaced`
* `Jacobi.ThinRing.sum_closedClass_assemble`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.ThinRing

open TangleDiagram TangleSpace Strands StrandResolution

variable {n t s : ℕ} (Q : List (Piece n)) (M : TangleDiagram Unit)

/-- Pieces next to a diagram of one line, their vertices and legs numbered. -/
def assemble (eV : ((pieceLine Q).stack M).V ≃ Fin t) (eL : ((pieceLine Q).stack M).L ≃ Fin s) :
    Diagram (Fin t) (Fin s) :=
  ((pieceLine Q).stack M).graph.map (halfEdgeEquiv eV eL)

variable (o : List (Fin n)) (τ : Fin Q.length → ℝ) (u : M.L → ℝ) (f : M.L → Fin n)

/-- The legs in the order of the circle through the strands. -/
def circleLegs : List ((pieceLine Q).stack M).L :=
  o.flatMap fun i => (mergedLegs Q M τ u).filter fun l => Sum.elim (pieceColour Q) f l = i

/-- The numbering of the legs follows the circle. -/
def IsPlaced (eL : ((pieceLine Q).stack M).L ≃ Fin s) : Prop :=
  (circleLegs Q M o τ u f).map eL = List.finRange s

variable {o} (hnd : o.Nodup) (hmem : ∀ i, i ∈ o)

include hnd in
theorem nodup_circleLegs : (circleLegs Q M o τ u f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, hnd.imp fun hij a ha hb => hij ?_⟩
  · exact ((mergedLegs_perm Q M τ u).nodup_iff.mpr (((pieceLine Q).stack M).legs_nodup ())).filter _
  · simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact ha.2.symm.trans hb.2

include hmem in
theorem mem_circleLegs (l : ((pieceLine Q).stack M).L) : l ∈ circleLegs Q M o τ u f := by
  obtain ⟨⟨⟩, h⟩ := ((pieceLine Q).stack M).legs_cover l
  exact List.mem_flatMap.mpr ⟨Sum.elim (pieceColour Q) f l, hmem _,
    List.mem_filter.mpr ⟨(mergedLegs_perm Q M τ u).mem_iff.mpr h, decide_eq_true rfl⟩⟩

include hnd hmem in
/-- Exactly one numbering follows given parameters. -/
theorem existsUnique_isPlaced (hs : Fintype.card ((pieceLine Q).stack M).L = s) :
    ∃! eL : ((pieceLine Q).stack M).L ≃ Fin s, IsPlaced Q M o τ u f eL := by
  classical
  set ℓ := circleLegs Q M o τ u f with hℓ
  let e := (nodup_circleLegs Q M τ u f hnd).getEquivOfForallMemList ℓ (mem_circleLegs Q M τ u f hmem)
  have hlen : ℓ.length = s := by rw [← hs, ← Fintype.card_congr e, Fintype.card_fin]
  let eL₀ := e.symm.trans (finCongr hlen)
  have h₀ : ℓ.map eL₀ = List.finRange s := by
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    have : e.symm (ℓ[i]'(by simpa using h₁)) = ⟨i, by simpa using h₁⟩ :=
      e.symm_apply_eq.mpr rfl
    simp [eL₀, this]
  refine ⟨eL₀, h₀, fun eL h => Equiv.ext fun l => ?_⟩
  exact List.map_inj_left.mp ((show ℓ.map eL = _ from h).trans h₀.symm) l
    (mem_circleLegs Q M τ u f hmem l)

variable (k : Type*) [Field k] [CharZero k]

/-- The class of a placed diagram is the closure of the lift. -/
theorem closedClass_assemble (eV : ((pieceLine Q).stack M).V ≃ Fin t)
    {eL : ((pieceLine Q).stack M).L ≃ Fin s} (h : IsPlaced Q M o τ u f eL) :
    (assemble Q M eV eL).closedClass k =
      circleJoin k hnd hmem (of k (fun _ : Fin n => SiteKind.interval)
        ((((pieceLine Q).stack M).setLegs () (mergedLegs Q M τ u)).liftLegs
          (Sum.elim (pieceColour Q) f))) := by
  have hl : (assemble Q M eV eL).IsLegLinked := fun v => by
    obtain ⟨l, hl⟩ := ((pieceLine Q).stack M).linked_leg (eV.symm v)
    exact ⟨eL l, by simpa [assemble] using hl.map_equiv eV eL⟩
  rw [Diagram.closedClass, dif_pos hl]
  refine Eq.trans ?_
    (FiniteTypeFoundations.joinSpace_of (isJoining_circle hmem hnd) _).symm
  refine of_iso ⟨eV, eL, rfl, fun _ => ?_⟩
  have e : (o.flatMap fun i => ((((pieceLine Q).stack M).setLegs () (mergedLegs Q M τ u)).liftLegs
      (Sum.elim (pieceColour Q) f)).legs i) = circleLegs Q M o τ u f :=
    List.flatMap_congr fun i _ => legs_liftLegs_setLegs _ (mergedLegs_perm Q M τ u) _ i
  refine SiteKind.SameLegs.of_eq _ ?_
  exact ((congrArg (List.map eL) e).trans h).symm

open Classical in
/-- **The placed diagrams add up to the closure of pieces times parallels.** -/
theorem sum_closedClass_assemble [NeZero n] (hτ : Monotone τ)
    (eV : ((pieceLine Q).stack M).V ≃ Fin t) (hs : Fintype.card ((pieceLine Q).stack M).L = s) :
    ∑ f : M.L → Fin n, ∑ eL : ((pieceLine Q).stack M).L ≃ Fin s,
        (if IsPlaced Q M o τ u f eL then (assemble Q M eV eL).closedClass k else 0) =
      circleJoin k hnd hmem ((Q.map fun P => of k _ P.diagram).prod *
        parallelStrands k n (of k (fun _ : Unit => SiteKind.interval) M)) := by
  rw [← sum_liftLegs_mergedLegs Q M k τ hτ u, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨eL, h, huniq⟩ := existsUnique_isPlaced Q M τ u f hnd hmem hs
  rw [Finset.sum_eq_single eL, if_pos h]
  · exact closedClass_assemble Q M τ u f hnd hmem k eV h
  · exact fun e _ he => if_neg fun h' => he (huniq e h')
  · exact fun h' => absurd (Finset.mem_univ eL) h'

end Jacobi.ThinRing

end

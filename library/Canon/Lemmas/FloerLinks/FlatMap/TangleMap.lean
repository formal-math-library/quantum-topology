/-
The maps of flat steps as tangle maps.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Transfer
import Canon.Lemmas.FloerLinks.TangleMaps.Basic

/-!
# Flat steps give tangle maps

A flat step is the same step in all surroundings of its two tangles, with the same piece in the
disc, so its flat map is made of a piece that makes chain maps whatever lies outside.

* `FloerLinks.IsFlatStep.isTangleMap`: the flat map of a step is a tangle map.
-/

namespace FloerLinks

open GlFoam FoamCat GlFoam.DrawnDiagram

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} [NeZero n] {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ}
  {C : ℝ × ℝ} {N : ℕ}

/-- A map with the components of the flat map of a step is made of the piece of any resolution. -/
theorem IsFlatStep.isLocalMapWith {E E' : DrawnDiagram} (h : IsFlatStep E E' U P C) {d : ℤ}
    {F : GradedChainMap N E E' d} {T : LocalTerm N} (hF : IsFlatMap U T F)
    (hcomp : ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r))
    {S : LocalTerm N} (hS₁ : S.coeff = 1) (hS₂ : S.dots = [])
    (hS : ∀ r, S.pieces = localPieces U (h.stepBetween r)) :
    IsLocalMapWith U E.numCrossings (fun _ _ => [S]) F := by
  obtain ⟨m, -, hm, -, -, -, -, hall⟩ := hF
  subst hm
  refine fun r r' => ⟨(hall r r').1, fun hrs => ?_⟩
  obtain rfl := (h.sameOuter_iff r r').1 hrs
  refine ⟨fun _ => h.stepBetween r, fun k => ?_, ?_⟩
  · rw [List.get_eq_getElem, List.getElem_singleton]
    exact isRealizedBy_of_localPieces S hS₂ (hS r) (h.isWallsOutside_stepBetween r)
      (isUndecorated_polygonStep _)
  · simp [hS₁, hcomp]

/-- **The flat map of a step is a tangle map.** -/
theorem IsFlatStep.isTangleMap (h : IsFlatStep D D' U P C) {d : ℤ}
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1))))
    {F : GradedChainMap N D D' d} {T : LocalTerm N} (hF : IsFlatMap U T F)
    (hcomp : ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r)) :
    TangleMaps.IsTangleMap U D.numCrossings F := by
  let r₀ : D.State := fun _ => 0
  let S : LocalTerm N := (1, localPieces U (h.stepBetween r₀), [])
  refine ⟨h.agree, fun _ _ => [S],
    h.isLocalMapWith hF hcomp rfl rfl fun r => h.localPieces_stepBetween_eq r₀ r,
    fun E E' m' hA hs hs' => ?_⟩
  obtain rfl : m' = E.numCrossings := by have := hs.2.1; omega
  have hcard : E'.numCrossings = E.numCrossings := by
    have := hs'.2.1; have := h.card; omega
  have h' : IsFlatStep E E' U P C := h.transfer hA hcard hs.1 hs'.1
  have hflow : ∀ i j, edgeFlow E (P i) (P j) = edgeFlow D (P i) (P j) := fun i j =>
    edgeFlow_eq_of_discSegments hA.2.2.2.2.2.1.2.1 h.agree.2.2.2.2.2.1.2.1 hs.1.symm
      (h.corner_mem i)
  obtain ⟨T', F', hF', hcomp'⟩ := h'.exists_isFlatMap (d := d) (N := N) (by simpa [hflow] using hd)
  refine ⟨F', h'.isLocalMapWith hF' hcomp' rfl rfl fun r => ?_⟩
  obtain ⟨hU, hint, hD, hD', hDu, hDu'⟩ := h.disc
  obtain ⟨-, -, hE, hE', hEu, hEu'⟩ := h'.disc
  exact (h.isPolygonShaped_stepBetween r₀).localPieces_congr (h'.isPolygonShaped_stepBetween r) hU
    (h.isClearOutside_both r₀).1 (h.isClearOutside_both r₀).2 (h'.isClearOutside_both r).1
    (h'.isClearOutside_both r).2
    (innerSegments_resolution_congr hU hint hDu hEu hs hD hE r₀ r fun i => by simp [innerState])
    (innerSegments_resolution_congr hU hint hDu' hEu' (m := D'.numCrossings) (m' := E'.numCrossings)
      (by rw [hcard, h.card]; exact hs') hD' hE' _ _ fun i => by simp [innerState])

end FloerLinks

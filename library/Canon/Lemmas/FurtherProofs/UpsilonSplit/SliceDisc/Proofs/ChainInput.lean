/-
The offset curves of compression data as input for systems of chains.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.LabelCount
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveData
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveRim

/-!
# Offset curves as input for chains

The curves of offset data are simple, their offsets are linked by the ordered entries of the
linking matrix, and there are heights for which chains over them pass the thin tori above.

## Main results

* `Knot.AlexanderOne.CutData.OffsetData.linking_orderedEntry`
* `Knot.AlexanderOne.CutData.OffsetData.exists_heights`
-/

open scoped Manifold
open Real Metric

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : CutData K}

namespace OffsetData

variable (C : D.OffsetData)

/-- The curves are simple in the angle. -/
theorem angle_eq_of_curve_eq (y : Option (Fin D.genus ⊕ Fin D.genus)) (s t : ℝ)
    (h : C.curve y s = C.curve y t) : (s : Real.Angle) = t := by
  obtain ⟨m, hm⟩ := C.injective y s t h
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by rw [hm]; ring⟩

/-- **Offsets link by the entry in their order.** -/
theorem linking_orderedEntry (y y' : Option (Fin D.genus ⊕ Fin D.genus)) (s s' : ℝ)
    (hs : |s| ≤ C.width) (hs' : |s'| ≤ C.width) (hne : s ≠ s') :
    curveLinkingNumber (fun t => C.curve y t + s • D.normal (C.curve y t))
        (fun t => C.curve y' t + s' • D.normal (C.curve y' t)) =
      Chain.orderedEntry (Chain.dummyExtend D.linking) s s' y y' := by
  have hW : ∀ x x', D.linkingExt x x' = Chain.dummyExtend D.linking x x' := fun x x' => by
    rcases x with _ | x <;> rcases x' with _ | x' <;> rfl
  rcases lt_or_gt_of_ne hne with h | h
  · rw [C.linking_lt y y' s s' hs hs' h, hW, Chain.orderedEntry, if_pos h]
  · rw [C.linking_gt y y' s s' hs hs' h, hW, Chain.orderedEntry, if_neg (not_lt.2 h.le)]

/-- **Heights for chains**: a base above the slope, below the pushed surface up to time one
half, and a raise that lifts the tops between the thin tori and the sphere. -/
theorem exists_heights : ∃ m A T δ : ℝ, 0 < A ∧ A < m ∧ 0 ≤ T ∧ 0 < δ ∧ m + A < C.floor ∧
    m + A / 2 < 3 / 4 * (1 - D.level) ∧
    1 - D.level + D.rimScale / 4 < m + A + T ∧ m + A + T + δ ≤ 1 := by
  have h0 := C.floor_pos
  have h1 := C.floor_le
  have hr0 := D.rimScale_pos
  have hr1 : D.rimScale ≤ D.level := min_le_left _ _
  exact ⟨C.floor / 2, C.floor / 4, 1 - D.level + D.rimScale / 2 - C.floor / 2 - C.floor / 4,
    D.rimScale / 4, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

end OffsetData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

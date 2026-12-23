/-
The darts of a circle along one of its sides.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Site
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Shells

/-!
# The darts of a circle along one of its sides

The darts that are reached along a side of a beta line are those of one orbit and the other ends of
their edges.  In the map of a transverse system a side of an upper circle passes all its crossings.

## Main results

* `FurtherProofs.BorderedSlides.exists_turn_zpow`: the darts of a side.
* `FurtherProofs.BorderedSlides.exists_mem_crossing_turn`: the crossings of a circle.
-/

open scoped Manifold ContDiff
open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap
open Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedSlides

section

variable {M : SquareMap} {x e : M.Dart}

/-- The darts of a side are on one orbit, up to the ends of their edges. -/
theorem exists_turn_zpow (hx : x ∈ M.side e) :
    ∃ i : ℤ, x = (turn M ^ i) e ∨ x = M.sB ((turn M ^ i) e) := by
  induction hx with
  | refl => exact ⟨0, .inl rfl⟩
  | tail _ hs ih =>
    obtain ⟨i, rfl | rfl⟩ := ih <;> rcases hs with rfl | rfl
    · exact ⟨i, .inr rfl⟩
    · exact ⟨i + 1, .inr (fA_turn_zpow i e)⟩
    · exact ⟨i, .inl (M.sB_sB _)⟩
    · refine ⟨i - 1, .inl ?_⟩
      have h := turn_zpow_add_one (i - 1) e
      rw [sub_add_cancel] at h
      rw [h, M.sB_sB, M.fA_fA]

/-- A side with a marked face has one on the orbit. -/
theorem exists_marked_turn_zpow (hx : x ∈ M.side e) (hm : M.marked x) :
    ∃ i : ℤ, M.marked ((turn M ^ i) e) := by
  obtain ⟨i, rfl | rfl⟩ := exists_turn_zpow hx
  exacts [⟨i, hm⟩, ⟨i, (M.marked_sB _).1 hm⟩]

/-- The crossings of a side are on the orbit. -/
theorem exists_mem_crossing (hx : x ∈ M.side e) : ∃ i : ℤ, x ∈ crossing ((turn M ^ i) e) := by
  obtain ⟨i, rfl | rfl⟩ := exists_turn_zpow hx
  · exact ⟨i, .inl rfl⟩
  · refine ⟨i - 1, .inr (.inl ?_)⟩
    rw [fA_turn_zpow, sub_add_cancel]

end

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- **A side of an upper circle passes all its crossings.** -/
theorem exists_mem_crossing_turn {x e : H.Dart} (h : (F.sideOf false x).1 = (F.sideOf false e).1) :
    ∃ i : ℤ, x ∈ crossing (M := F.toSquareMap) ((turn F.toSquareMap ^ i) e) := by
  obtain ⟨i, t, σ, v, hx⟩ := F.exists_dartAt false x
  obtain ⟨i', t', σ', v', he⟩ := F.exists_dartAt false e
  rw [hx.sideOf_eq, he.sideOf_eq] at h
  obtain rfl : i = i' := h
  by_cases hv : v = v'
  · exact exists_mem_crossing ((F.mem_side_toSquareMap_iff).2 (by
      rw [hx.sideOf_eq, he.sideOf_eq, hv]))
  · obtain ⟨i, hi⟩ := exists_mem_crossing (F.mem_side_toSquareMap_iff.2
      (show F.sideOf false (F.toSquareMap.fB x) = F.sideOf false e by
        rw [he.sideOf_eq, Bool.eq_not.2 (Ne.symm hv)]
        exact hx.flip_side.sideOf_eq))
    exact ⟨i, mem_crossing_comm.2 (crossing_fB (M := F.toSquareMap) x ▸ mem_crossing_comm.1 hi)⟩

end FurtherProofs.BorderedSlides

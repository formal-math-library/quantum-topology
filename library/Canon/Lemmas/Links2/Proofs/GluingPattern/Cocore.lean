import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPosition
import Canon.Published2.Handle.Cocore

/-!
# The cocore of a band

In the proofs the surface of a gluing pattern is a disc with open bands glued to it.  The cocore of
a band is the open segment across it, the union of the official cocores of the narrower closed
bands.

## Main result

* `Published2.Links.GluingPattern.cocore_eq`
-/

open Metric Set

namespace Published2.Links.GluingPattern

variable {n : ℕ} (P : Canon.GluingPattern n) (i : Fin n)

/-- **The cocore of a band.**  Let `φ` parametrise the `i`-th band, which is open and has width one,
by the height and the distance from the middle line.  The cocore of the band consists of the
official cocores of the closed bands in it. -/
theorem cocore_eq {φ : ℝ × ℝ → P.Surface}
    (hφ : ∀ w : Canon.handleBand, φ ((w : ℂ).im, (w : ℂ).re - 1 / 2) = P.bandMap (i, w)) :
    P.cocore i = ⋃ r < (1 / 2 : ℝ), Handle.cocore φ r := by
  ext x
  simp only [mem_iUnion, Handle.cocore]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := w.2.1
    refine ⟨|(w : ℂ).re - 1 / 2|, ?_, (0, (w : ℂ).re - 1 / 2), ⟨rfl, ?_⟩, ?_⟩
    · exact abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact mem_closedBall_zero_iff.2 le_rfl
    · exact (congrArg (fun s => φ (s, _)) hw).symm.trans (hφ w)
  · rintro ⟨r, hr, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    obtain rfl : s = 0 := hs
    have ht := abs_lt.1 ((mem_closedBall_zero_iff.1 ht).trans_lt hr)
    have hw : (⟨t + 1 / 2, 0⟩ : ℂ) ∈ Canon.handleBand :=
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num, by norm_num⟩
    exact ⟨⟨_, hw⟩, rfl, (hφ ⟨_, hw⟩).symm.trans
      (congrArg (fun t => φ (0, t)) (add_sub_cancel_right t _))⟩

end Published2.Links.GluingPattern

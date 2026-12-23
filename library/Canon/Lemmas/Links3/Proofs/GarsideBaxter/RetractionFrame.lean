import Canon.Lemmas.GarsideBaxter.Retraction.Words
import Canon.Published3.Garside.IntervalWord

/-!
# Words and increasing factorisations in a frame

A frame is a group with a length, an element `w` and an order of the elements of length one below
`w`. The retraction of the interval complex of `w` uses the words of the frame, which are the
official simplices of this complex, and the increasing factorisations of the elements below `w`,
which are the official ones.

## Main results

* `isWord_iff`: the words.
* `factors_eq_iff`: the increasing factorisations.
-/

namespace Published3.Links.RetractionFrame

open GarsideBaxter.Retraction

variable {W : Type*} [Group W] (F : Frame W)

/-- **The words of a frame** are the simplices of the interval complex. -/
theorem isWord_iff {L : List W} : F.IsWord L ↔ IsIntervalWord F.len F.w L :=
  ⟨fun h => ⟨h.1, fun _ hx => h.le_w hx, h.2.2, h.2.1⟩,
    fun h => ⟨h.ne_one, h.isLengthAdditive, h.prod_prefixLE⟩⟩

/-- **The increasing factorisation in a frame** of an element below `w` is the only increasing
factorisation of this element into elements of length one, ordered by their keys. -/
theorem factors_eq_iff {x : W} (hx : F.Le x F.w) {L : List W} :
    F.factors x = L ↔
      IsIncreasingFactorization F.len {t | F.len t = 1} (fun a b => F.key a < F.key b) x L := by
  have hsum {L : List W} (h : ∀ t ∈ L, F.len t = 1) : (L.map F.len).sum = L.length := by
    rw [List.map_congr_left (g := fun _ => 1) h]
    simp
  constructor
  · rintro rfl
    obtain ⟨⟨hp, ha, hn⟩, hs⟩ := F.factors_spec hx
    exact ⟨ha, hp, by rw [IsLengthAdditive, hp, hsum ha, hn], hs⟩
  · rintro ⟨ha, hp, hn, hs⟩
    exact F.factors_eq hx ⟨hp, ha, by rw [← hsum ha, ← hp]; exact hn.symm⟩ hs

end Published3.Links.RetractionFrame

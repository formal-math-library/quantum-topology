import Canon.Lemmas.Links2.Proofs.SlicedTangle.Layers
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Published2.LayeredTangle.Braid

/-!
# Diagrams of braid words

The proofs draw a braid word on a line of ends by one slice for each letter,
`Canon.SlicedTangle.braidSlices`. The official diagram `Published2.LayeredTangle.braid` of the word
has one layer for each letter. The layers of the slices are the official ones.

## Main results

* `Published2.Links.SlicedTangle.map_braidSlices`
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd BraidWord)
open Canon.SlicedTangle (Slice NoCoupon swapAt crossingAt braidEnds braidSlices getElem?_swapAt
  swapAt_append_left crossingAt_append_left)
open _root_.Braid (BraidGroup)

universe u w

variable {κ : Type u} {Λ : Type w} {n : ℕ}

/-- The labels below a letter are those above it with two neighbours exchanged. -/
theorem ofFn_comp_adjSwap (t : Fin n → Λ) (i : Fin (n - 1)) :
    List.ofFn (t ∘ BraidGroup.adjSwap n i) = swapAt (List.ofFn t) i := by
  have hi : (i : ℕ) + 1 < n := by omega
  refine List.ext_getElem? fun k => ?_
  rw [getElem?_swapAt _ _ _ (by simpa using hi)]
  by_cases hk : k < n
  · have : Equiv.swap (i : ℕ) (i + 1) k = BraidGroup.adjSwap n i ⟨k, hk⟩ := by
      simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    rw [this]
    simp [hk]
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [hk]

/-- **The two diagrams of a braid word agree.** The slices of a braid word on a line of ends are, as
layers, those of the official diagram. The strands have at the top the labels `t` of the ends of the
line above the slices. -/
theorem map_braidSlices {φ : TangleEnd κ ≃ Λ} (e : (Σ s t, NoCoupon κ s t) ≃ PEmpty.{1})
    {s : List (TangleEnd κ)} {w : BraidWord n} {t : Fin n → Λ}
    (h : (braidEnds s w).map φ = List.ofFn t) :
    (braidSlices s w).map (layerEquiv φ e) = LayeredTangle.braid t w := by
  induction w generalizing t with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨⟨i, hi⟩, o⟩ := l
    obtain ⟨p, a, b, q, rfl, hu⟩ : ∃ p a b q, p.length = i ∧ braidEnds s w = p ++ a :: b :: q := by
      have hn : (braidEnds s w).length = n := by simpa using congrArg List.length h
      have h₀ := List.drop_eq_getElem_cons (l := braidEnds s w) (i := i) (by omega)
      have h₁ := List.drop_eq_getElem_cons (l := braidEnds s w) (i := i + 1) (by omega)
      exact ⟨(braidEnds s w).take i, _, _, _, by simp at hn ⊢; omega,
        by rw [← h₁, ← h₀, List.take_append_drop]⟩
    have hs := swapAt_append_left p (a :: b :: q) 0
    have hc := crossingAt_append_left (Coupon := NoCoupon κ) p (a :: b :: q) 0 o
    rw [braidEnds, hu] at h
    rw [add_zero] at hs hc
    rw [hs] at h
    have hb : List.ofFn (t ∘ BraidGroup.adjSwap n ⟨p.length, hi⟩) = (braidEnds s w).map φ := by
      have := swapAt_append_left (p.map φ) (φ b :: φ a :: q.map φ) 0
      rw [ofFn_comp_adjSwap, ← h, hu]
      simpa [swapAt] using this
    have h₀ : t ⟨p.length, by omega⟩ = φ b := by
      have := congrArg (·[p.length]?) h
      simpa [swapAt, eq_comm, show p.length < n by omega] using this
    have h₁ : t ⟨p.length + 1, by omega⟩ = φ a := by
      have := congrArg (·[p.length + 1]?) h
      simpa [swapAt, eq_comm, show p.length + 1 < n by omega] using this
    rw [braidSlices, List.map_append, ih hb.symm, hu, hc, LayeredTangle.braid, ← h]
    simp [layerEquiv, pieceEquiv, h₀, h₁, swapAt, crossingAt, Slice.whisker, List.drop_append]

end Published2.Links.SlicedTangle

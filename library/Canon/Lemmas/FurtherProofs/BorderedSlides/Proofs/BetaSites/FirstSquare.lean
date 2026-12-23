/-
A square between two circles is a strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.FirstStrip

/-!
# The first square

An unmarked square between two beta circles is a strip.  If the first circle has at least three
crossings, then the strip gets a second face.

## Main results

* `FurtherProofs.BorderedSlides.isStrip_of_square`: a square is a strip.
* `FurtherProofs.BorderedSlides.IsStrip.not_sameFace_of_square`: it gets a second face.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice
open FurtherProofs.BorderedNice

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {onI onJ : M.Dart → Prop} {u : M.Dart}

/-- **A square between two beta circles is a strip.** -/
theorem isStrip_of_square (onI_sB : ∀ x, onI (M.sB x) ↔ onI x) (onI_fA : ∀ x, onI (M.fA x) ↔ onI x)
    (onJ_sB : ∀ x, onJ (M.sB x) ↔ onJ x) (onJ_fA : ∀ x, onJ (M.fA x) ↔ onJ x)
    (not_onI_fB : ∀ x, onI x → ¬ onI (M.fB x) ∧ ¬ onJ (M.fB x))
    (not_onJ_fB : ∀ x, onJ x → ¬ onI (M.fB x) ∧ ¬ onJ (M.fB x)) (not_onJ : ∀ x, onI x → ¬ onJ x)
    (hu : M.sB (M.sA u) = M.sA (M.sB u)) (hm : ¬ M.marked u) (hI : onI u) (hJ : onJ (M.sA u)) :
    IsStrip M (M.SameFace u) onI onJ u (M.sB u) where
  onI_sB := onI_sB
  onI_fA := onI_fA
  onJ_sB := onJ_sB
  onJ_fA := onJ_fA
  not_onI_fB := not_onI_fB
  not_onJ_fB := not_onJ_fB
  not_onJ := not_onJ
  inside_sA _ := sameFace_sA_right
  inside_sB _ := sameFace_sB_right
  not_marked _ hx := hx.marked_iff.not.1 hm
  onI_or_onJ x hx := by
    rcases eq_of_sameFace_of_square hu hx with rfl | rfl | rfl | rfl
    exacts [.inl hI, .inr hJ, .inl ((onI_sB _).2 hI), .inr (hu ▸ (onJ_sB _).2 hJ)]
  exists_side x hx := ⟨u, .refl, hx.symm⟩
  beyond x hx := .inr (eq_of_sameFace_of_square hu hx)
  inside_fst := .refl u
  onI_fst := hI
  onJ_fst := hJ
  mem_side := sB_mem_side u
  inside_snd := sameFace_sB u
  onI_snd := (onI_sB u).2 hI
  onJ_snd := hu ▸ (onJ_sB _).2 hJ

/-- **The strip of a square gets a second face** if the first circle has at least three crossings:
the finger that lengthens it does not come back to the square. -/
theorem IsStrip.not_sameFace_of_square {x : M.Dart}
    (hs : IsStrip M (M.SameFace (M.fA x)) onI onJ (M.fA x) (M.sB (M.fA x)))
    (hx : M.sB (M.sA (M.fA x)) = M.sA (M.sB (M.fA x))) (h3 : M.sB (M.fA (M.sB x)) ≠ M.fA x) :
    ¬ M.SameFace (M.fA x) x ∧ ¬ M.SameFace (M.fA x) (M.fA (M.sB x)) := by
  have key : ∀ y, onI y → M.SameFace (M.fA x) y → y = M.fA x ∨ y = M.sB (M.fA x) :=
    fun y hI hy => by
      rcases eq_of_sameFace_of_square hx hy with rfl | rfl | rfl | rfl
      exacts [.inl rfl, absurd hs.onJ_fst (hs.not_onJ _ hI), .inr rfl,
        absurd hs.onJ_snd (hs.not_onJ _ hI)]
  have hI : onI x := (hs.onI_fA x).1 hs.onI_fst
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rcases key _ hI e with e' | e'
    · simpa using congrArg M.parity e'
    · have e'' : M.sB x = M.fA x := (congrArg M.sB e').trans (M.sB_sB _)
      exact h3 (by rw [e'', M.fA_fA, e''])
  · rcases key _ ((hs.onI_fA _).2 ((hs.onI_sB _).2 hI)) e with e' | e'
    · exact M.sB_ne_self x (M.fA_injective e')
    · exact h3 (by rw [e', M.sB_sB])

end FurtherProofs.BorderedSlides

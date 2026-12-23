/-
The Kontsevich integral with marks, with all marks at the top or with one mark at the bottom.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigEnds

/-!
# The Kontsevich integral with marks at the ends of the strings

Let `N` be a string picture whose edges are numbered string after string.  If the first edge of
every string descends and all marks of a list stand at the top ends of strings, every
configuration of the Kontsevich integral with these marks is the diagram of the chords from the
strings of the marks to the extra strand `*`, stacked on the chord diagram of its word; so the
integral with these marks, seen through a linear functional, is the value of the functional on
these chords stacked on the part of the Kontsevich integral of `N` with the given number of
chords.  In the same way, for one mark at the bottom end of the last edge of a string, when
that edge descends, it is the value on that part stacked on the chord from the string to `*`.

## Main results

* `StringPicture.markedValue_of_isTopMark`: all marks at the top ends of strings.
* `StringPicture.markedValue_of_bot`: one mark at the bottom end of a string.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest stringLinkIntegral

namespace StringPicture

variable {m : ℕ} (N : StringPicture m)

/-- **All marks at the top.**  If the edges are numbered string after string and the first edge
of every string descends, the Kontsevich integral with `d` chords and with all marks at the top
ends of strings, seen through a linear functional, is the value of the functional on the chords
from the strings of the marks to `*`, in the order of the marks, stacked on the part of the
Kontsevich integral with `d` chords. -/
theorem markedValue_of_isTopMark (hmono : Monotone N.strand)
    (hfirst : ∀ e, N.IsFirst e → N.up e = false) (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (d : ℕ) {μ : List (Fin N.c × ℝ)} (hμ : ∀ x ∈ μ, N.IsTopMark x) :
    N.markedValue ℓ d μ = ℓ (TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
      (TangleSpace.of ℂ (starKinds m) (topDiagram (μ.map fun x => N.strand x.1)))
      (emb ℂ m (N.term d))) := by
  have key := N.markedValue_eq_apply_term ℓ d μ
    ((TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
      (TangleSpace.of ℂ (starKinds m) (topDiagram (μ.map fun x => N.strand x.1)))).comp
        (emb ℂ m)) ?_
  · rw [key, LinearMap.comp_apply]
  · intro w τ hw hτ ha
    rw [N.cfgClass_get_of_isTopMark hmono hfirst (fun j => (hw j).ne) hτ ha hμ,
      LinearMap.comp_apply]

/-- **One mark at the bottom.**  If the edges are numbered string after string and the last edge
of every string descends, the Kontsevich integral with `d` chords and with one mark at the
bottom end of the last edge `e` of a string, seen through a linear functional, is the value of
the functional on the part of the Kontsevich integral with `d` chords stacked on the chord from
the string of `e` to `*`. -/
theorem markedValue_of_bot (hmono : Monotone N.strand)
    (hlast : ∀ e, ¬ N.IsTip e → N.up e = false) (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (d : ℕ) {e : Fin N.c} (he : ¬ N.IsTip e) :
    N.markedValue ℓ d [(e, N.lo e)] = ℓ (TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
      (emb ℂ m (N.term d)) (strutClass ℂ m (N.strand e))) := by
  have key := N.markedValue_eq_apply_term ℓ d [(e, N.lo e)]
    (((TangleSpace.stack ℂ (starKinds m) (starKinds_free m)).flip
      (strutClass ℂ m (N.strand e))).comp (emb ℂ m)) ?_
  · rw [key, LinearMap.comp_apply, LinearMap.flip_apply]
  · intro w τ hw hτ ha
    rw [N.cfgClass_get_of_bot hmono (fun j => (hw j).ne) hτ ha he (hlast e he),
      LinearMap.comp_apply, LinearMap.flip_apply]

end StringPicture

end Milnor

end Kontsevich

end

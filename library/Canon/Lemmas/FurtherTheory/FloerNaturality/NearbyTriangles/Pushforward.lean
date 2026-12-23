/-
The image of a multi-diagram under an orientation preserving diffeomorphism of the surface.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward

/-!
# The image of a multi-diagram

An orientation preserving diffeomorphism `h` from the surface of a multi-diagram to a Riemann
surface, which need not be holomorphic, carries the circles and the basepoints to a multi-diagram
there.  Its pairs of families are the images of the pairs.

## Main results

* `FurtherTheory.FloerNaturality.imageDiagram`: the image diagram.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} (D : MultiDiagram N) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)

include D in
/-- Beside every family there is another one. -/
theorem exists_ne_index (i : Fin N) : ∃ j : Fin N, i ≠ j :=
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 D.two_le
  (exists_ne i).imp fun _ => Ne.symm

/-- The image of a multi-diagram under an orientation preserving diffeomorphism. -/
abbrev imageDiagram (hh : IsOrientationPreservingOn h univ) : MultiDiagram N where
  two_le := D.two_le
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := T
  isOfType := D.isOfType.of_homeomorph h.toHomeomorph
  curve i m := h ∘ D.curve i m
  w := h ∘ D.w
  curve_isSmoothEmbedding i m :=
    isSmoothEmbedding_comp_surfaceDiffeomorph h (D.curve_isSmoothEmbedding i m)
  curve_disjoint i m m' hne := by
    simpa only [range_comp] using
      (disjoint_image_iff (f := ⇑h) h.injective).2 (D.curve_disjoint i hne)
  transverse i j hij := ((D.pair i j hij).pushforward h hh).transverse
  no_triple_point i j l hij hjl hil m m' m'' := by
    have hinj : Injective ⇑h := h.injective
    rw [range_comp, range_comp, range_comp, ← image_inter hinj, ← image_inter hinj,
      D.no_triple_point i j l hij hjl hil m m' m'', image_empty]
  w_injective := h.injective.comp D.w_injective
  w_notMem m i := by
    simp only [range_comp, ← image_iUnion, comp_apply,
      (show Injective ⇑h from h.injective).mem_set_image]
    exact D.w_notMem m i
  component i := by
    obtain ⟨j, hij⟩ := exists_ne_index D i
    exact ((D.pair i j hij).pushforward h hh).lower_component

end FurtherTheory.FloerNaturality

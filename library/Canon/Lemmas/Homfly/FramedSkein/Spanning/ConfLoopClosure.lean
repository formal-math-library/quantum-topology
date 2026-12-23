/-
Loops of configurations of the half-plane as links decorating the longitude of the torus.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ConfLoop.Trans
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.WordLoop

/-!
# Closed braids from loops of configurations

A loop of configurations `(r, z)` of the half-plane is a loop of configurations of the circle
times the line at the angles `arctan (-r)`.  Homotopic loops give one element of the skein of the
torus, and a loop which reads a word gives the decoration of the longitude by the closed braid of
the word.

## Main results

* `Homfly.TorusLoop.isLoop_arctan`, `Homfly.TorusLoop.element_arctan_congr`.
* `Homfly.TorusLoop.element_eq_of_readsOn`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ}

/-- A loop of configurations of the half-plane is a loop of the torus at the angles
`arctan (-r)`. -/
theorem isLoop_arctan (hc : IsConfLoop π r z) :
    IsLoop π (fun k θ => Real.arctan (-(r k θ))) z where
  contDiff_y k := Real.contDiff_arctan.comp (hc.contDiff_r k).neg
  contDiff_h := hc.contDiff_z
  inj θ k l he hz := by
    refine hc.inj θ k l (neg_injective (Real.arctan_injective (eq_of_exp_eq he ?_))) hz
    have h1 := abs_lt.1 (abs_arctan_lt (-(r k θ)))
    have h2 := abs_lt.1 (abs_arctan_lt (-(r l θ)))
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  shift_y k θ := by rw [hc.shift_r]
  shift_h := hc.shift_z

variable {R : Type*} [CommRing R] {a c δ : R}

/-- Homotopic loops of configurations of the half-plane give one element of the torus. -/
theorem element_arctan_congr (hh : ConfHomotopic π r z r' z') (hc : IsConfLoop π r z)
    (hc' : IsConfLoop π r' z') :
    element a c δ (isLoop_arctan hc) = element a c δ (isLoop_arctan hc') := by
  obtain ⟨Y, Z, hY, hZ, hYZ, h0, h1, h2, h3⟩ := hh
  refine element_congr (loopClass_eq_of_homotopic
    ⟨fun u k θ => Real.arctan (-(Y u k θ)), Z,
      fun k => Real.contDiff_arctan.comp (hY k).neg, hZ,
      fun u hu => isLoop_arctan (hYZ u hu), ?_, h1, ?_, h3⟩ _ _)
  · funext k θ; simp [h0]
  · funext k θ; simp [h2]

/-- A loop which reads a word over a turn from the identical slots has the permutation of the
word as monodromy. -/
theorem perm_eq_of_readsOn (hc : IsConfLoop π r z) {w : List (Fin (n - 1) × Bool)}
    (h : ReadsOn r z w (Equiv.refl _) 0 (2 * Real.pi)) : π = strandPerm w := by
  ext k
  have h1 := ReadsOn.monodromy_eq hc h k
  have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) k
  rw [Equiv.refl_apply] at h1 h2
  rw [h1, h2]

/-- A loop which reads a word over a turn from the identical slots is the decoration of the
longitude by the closed braid of the word. -/
theorem element_eq_of_readsOn (hc : IsConfLoop π r z) {w : List (Fin (n - 1) × Bool)}
    (h : ReadsOn r z w (Equiv.refl _) 0 (2 * Real.pi)) :
    element a c δ (isLoop_arctan hc) =
      TorusAlgebra.decorate a c δ 1 (FramedAnnulus.closure a c δ w) := by
  obtain rfl := perm_eq_of_readsOn hc h
  obtain ⟨Φ, hΦ, hΦs, H⟩ :=
    ReadsOn.confHomotopic hc (isConfLoop_strandPos w) h (readsOn_strandPos w)
  rw [element_word]
  exact element_arctan_congr
    (H.trans (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm) hc
      (isConfLoop_strandPos w)

end Homfly.TorusLoop

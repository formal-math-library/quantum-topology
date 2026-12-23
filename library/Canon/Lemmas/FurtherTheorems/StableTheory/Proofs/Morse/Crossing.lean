/-
The levels below and above a saddle.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Saddle

/-!
# Crossing a saddle

The zero sets of a function which is raised and lowered by a bump at a saddle agree away from the
saddle.  The exchange of the radii at the saddle maps one to the other, off two spheres.
-/

open Set Function Metric Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {m p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {f : X → ℝ} {φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))} {e R r : ℝ} {x : X}

/-- The exchange of the radii in the ball of a chart, the identity elsewhere. -/
def cross (φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))) (R : ℝ) (x : X) : X :=
  open Classical in if x ∈ φ.source ∧ sizeSq (φ x) < R then φ.symm (swapRadii (φ x)) else x

theorem sizeSq_flipChart (x : X) : sizeSq (flipChart φ x) = sizeSq (φ x) :=
  add_comm _ _

theorem cross_flipChart (x : X) : cross (flipChart φ) R x = cross φ R x := by
  by_cases h : x ∈ φ.source ∧ sizeSq (φ x) < R
  · exact (if_pos ⟨h.1, sizeSq_flipChart x ▸ h.2⟩).trans (if_pos h).symm
  · exact (if_neg fun h' => h ⟨h'.1, sizeSq_flipChart x ▸ h'.2⟩).trans (if_neg h).symm

/-- Away from the saddle nothing changes. -/
theorem dent_eq_zero (hR : 0 < R) (hx : ¬ (x ∈ φ.source ∧ 3 * sizeSq (φ x) ≤ 2 * R)) :
    dent φ e R x = 0 := by
  by_cases hs : x ∈ φ.source
  · rw [dent, indicator_of_mem hs, profile_eq_zero hR]
    by_contra h'
    exact hx ⟨hs, by linarith⟩
  · exact indicator_of_notMem hs _

namespace IsSaddle

/-- The points of the lower level near the saddle are not on the second axis. -/
theorem fst_ne_zero (h : IsSaddle m f φ R) (he : 0 < e) (hx : x ∈ φ.source)
    (hf : f x + dent φ e R x = 0) : (φ x).1 ≠ 0 := fun h0 => by
  rw [h.apply_eq x hx, dent, indicator_of_mem hx, h0, norm_zero] at hf
  have h1 := profile_nonneg (R := R) (s := sizeSq (φ x)) he.le
  have h2 : ‖(φ x).2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(φ x).2‖]
  rw [sizeSq, h0, h2, norm_zero, profile_eq h.pos (by nlinarith [h.pos])] at hf
  linarith

/-- Off the first axis the exchange maps the lower level to the upper one, off the second axis. -/
theorem cross_spec (h : IsSaddle m f φ R) (he : 0 < e) (hf : f x + dent φ e R x = 0)
    (hx : ¬ (x ∈ φ.source ∧ sizeSq (φ x) < R ∧ (φ x).2 = 0)) :
    f (cross φ R x) - dent φ e R (cross φ R x) = 0 ∧
      ¬ (cross φ R x ∈ φ.source ∧ sizeSq (φ (cross φ R x)) < R ∧ (φ (cross φ R x)).1 = 0) ∧
        cross φ R (cross φ R x) = x := by
  by_cases hN : x ∈ φ.source ∧ sizeSq (φ x) < R
  · have h1 := h.fst_ne_zero he hN.1 hf
    have h2 : (φ x).2 ≠ 0 := fun h2 => hx ⟨hN.1, hN.2, h2⟩
    have h3 : sizeSq (swapRadii (φ x)) = sizeSq (φ x) := by
      rw [sizeSq, norm_swapRadii_fst h1, norm_swapRadii_snd h2, sizeSq, add_comm]
    have h4 : swapRadii (φ x) ∈ φ.target := h.mem_target _ (h3 ▸ hN.2)
    rw [show cross φ R x = φ.symm (swapRadii (φ x)) from if_pos hN]
    refine ⟨?_, fun h5 => ?_, ?_⟩
    · rw [h.apply_eq x hN.1, dent, indicator_of_mem hN.1] at hf
      rw [h.apply_symm h4, dent_symm h4, h3, norm_swapRadii_fst h1, norm_swapRadii_snd h2]
      linarith
    · have h6 := h5.2.2
      rw [φ.right_inv h4, ← norm_eq_zero, norm_swapRadii_fst h1, norm_eq_zero] at h6
      exact h2 h6
    · rw [cross, φ.right_inv h4, if_pos ⟨φ.map_target h4, h3 ▸ hN.2⟩, swapRadii_swapRadii h1 h2,
        φ.left_inv hN.1]
  · rw [show cross φ R x = x from if_neg hN]
    have h1 : dent φ e R x = 0 := dent_eq_zero h.pos fun h2 => hN ⟨h2.1, by linarith [h2.2, h.pos]⟩
    rw [h1] at hf ⊢
    exact ⟨by linarith, fun h2 => hN ⟨h2.1, h2.2.1⟩, if_neg hN⟩

/-- Off the second axis the exchange maps the upper level to the lower one, off the first axis. -/
theorem cross_spec' (h : IsSaddle m f φ R) (he : 0 < e) (hf : f x - dent φ e R x = 0)
    (hx : ¬ (x ∈ φ.source ∧ sizeSq (φ x) < R ∧ (φ x).1 = 0)) :
    f (cross φ R x) + dent φ e R (cross φ R x) = 0 ∧
      ¬ (cross φ R x ∈ φ.source ∧ sizeSq (φ (cross φ R x)) < R ∧ (φ (cross φ R x)).2 = 0) ∧
        cross φ R (cross φ R x) = x := by
  have h1 := h.flip.cross_spec (x := x) he (by rw [dent_flipChart]; linarith)
    (by rw [sizeSq_flipChart]; exact hx)
  rw [cross_flipChart, cross_flipChart, dent_flipChart, sizeSq_flipChart] at h1
  exact ⟨by linarith [h1.1], h1.2⟩

end IsSaddle

end FurtherTheorems.StableTheory

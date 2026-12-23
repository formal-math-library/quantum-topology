/-
Maps of a double torus which are given on the two tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceFrame

/-!
# Maps of a double torus

A map of a double torus is given by its values on the lower torus and on the upper one off squares
about the holes.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.exists_map`
-/

open scoped ContDiff Manifold Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The part of the ring off a square about the hole of the upper torus lies about the hole of the
lower one. -/
theorem abs_ringInversion_le {w : ℂ} (hw : w ∈ gluingRing) (hw' : 1 / 5 < max |w.re| |w.im|) :
    |(ringInversion w).re| ≤ 3 / 8 ∧ |(ringInversion w).im| ≤ 3 / 8 := by
  have h1 := sq_max_le_normSq w
  have h2 := normSq_pos_of_mem_gluingRing hw
  have h3 : max |(ringInversion w).re| |(ringInversion w).im| ≤ 3 / 8 := by
    rw [max_ringInversion, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨le_of_max_le_left h3, le_of_max_le_right h3⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R}

/-- Every point lies on the lower torus, or on the upper one off the squares about the holes. -/
theorem IsDoubleTorus.exists_eq_or (h : IsDoubleTorus J up low) (r : R) :
    (∃ z ∈ widePlane, up z = r) ∨ ∃ z ∈ holedPlane, low z = r := by
  rcases h.exists_productSheet_eq_or (fun _ => 1) (1, r) with ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩
  · exact Or.inl ⟨x.2, hx, congrArg Prod.snd h1⟩
  · exact Or.inr ⟨x.2, hx, congrArg Prod.snd h1⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {K : ModelWithCorners ℝ E' H'} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]

/-- **A map of a double torus** is given by its values on the lower torus and on the upper one off
squares about the holes. -/
theorem IsDoubleTorus.exists_map (h : IsDoubleTorus J up low) {F G : ℂ → Q}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) K ∞ F widePlane)
    (hF' : ∀ z ∈ widePlane, ∀ m n : ℤ, F (z + ⟨m, n⟩) = F z)
    (hG : ContMDiffOn 𝓘(ℝ, ℂ) K ∞ G holedPlane)
    (hG' : ∀ z ∈ holedPlane, ∀ m n : ℤ, G (z + ⟨m, n⟩) = G z)
    (hFG : ∀ w ∈ gluingRing, 1 / 5 < max |w.re| |w.im| → F w = G (ringInversion w)) :
    ∃ f : R → Q, ContMDiff J K ∞ f ∧ (∀ z ∈ widePlane, f (up z) = F z) ∧
      ∀ z ∈ holedPlane, f (low z) = G z := by
  classical
  have hup := fun z (hz : z ∈ widePlane) =>
    h.isHoledTorus_up.isLocalDiffeomorphAt z (widePlane_subset hz)
  have hlow := h.isHoledTorus_low.isLocalDiffeomorphAt
  have : Nonempty Q := ⟨G (1 / 2)⟩
  obtain ⟨f₁, h1, -, h2⟩ := exists_descend isOpen_widePlane hup hF (fun z hz z' hz' hzz' => by
    obtain ⟨m, n, rfl⟩ := (h.isHoledTorus_up.2 z z' (widePlane_subset hz)
      (widePlane_subset hz')).1 hzz'
    exact (hF' z hz m n).symm) fun _ => Classical.arbitrary Q
  obtain ⟨f₂, h3, -, h4⟩ := exists_descend isOpen_holedPlane hlow hG (fun z hz z' hz' hzz' => by
    obtain ⟨m, n, rfl⟩ := (h.isHoledTorus_low.2 z z' hz hz').1 hzz'
    exact (hG' z hz m n).symm) fun _ => Classical.arbitrary Q
  let f : R → Q := fun r => if r ∈ low '' holedPlane then f₂ r else f₁ r
  have h5 : ∀ z ∈ widePlane, f (up z) = f₁ (up z) := fun z hz => by
    by_cases hz' : up z ∈ low '' holedPlane
    · obtain ⟨ζ, hζ, h5⟩ := hz'
      obtain ⟨w, hw, m, n, m', n', h6, h7⟩ := (h.eq_iff z ζ (widePlane_subset hz) hζ).1 h5.symm
      have h8 : 1 / 5 < max |w.re| |w.im| := by
        have := hz m n
        rw [h6] at this
        simpa using this
      have h9 : w ∈ widePlane := fun a b => by
        have h9 := hz (m + a) (n + b)
        simp only [h6, Complex.add_re, Complex.add_im, Int.cast_add, add_sub_add_right_eq_sub,
          add_comm (m : ℝ), add_comm (n : ℝ)] at h9
        exact h9
      refine (if_pos ⟨ζ, hζ, h5⟩).trans ?_
      rw [← h5, h3 ζ hζ, h5, h1 z hz, h7, hG' _ (gluingRing_subset_holedPlane (ringInversion_mem hw)),
        ← hFG w hw h8, h6, hF' w h9]
    · exact if_neg hz'
  have h6 : ∀ z ∈ holedPlane, f (low z) = f₂ (low z) := fun z hz => if_pos ⟨z, hz, rfl⟩
  refine ⟨f, fun r => ?_, fun z hz => (h5 z hz).trans (h1 z hz), fun z hz =>
    (h6 z hz).trans (h3 z hz)⟩
  obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.exists_eq_or r
  · refine (h2 z hz).congr_of_eventuallyEq ?_
    filter_upwards [image_mem_nhds isOpen_widePlane hup hz]
    rintro _ ⟨z', hz', rfl⟩
    exact h5 z' hz'
  · refine (h4 z hz).congr_of_eventuallyEq ?_
    filter_upwards [image_mem_nhds isOpen_holedPlane hlow hz]
    rintro _ ⟨z', hz', rfl⟩
    exact h6 z' hz'

end FurtherProofs.PropertyP

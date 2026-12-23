/-
Strip surfaces in the language of shells.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.SplitCap
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Strip
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Motion
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Collar

/-!
# Strip surfaces in the shell

A strip surface is the product of a subset of the sphere with the shell, attached to a strip in the
sphere and a cap.  The surface that a strip makes out of a set in the course of time is a strip
surface, if the cap is collared.

## Main results

* `FurtherProofs.HaydenSundberg.stripSurface_eq`: strip surfaces.
* `FurtherProofs.HaydenSundberg.carries_attach_stripTrace`: the surface of a strip.
-/

open Set Metric Function Topology Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Strip surfaces** are attached surfaces. -/
theorem stripSurface_eq (K s : Set S3) (T : Set B4) :
    stripSurface (Subtype.val '' K) (Subtype.val '' s) (Subtype.val '' T) =
      Subtype.val '' attach (K ×ˢ univ) (spherePoint '' s ∪ T) := by
  rw [attach, image_union, stripSurface]
  congr 1
  · ext x
    constructor
    · rintro ⟨h1, h2, u, hu, hx⟩
      have h0 : ‖x‖ ≠ 0 := by linarith
      refine ⟨_, ⟨(u, ⟨2 - 2 * ‖x‖, by linarith, by linarith⟩), ⟨hu, mem_univ _⟩, rfl⟩, ?_⟩
      show (1 - (2 - 2 * ‖x‖) / 2) • (u : E4) = x
      rw [hx, show 1 - (2 - 2 * ‖x‖) / 2 = ‖x‖ by ring, smul_smul, mul_inv_cancel₀ h0, one_smul]
    · rintro ⟨_, ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩, rfl⟩
      have h0 := t.2.1
      have h1 := t.2.2
      have h2 := norm_shellPoint (u, t)
      refine ⟨by rw [h2]; linarith, by rw [h2]; linarith, u, hu, ?_⟩
      rw [h2]
      show (u : E4) = (1 - (t : ℝ) / 2)⁻¹ • (1 - (t : ℝ) / 2) • (u : E4)
      rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  · simp only [image_union, image_image]
    rfl

variable {β : S3 ≃ₜ S3} {T T' : Set B4}

/-- A part of the sphere may be added to a set. -/
theorem Carries.union (h : Carries β T T') (s : Set S3) :
    Carries β (spherePoint '' s ∪ T) (spherePoint '' (β '' s) ∪ T') := by
  obtain ⟨H, hH, hT⟩ := h
  refine ⟨H, hH, fun x => or_congr ⟨?_, ?_⟩ (hT x)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨β u, mem_image_of_mem β hu, (hH u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
    exact ⟨u, hu, H.injective ((hH u).trans h)⟩

/-- **The surface of a strip** is a strip surface. -/
theorem carries_attach_stripTrace {J : Set E3} {b : ℝ × ℝ → E3}
    (hT : IsCollared (stereoInv '' (J \ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪ b '' Icc (-1) 1 ×ˢ {-1, 1})) T) :
    Carries (Homeomorph.refl S3) (attach (shell (stripTrace J b)) T)
      (attach ((stereoInv '' J) ×ˢ univ)
        (spherePoint '' (stereoInv '' (b '' Icc (-1) 1 ×ˢ Icc (-1) 1)) ∪ T)) := by
  set s := b '' Icc (-1) 1 ×ˢ Icc (-1) 1
  set L := J \ s ∪ b '' Icc (-1) 1 ×ˢ {-1, 1}
  let B : Set (S3 × ℝ) := {p | p.2 = 0 ∧ p.1 ∈ stereoInv '' s} ∪ (stereoInv '' L) ×ˢ univ
  have h1 : shell (stripTrace J b) = stackSet ((stereoInv '' J) ×ˢ univ) B := by
    ext ⟨u, t⟩
    constructor
    · rintro ⟨x, rfl, ⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hx⟩⟩
      · exact .inl ⟨h, mem_image_of_mem _ hx, mem_univ _⟩
      · refine .inr ⟨h.ge, .inl ⟨?_, mem_image_of_mem _ hx⟩⟩
        change t = 1 / 2 at h
        show 2 * t - 1 = 0
        linarith
      · exact .inr ⟨h, .inr ⟨mem_image_of_mem _ hx, mem_univ _⟩⟩
    · rintro (⟨h, ⟨x, hx, rfl⟩, -⟩ | ⟨h, ⟨h', x, hx, rfl⟩ | ⟨⟨x, hx, rfl⟩, -⟩⟩)
      · exact ⟨x, rfl, .inl ⟨h, hx⟩⟩
      · refine ⟨x, rfl, .inr (.inl ⟨?_, hx⟩)⟩
        change 2 * t - 1 = 0 at h'
        show t = 1 / 2
        linarith
      · exact ⟨x, rfl, .inr (.inr ⟨h, hx⟩)⟩
  have h2 : attach B T = spherePoint '' (stereoInv '' s) ∪ attach ((stereoInv '' L) ×ˢ univ) T := by
    rw [attach, attach, ← union_assoc]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨u, t⟩, ⟨h, hu⟩ | h, rfl⟩
      · refine .inl ⟨u, hu, ?_⟩
        rw [spherePoint_eq_shellPoint, show t = 0 from Subtype.ext h]
      · exact .inr ⟨_, h, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨p, h, rfl⟩)
      · exact ⟨(u, 0), .inl ⟨rfl, hu⟩, (spherePoint_eq_shellPoint u).symm⟩
      · exact ⟨p, .inr h, rfl⟩
  have h3 := (hT.carries.union (stereoInv '' s)).attach_right ((stereoInv '' J) ×ˢ univ)
  rw [show (Homeomorph.refl S3) '' (stereoInv '' s) = stereoInv '' s from image_id _, ← h2] at h3
  rw [h1]
  exact ((carries_attach_stackSet _ _ _).trans h3).congr fun _ => rfl

end FurtherProofs.HaydenSundberg

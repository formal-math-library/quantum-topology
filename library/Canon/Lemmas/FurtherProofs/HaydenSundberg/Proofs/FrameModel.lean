/-
A frame of the knot `J` with its two bands in the plumbing model.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.StraightPosition
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.PolygonKnot
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ModelRun
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SquareFrame

/-!
# The knot `J` with its bands is the plumbing model

A frame of `J` shows the face of the two bands as a square, and a homeomorphism carries its knot to
the knot of the plumbing model and the two straight bands to the middles of the tops of the two
plumbed bands.

## Main results

* `FurtherProofs.HaydenSundberg.Plumbing.exists_frame_model`
-/

noncomputable section

open Set Diagram Knot Knot.HaydenSundberg Knot.PolygonChain PolyLink
open FurtherProofs.DiscPair

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The straight bands at their place in the model. -/
theorem place_mem_iff (x : EuclideanSpace ℝ (Fin 3)) :
    (place x ∈ firstShort ↔ x ∈ straightBand 0) ∧ (place x ∈ secondShort ↔ x ∈ straightBand 1) := by
  have h0 : x 2 + 2 = 3 ↔ x 2 = 1 := ⟨fun h => by linarith, fun h => by linarith⟩
  have h1 : x 2 + 2 = 2 ↔ x 2 = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
  have e0 : |(18 - x 0) / 6| = |(x 0 - 18) / 6| := by rw [← abs_neg]; congr 1; ring
  have e1 : |(x 1 - 22) / 6| = |(22 - x 1) / 6| := by rw [← abs_neg]; congr 1; ring
  constructor
  · show x 2 + 2 = 3 ∧ |(x 0 - 18) / 6| ≤ 1 ∧ |(22 - x 1) / 6| ≤ 1 / 2 ↔
      x 2 = 1 ∧ |(18 - x 0) / 6| ≤ 1 ∧ |(x 1 - 22) / 6| ≤ 1 / 2
    rw [h0, e0, e1]
  · show x 2 + 2 = 2 ∧ |(22 - x 1) / 6| ≤ 1 ∧ |(x 0 - 18) / 6| ≤ 1 / 2 ↔
      x 2 = 0 ∧ |(x 1 - 22) / 6| ≤ 1 ∧ |(x 0 - 18) / 6| ≤ 1 / 2
    rw [h1, e1]

/-- The straight bands lie in the box. -/
theorem straightBand_subset_bandBox (i : Fin 2) : straightBand i ⊆ bandBox := by
  intro x
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ : x 2 + 2 = 3 ∧ |(x 0 - 18) / 6| ≤ 1 ∧ |(22 - x 1) / 6| ≤ 1 / 2 :=
      (place_mem_iff x).1.2 h
    rw [abs_le] at h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3⟩ : x 2 + 2 = 2 ∧ |(22 - x 1) / 6| ≤ 1 ∧ |(x 0 - 18) / 6| ≤ 1 / 2 :=
      (place_mem_iff x).2.2 h
    rw [abs_le] at h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The knot `J` with its two bands is the plumbing model.** -/
theorem exists_frame_model : ∃ F : Frame knotCode, HasSquareFace F ∧
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ, h '' F.link.carrier = knot ∧
      h '' straightBand 0 = firstShort ∧ h '' straightBand 1 = secondShort := by
  obtain ⟨F, hF, h₁, hk₁, hb₁⟩ := exists_squareFrame
  obtain ⟨h₂, hk₂, hb₂⟩ := exists_homeomorph_knotPolygon
  obtain ⟨h₃, hk₃, hb₃⟩ := exists_homeomorph_modelPolygon
  have hband : ∀ i T, (∀ x, place x ∈ T ↔ x ∈ straightBand i) →
      ((h₁.symm.trans h₂).trans h₃) '' straightBand i = T := fun i T hT => by
    have h : ∀ x ∈ straightBand i, ((h₁.symm.trans h₂).trans h₃) x = place x := fun x hx => by
      have hx' := straightBand_subset_bandBox i hx
      show h₃ (h₂ (h₁.symm x)) = _
      rw [h₁.symm_apply_eq.2 (hb₁ x hx'.1 hx'.2.1).symm, hb₂ x hx', hb₃ x hx'.1 hx'.2.1 hx'.2.2]
    rw [image_congr h, ← place.image_preimage T]
    congr 1
    exact Set.ext fun x => (hT x).symm
  refine ⟨F, hF, (h₁.symm.trans h₂).trans h₃, ?_, hband 0 _ fun x => (place_mem_iff x).1,
    hband 1 _ fun x => (place_mem_iff x).2⟩
  rw [← hk₃, ← hk₂, ← hk₁, image_image, image_image]
  exact image_congr fun x _ => congrArg (fun y => h₃ (h₂ y)) (h₁.symm_apply_apply x)

end FurtherProofs.HaydenSundberg.Plumbing

end

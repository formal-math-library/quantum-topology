/-
The two balls of a cut of a straight admissible ball are straight and admissible.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Admissible
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Affine

/-!
# The balls of a cut

A cut at a level dividing a straight ball with admissible levels gives two straight balls with
admissible levels: the question is read in the chart of the cut, and the other ball is the upper
one of the flipped cut.

## Main results

* `HandleCalculus.Gamma4.Cut.Divides.isStraight_right`,
  `HandleCalculus.Gamma4.Cut.Divides.isStraight_left`
* `HandleCalculus.Gamma4.Cut.Divides.isAdmissible_right`,
  `HandleCalculus.Gamma4.Cut.Divides.isAdmissible_left`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.Cut

open Canon.Alexander (cylinder capBelow cutBox)

variable {A : Finset ℝ} {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)}

/-- The heights in the chart of a cut. -/
theorem symm_map_snd (c : Cut) (p : ℂ × ℝ) :
    (c.map.symm p).2 = -c.height / c.scale + c.scale⁻¹ * p.2 :=
  symm_snd_of_affine c.scale_ne_zero (fun _ => rfl) p

/-- The flipped cut is at the same levels. -/
theorem IsAt.flip (h : c.IsAt A) : c.flip.IsAt A :=
  ⟨h.1, fun a ha hne => by simpa [Cut.flip] using h.2 a ha hne⟩

/-- Levels read in the chart and carried back. -/
theorem image_levels (c : Cut) (A : Finset ℝ) :
    ((A.image fun z => -c.height / c.scale + c.scale⁻¹ * z).image
      fun z => c.height + c.scale * z) = A := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := A)]
  refine Finset.image_congr fun z _ => ?_
  simp only [comp_apply, id]
  field_simp [c.scale_ne_zero]
  ring

/-- A dividing cut in its own chart. -/
theorem Divides.exists_isHalf (h : c.Divides B B₁ B₂) (hc : c.IsAt A) :
    ∃ κ P Q, IsHalf (A.image fun z => -c.height / c.scale + c.scale⁻¹ * z) (c.map.symm '' B)
      (c.map.symm '' B₂) κ P Q := by
  obtain ⟨κ, P, Q, hs⟩ := h.exists_sides
  have hinj : Injective ⇑c.map := c.map.injective
  have hpre : ∀ X : Set (ℂ × ℝ), c.map.symm '' X = c.map ⁻¹' X :=
    fun X => c.map.toEquiv.image_symm_eq_preimage X
  have hfr : ∀ X : Set (ℂ × ℝ), frontier (c.map.symm '' X) = c.map ⁻¹' frontier X := fun X => by
    rw [← hpre]; exact (c.map.symm.toHomeomorph.image_frontier X).symm
  have hball : ∀ X, IsBall X → IsBall (c.map.symm '' X) := by
    rintro X ⟨φ, -, rfl⟩
    rw [← image_trans]
    exact isBall_image _
  have hboxeq : ∀ (R : Set (ℂ × ℝ)) (I : Set ℝ), R ∩ c.box κ = c.wall I →
      c.map ⁻¹' R ∩ cutBox κ = cylinder I := fun R I e => by
    have h' := congrArg (c.map ⁻¹' ·) e
    simpa only [preimage_inter, box, wall, hinj.preimage_image] using h'
  refine ⟨κ, c.map ⁻¹' P, c.map ⁻¹' Q, hball B hs.isBall, hball B₂ hs.isBall₂, hs.pos, ?_, ?_,
    hs.isCompact_upper.isClosed.preimage c.map.continuous,
    hs.isCompact_lower.isClosed.preimage c.map.continuous, hs.disjoint.preimage _,
    hs.isPreconnected_upper.preimage_of_isOpenMap hinj c.map.toHomeomorph.isOpenMap
      (fun p _ => c.map.surjective p),
    hboxeq P _ hs.upper_inter_box, hboxeq Q _ hs.lower_inter_box, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨c.height, hc.1, ?_⟩
    field_simp [c.scale_ne_zero]
    ring
  · intro a' ha' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    have hah : a ≠ c.height := fun e => hne (by rw [e]; field_simp [c.scale_ne_zero]; ring)
    rw [show -c.height / c.scale + c.scale⁻¹ * a = (a - c.height) / c.scale by ring, abs_div,
      lt_div_iff₀ (abs_pos.2 c.scale_ne_zero)]
    exact hc.2 a ha hah
  · rw [hfr, hs.frontier_eq, preimage_union, preimage_union, wall, hinj.preimage_image]
  · rw [hfr, hs.frontier_eq₂, preimage_union, hinj.preimage_image]

namespace Divides

/-- **The upper ball of a cut is straight.** -/
theorem isStraight_right (h : c.Divides B B₁ B₂) (hc : c.IsAt A) (hs : IsStraight A B) :
    IsStraight A B₂ := by
  obtain ⟨κ, P, Q, hh⟩ := h.exists_isHalf hc
  have hs' := hs.image_affine (inv_ne_zero c.scale_ne_zero) c.symm_map_snd fun _ _ _ => rfl
  have := (hh.isStraight hs').image_affine (L := c.map) c.scale_ne_zero (fun _ => rfl)
    fun _ _ _ => rfl
  rwa [c.image_levels, c.map.image_symm_image] at this

/-- The lower ball of a cut is straight. -/
theorem isStraight_left (h : c.Divides B B₁ B₂) (hc : c.IsAt A) (hs : IsStraight A B) :
    IsStraight A B₁ :=
  h.flip.isStraight_right hc.flip hs

/-- **The upper ball of a cut has admissible levels.** -/
theorem isAdmissible_right (h : c.Divides B B₁ B₂) (hc : c.IsAt A) (hs : IsStraight A B)
    (hadm : IsAdmissible A B) : IsAdmissible A B₂ := by
  obtain ⟨κ, P, Q, hh⟩ := h.exists_isHalf hc
  have hs' := hs.image_affine (inv_ne_zero c.scale_ne_zero) c.symm_map_snd fun _ _ _ => rfl
  have hadm' := hadm.image_affine (inv_ne_zero c.scale_ne_zero) c.symm_map_snd
  have := (hh.isAdmissible hs' hadm').image_affine (L := c.map) c.scale_ne_zero fun _ => rfl
  rwa [c.image_levels, c.map.image_symm_image] at this

/-- The lower ball of a cut has admissible levels. -/
theorem isAdmissible_left (h : c.Divides B B₁ B₂) (hc : c.IsAt A) (hs : IsStraight A B)
    (hadm : IsAdmissible A B) : IsAdmissible A B₁ :=
  h.flip.isAdmissible_right hc.flip hs hadm

end Divides

end HandleCalculus.Gamma4.Cut

end

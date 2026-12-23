/-
Spheres in space and the separation property: the notions of the proofs and of the library.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.Port.Knot.Alexander.Roundable
import Canon.Lemmas.Port.Knot.Alexander.Slicing
import Canon.Published2.KlineSphere
import Canon.Published3.Manifold.UnknottedSphere

/-!
# Spheres in space

The proof of the theorem of Alexander on spheres in space writes space as `ℂ × ℝ`. Its two
properties of a subset, to be the image of the round sphere under a diffeomorphism of space and to
be separated by each of its circles, are official notions.

## Main statements

* `Published2.Links.SphereInSpace.isRoundable_iff`: unknotted spheres.
* `Published2.Links.SphereInSpace.separatedByCircles_iff`: separation by circles.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Published2.Links.SphereInSpace

open FarFloer.Contact (spaceCoord)

/-- In the coordinates of three-space the round sphere of `ℂ × ℝ` is the unit sphere. -/
theorem image_sphere : spaceCoord '' sphere 0 1 = Port.Alexander.roundSphere := by
  have h (x : EuclideanSpace ℝ (Fin 3)) : Port.Alexander.sqNorm (spaceCoord x) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Port.Alexander.sqNorm, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs, ← sq]
    rfl
  refine (spaceCoord.toHomeomorph.toEquiv.image_eq_preimage_symm _).trans (Set.ext fun p => ?_)
  obtain ⟨x, rfl⟩ := spaceCoord.surjective p
  change spaceCoord.symm (spaceCoord x) ∈ sphere 0 1 ↔ Port.Alexander.sqNorm (spaceCoord x) = 1
  rw [spaceCoord.symm_apply_apply, h, mem_sphere_zero_iff_norm,
    pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]

/-- A subset of `ℂ × ℝ` is roundable in the sense of the proofs exactly when it is an official
unknotted sphere, in the coordinates `(x, y, t) ↦ (x + i y, t)` of three-space. -/
theorem isRoundable_iff {S : Set (ℂ × ℝ)} :
    Port.Alexander.IsRoundable S ↔ Published3.IsUnknottedSphere (spaceCoord ⁻¹' S) := by
  let L := spaceCoord.toDiffeomorph
  constructor
  · rintro ⟨Φ, rfl⟩
    refine ⟨(L.trans Φ).trans L.symm, ?_⟩
    change (L.symm ∘ Φ ∘ spaceCoord) '' sphere 0 1 = _
    rw [image_comp, image_comp, image_sphere]
    exact L.symm.toEquiv.image_eq_preimage_symm _
  · rintro ⟨φ, hφ⟩
    refine ⟨(L.symm.trans φ).trans L, ?_⟩
    change (spaceCoord ∘ φ ∘ L.symm) '' Port.Alexander.roundSphere = _
    rw [← image_sphere, ← image_comp, Function.comp_assoc, Function.comp_assoc,
      show L.symm ∘ spaceCoord = id from funext L.symm_apply_apply, Function.comp_id, image_comp,
      hφ, image_preimage_eq _ spaceCoord.surjective]

/-- A subset of `ℂ × ℝ` is separated by its circles in the sense of the proofs exactly when it is so
in the official sense, as a space. -/
theorem separatedByCircles_iff {S : Set (ℂ × ℝ)} :
    Port.Alexander.SeparatedByCircles S ↔ KlineSphere.SeparatedByCurves S := by
  classical
  have key (C : Set S) : IsPreconnected Cᶜ ↔ IsPreconnected (S \ Subtype.val '' C) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, image_compl_eq_range_sdiff_image
      Subtype.val_injective, Subtype.range_coe]
  have hc : Continuous fun z : sphere (0 : ℂ) 1 => (⟨z, z.2⟩ : Circle) := continuous_id
  constructor
  · rintro h _ ⟨γ, hγ, rfl⟩
    let g : ℂ → ℂ × ℝ := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then γ ⟨z, hz⟩ else 0
    have hg (z : sphere (0 : ℂ) 1) : g z = γ ⟨z, z.2⟩ := dif_pos z.2
    have hgS : g '' sphere 0 1 = Subtype.val '' range γ := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, mem_range_self _, (hg ⟨z, hz⟩).symm⟩
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, c.2, hg ⟨c, c.2⟩⟩
    rw [key, ← hgS]
    refine h g ?_ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (hγ.continuous.comp hc)).congr fun z => (hg z).symm
    · intro z hz w hw hzw
      rw [hg ⟨z, hz⟩, hg ⟨w, hw⟩] at hzw
      exact congrArg Subtype.val (hγ.injective (Subtype.ext hzw))
    · rw [hgS]
      exact Subtype.coe_image_subset S _
  · intro h γ hγ hi hS
    let g : Circle → S := fun c => ⟨γ c, hS ⟨c, c.2, rfl⟩⟩
    have hg : IsEmbedding g := by
      refine (Continuous.isClosedEmbedding ?_ fun c d hcd => Circle.ext (hi c.2 d.2
        (congrArg Subtype.val hcd))).isEmbedding
      exact (continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk _
    have hgS : γ '' sphere 0 1 = Subtype.val '' range g := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, c.2, rfl⟩
    rw [hgS, ← key]
    exact h _ ⟨g, hg, rfl⟩

end Published2.Links.SphereInSpace

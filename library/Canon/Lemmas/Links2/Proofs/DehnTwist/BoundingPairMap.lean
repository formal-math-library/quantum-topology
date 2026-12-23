import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.Links2.Proofs.DehnTwist.Core
import Canon.Lemmas.Links2.Proofs.DehnTwist.Power
import Canon.Published2.DehnTwist.BoundingPair

/-!
# Bounding pair maps

A bounding pair of the proofs consists of two open bands around two curves that together bound a
subsurface, possibly with marked points in it. In an official one the bands are closed, and the two
curves must not be isotopic off the marked points. Where both notions apply, the bounding pair maps
are equal.

## Main definitions

* `Published2.Links.DehnTwist.closedPair`: the closed parts of the bands, as an official pair.

## Main results

* `Published2.Links.DehnTwist.map_closedPair`: the bounding pair maps agree.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand BoundingPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S} {h : ℕ} {a b e : ℝ × ℝ → S}

omit [FiniteDimensional ℝ E] in
/-- The closed part of an open band lies in the band. -/
theorem range_middleBand_subset (he : Canon.IsAnnularBand I e) :
    range (middleBand he) ⊆ range e := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
  have h := middleBand_apply he (t / (2 * Real.pi)) p.2
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht] at h
  exact h ▸ mem_range_self _

/-- The closed part of a positive open band preserves the orientation. -/
theorem preserves_middleBand (he : Canon.IsAnnularBand I e)
    (hpos : Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o.toOther e) :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o
      (middleBand he) := by
  obtain ⟨k, -, -, hk, hke⟩ := Surface.exists_annulus_of_band o he hpos
  have : k = middleBand he := funext fun p => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    have h := (hke (t / (2 * Real.pi)) p.2).trans (middleBand_apply he _ _).symm
    rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht] at h
  exact this ▸ hk

/-- A bounding pair of the proofs whose curves are a bounding pair in the official sense, as an
official one: the bands are cut off at a finite height. -/
def closedPair (hab : Canon.IsBoundingPair o.toOther P h a b)
    (hS : Surface.IsBoundingPair (Subtype.val ⁻¹' Canon.Band.core a : Set ↥Pᶜ)
      (Subtype.val ⁻¹' Canon.Band.core b)) : BoundingPair o P where
  first := middleBand hab.isBand_left
  second := middleBand hab.isBand_right
  isBoundingPair := by rwa [← core_eq_range_core, ← core_eq_range_core]
  preserves_first := preserves_middleBand _ hab.isPositive_left
  preserves_second := preserves_middleBand _ hab.isPositive_right
  disjoint_first := hab.disjoint_left_marked.mono_left (range_middleBand_subset _)
  disjoint_second := hab.disjoint_right_marked.mono_left (range_middleBand_subset _)

/-- **The bounding pair map of the proofs is the official one**, for a bounding pair in both senses
and the angle function of the proofs. -/
theorem map_closedPair [I.Boundaryless] (hab : Canon.IsBoundingPair o.toOther P h a b)
    (hS : Surface.IsBoundingPair (Subtype.val ⁻¹' Canon.Band.core a : Set ↥Pᶜ)
      (Subtype.val ⁻¹' Canon.Band.core b)) :
    Surface.diffeoGroupEquivOther o P ((closedPair hab hS).map stepProfile) = hab.map := by
  refine Subtype.ext ?_
  change (middleBand hab.isBand_left).twist stepProfile 1 *
      ((middleBand hab.isBand_right).twist stepProfile 1)⁻¹ =
    Canon.Band.twistHomeomorph hab.isBand_left 1 * Canon.Band.twistHomeomorph hab.isBand_right (-1)
  rw [← twistHomeomorph_eq, ← twistHomeomorph_eq]
  rfl

end Published2.Links.DehnTwist

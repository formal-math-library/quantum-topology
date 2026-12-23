/-
Homeomorphisms between discs with a row of holes, and their standard stars.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.FurtherTheory.GraphMarking.Legs
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartModels
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StarsBelow
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Legs

/-!
# Standard stars in other charts

A homeomorphism between discs with a row of holes which keeps the lower half carries the standard
star to a star in the lower half.  So, after an isotopy in the disc with holes, it carries the
standard star to the standard star.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRowMap.image_vertices`: lowest points correspond.
* `FurtherTheorems.MaximalMarkings.IsRowMap.exists_standardStar`: standard stars correspond.
-/

open Metric Set Jordan Surface.Planar FurtherTheory BordismPresentation

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {R R' : ℝ} {a a' : Finset ℂ} {ρ : ℂ → ℂ} {p q v v' : ℂ}

/-- A circle contains one lowest point only. -/
theorem IsRowDisc.eq_of_mem_circle (h : IsRowDisc R a) {K : Set ℂ} (hK : K ∈ circles R a)
    (hp : p ∈ vertices R a) (hq : q ∈ vertices R a) (hpK : p ∈ K) (hqK : q ∈ K) : p = q := by
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have hR : ‖-R * Complex.I‖ = R := by simp [abs_of_pos (one_half_pos.trans h.half_lt)]
  obtain ⟨w, hw⟩ : ∃ w, ∀ p ∈ vertices R a, p ∈ K → p = w := by
    rcases hK with rfl | ⟨c, hc, rfl⟩
    · refine ⟨-R * Complex.I, fun p hp hpK => hp.resolve_right ?_⟩
      rintro ⟨b, hb, rfl⟩
      have := norm_sub_le b (Complex.I / 2)
      rw [mem_sphere_zero_iff_norm.1 hpK] at this
      linarith [(h.mem b hb).2]
    · refine ⟨c - Complex.I / 2, fun p hp hpK => ?_⟩
      have hpc := mem_sphere_iff_norm.1 hpK
      rcases hp with rfl | ⟨b, hb, rfl⟩
      · have := norm_sub_norm_le (-R * Complex.I) c
        linarith [(h.mem c hc).2]
      · by_cases hbc : b = c
        · rw [hbc]
        have h1 : 1 < dist b c := h.pairwise hb hc hbc
        have h2 := norm_add_le (b - Complex.I / 2 - c) (Complex.I / 2)
        rw [sub_right_comm, sub_add_cancel, ← dist_eq_norm, sub_right_comm, hpc] at h2
        linarith
  exact (hw p hp hpK).trans (hw q hq hqK).symm

/-- A homeomorphism between discs with a row of holes exchanges their lowest points. -/
theorem IsRowMap.image_vertices (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a')
    (h : IsRowDisc R a) : ρ '' vertices R' a' = vertices R a := by
  refine hρ.mapsTo_vertices.image_subset.antisymm fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := hρ.bijOn.surjOn (vertices_subset_holedDisc h.mem h.half_lt hw)
  obtain ⟨K, hK, hzK⟩ := (Markings.mem_openHoledDisc_or_mem_circle hz).resolve_left fun hzo =>
    (vertex_bounds h.mem h.half_lt hw).2.2 (hρ.bijOn_open.mapsTo hzo)
  obtain ⟨p, hp, hpK⟩ : ∃ p ∈ vertices R' a', p ∈ K := by
    rcases hK with rfl | ⟨b, hb, rfl⟩
    · exact ⟨_, mem_insert _ _, by simp [abs_of_pos (one_half_pos.trans h'.half_lt)]⟩
    · exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hb), by simp⟩
  exact ⟨p, hp, h.eq_of_mem_circle (hρ.image_mem_circles K hK) (hρ.mapsTo_vertices hp) hw
    (mem_image_of_mem ρ hpK) (mem_image_of_mem ρ hzK)⟩

/-- The standard star is a star in the lower half. -/
theorem IsRowDisc.isLowerStar (h : IsRowDisc R a) (hv : ‖v‖ < R) (hv' : v.im < -1 / 2) :
    IsLowerStar R a (segment ℝ v) v := by
  have hb := fun p hp => vertex_bounds (p := p) h.mem h.half_lt hp
  refine ⟨fun p hp => isArc_segment fun e => (hb p hp).2.2 (e ▸ vertex_mem h.mem hv hv'),
    fun p hp z hz => ⟨segment_sdiff_subset h.mem hv hv' hp hz, ?_⟩,
    fun p hp q hq => FurtherNotions.LegoGraph.segment_inter_segment h.mem hv hv' hp hq⟩
  exact (convex_halfSpace_im_le 0).segment_subset (show v.im ≤ 0 by linarith)
    (show p.im ≤ 0 by linarith [(hb p hp).1]) hz.1

/-- A homeomorphism between discs with a row of holes which keeps the lower half carries stars in
the lower half to such stars. -/
theorem IsLowerStar.exists_image {A : ℂ → Set ℂ} (hA : IsLowerStar R' a' A p)
    (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a') (h : IsRowDisc R a) :
    ∃ B, IsLowerStar R a B (ρ p) ∧ ∀ w ∈ vertices R' a', B (ρ w) = ρ '' A w := by
  have hv := vertices_subset_holedDisc h'.mem h'.half_lt
  have hsub : ∀ w ∈ vertices R' a', A w ⊆ holedDisc R' a' := fun w hw z hz => by
    by_cases e : z = w
    exacts [e ▸ hv hw, openHoledDisc_subset _ _ (hA.subset w hw ⟨hz, e⟩).1]
  have hi := hρ.bijOn.injOn
  have hg : LeftInvOn (Function.invFunOn ρ (vertices R' a')) ρ (vertices R' a') :=
    (hi.mono hv).leftInvOn_invFunOn
  refine ⟨fun w => ρ '' A (Function.invFunOn ρ (vertices R' a') w), ⟨?_, ?_, ?_⟩,
    fun w hw => congrArg (fun w => ρ '' A w) (hg hw)⟩ <;>
    rw [← hρ.image_vertices h' h, forall_mem_image]
  · intro w hw
    rw [hg hw]
    exact (hA.isArc w hw).image (hρ.continuousOn.mono (hsub w hw)) (hi.mono (hsub w hw))
  · rintro w hw _ ⟨⟨z, hz, rfl⟩, hne⟩
    rw [hg hw] at hz
    obtain ⟨h1, h2⟩ := hA.subset w hw ⟨hz, fun e => hne (congrArg ρ e)⟩
    exact ⟨hρ.bijOn_open.mapsTo h1, (hρ.im_nonpos_iff z (hsub w hw hz)).2 h2⟩
  · intro w hw
    rw [forall_mem_image]
    intro w' hw' hne
    rw [hg hw, hg hw', ← hi.image_inter (hsub w hw) (hsub w' hw'),
      hA.inter_eq w hw w' hw' fun e => hne (congrArg ρ e), image_singleton]

/-- **Standard stars correspond** up to an isotopy. -/
theorem IsRowMap.exists_standardStar (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a')
    (h : IsRowDisc R a) (hv : ‖v‖ < R) (hvi : v.im < -1 / 2) (hv' : ‖v'‖ < R')
    (hvi' : v'.im < -1 / 2) :
    ∃ u : ℂ ≃ₜ ℂ, Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1 ∧
      ∀ p ∈ vertices R' a', u '' (ρ '' segment ℝ v' p) = segment ℝ v (ρ p) := by
  obtain ⟨B, hB, hBρ⟩ := (h'.isLowerStar hv' hvi').exists_image hρ h' h
  obtain ⟨u, hu, hus⟩ := hB.exists_isotopicThrough h (h.isLowerStar hv hvi)
  exact ⟨u, hu, fun p hp => by rw [← hBρ p hp, hus _ (hρ.mapsTo_vertices hp)]⟩

end FurtherTheorems.MaximalMarkings

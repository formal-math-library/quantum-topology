/-
A map that keeps a subdomain moves points no farther in the larger domain.
-/
import Canon.Lemmas.Kleinian.Gluing.Curves
import Canon.Lemmas.Kleinian.Gluing.JoinSetting
import Canon.Lemmas.Kleinian.Univalent.HalfPlane

/-!
# From a subdomain to the domain

Two charts in the half plane of a domain and of a subdomain of it read a map of the plane that
keeps both as two maps of the half plane.  By the lemma of Schwarz the one read in the domain
moves each point of the subdomain no farther than the one read in the subdomain, so it has no
larger infimal displacement: a curve that passes to the larger domain is no longer and no farther.

## Main results

* `Kleinian.Gluing.exists_dist_le_of_image_subset`: distances.
* `Kleinian.Gluing.dist_le_of_intertwined`: displacements.
* `Kleinian.Gluing.infDisplacement_le_of_intertwined`: infimal displacements.
-/

open Complex Metric Set UpperHalfPlane Kleinian.Univalent

noncomputable section

namespace Kleinian.Gluing

variable {h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
  (hhi : InjOn h {z : ℂ | 0 < z.im}) (hk : DifferentiableOn ℂ k {z : ℂ | 0 < z.im})
  (hki : InjOn k {z : ℂ | 0 < z.im})
  (hsub : k '' {z : ℂ | 0 < z.im} ⊆ h '' {z : ℂ | 0 < z.im})

include hh hhi hk hki hsub

/-- **Distances do not grow.**  Two points of the subdomain are no farther apart in the domain. -/
theorem exists_dist_le_of_image_subset {σ τ : ℍ} (he : k σ = h τ) (σ' : ℍ) :
    ∃ τ' : ℍ, h τ' = k σ' ∧ dist τ τ' ≤ dist σ σ' := by
  obtain ⟨hf, hfi, -⟩ := comp_discChart hh hhi τ
  obtain ⟨hg, -, -⟩ := comp_discChart hk hki σ
  have himg : ∀ (f : ℂ → ℂ) (p : ℍ), (f ∘ discChart p) '' ball 0 1 = f '' {z : ℂ | 0 < z.im} := by
    intro f p
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, mapsTo_discChart p hu, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨discCoord p ⟨z, hz⟩, discCoord_mem_ball _ _, congrArg f (discChart_discCoord p ⟨z, hz⟩)⟩
  obtain ⟨v, hv, hvk⟩ := exists_eq_of_image_subset hf hfi hg
    (by simp [discChart_zero, he]) (by rw [himg, himg]; exact hsub)
    (u := discCoord σ σ') (mem_ball_zero_iff.1 (discCoord_mem_ball σ σ'))
  have hv1 : v ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (hv.trans_lt (mem_ball_zero_iff.1 (discCoord_mem_ball σ σ')))
  refine ⟨⟨discChart τ v, mapsTo_discChart τ hv1⟩, ?_, ?_⟩
  · simpa [discChart_discCoord] using hvk
  · rw [← discCoord_discChart τ hv1, norm_discCoord, norm_discCoord] at hv
    rw [dist_comm, dist_comm σ]
    by_contra hlt
    have := (Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).2 hv
    rw [Real.artanh_tanh, Real.artanh_tanh] at this
    linarith [not_le.1 hlt]

variable {T : ℂ → ℂ} {actU actV : ℍ → ℍ} (hU : ∀ w : ℍ, T (k w) = k (actU w))
  (hV : ∀ w : ℍ, T (h w) = h (actV w))

include hU hV

/-- **No farther.**  A point of the subdomain is moved no farther in the domain. -/
theorem dist_le_of_intertwined {σ τ : ℍ} (he : k σ = h τ) :
    dist τ (actV τ) ≤ dist σ (actU σ) := by
  obtain ⟨τ', hτ', hd⟩ := exists_dist_le_of_image_subset hh hhi hk hki hsub he (actU σ)
  rw [← hU, he, hV] at hτ'
  rwa [show τ' = actV τ from UpperHalfPlane.ext (hhi τ'.im_pos (actV τ).im_pos hτ')] at hd

/-- **No longer.**  The infimal displacement in the domain is at most that in the subdomain. -/
theorem infDisplacement_le_of_intertwined : infDisplacement actV ≤ infDisplacement actU := by
  refine le_ciInf fun σ => ?_
  obtain ⟨z, hz, hzσ⟩ := hsub (mem_image_of_mem k σ.im_pos)
  exact (infDisplacement_le actV ⟨z, hz⟩).trans
    (dist_le_of_intertwined hh hhi hk hki hsub hU hV hzσ.symm)

end Kleinian.Gluing

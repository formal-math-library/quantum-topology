/-
Homeomorphisms of a disc with holes which permute the legs of a star.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.FurtherTheory.GraphMarking.Legs
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StarsBelow
import Canon.Lemmas.Topology.LocalDegreeConj
import Canon.Lemmas.Topology.RayOrder

/-!
# The legs of a star and orientation

A map of a disc with holes which preserves orientation and carries the legs of a star in the lower
half to those of another one keeps their cyclic order.  So it keeps all the lowest points of the
circles if it keeps one.

## Main result

* `FurtherTheorems.MaximalMarkings.IsLowerStar.eq_of_image`
-/

open Metric Set Jordan Surface.Planar FurtherTheory
open scoped Topology

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {R : ℝ} {a : Finset ℂ} {L L' : ℂ → Set ℂ} {p p' : ℂ} {ρ : ℂ → ℂ}

/-- **Maps which permute the legs of a star.**  If such a map preserves orientation and keeps one of
the lowest points of the circles, then it keeps them all. -/
theorem IsLowerStar.eq_of_image (h : IsRowDisc R a) (hL : IsLowerStar R a L p)
    (hL' : IsLowerStar R a L' p') (hi : InjOn ρ (holedDisc R a))
    (ho : IsOrientationPreservingAt ρ p) (hv : MapsTo ρ (vertices R a) (vertices R a))
    (hρ : ∀ v ∈ vertices R a, ρ '' L v = L' (ρ v)) {v₀ v : ℂ} (hv₀ : v₀ ∈ vertices R a)
    (h₀ : ρ v₀ = v₀) (hva : v ∈ vertices R a) : ρ v = v := by
  by_cases hne : v = v₀
  · rw [hne, h₀]
  obtain ⟨u, hu, huL⟩ := hL'.exists_isotopicThrough h hL
  obtain ⟨T, hTU, hT, hvT⟩ := exists_lowerCell h
  obtain ⟨G, hG, hGL⟩ := hL.exists_homeomorph hT hvT
  let H : ℂ ≃ₜ ℂ := G.trans T
  have hT1 : ∀ w ∈ vertices R a, ‖T.symm w‖ = 1 := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hvT hw
    rw [T.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.1 hz
  have hD := vertices_subset_holedDisc h.mem h.half_lt
  have hLD : ∀ w ∈ vertices R a, L w ⊆ holedDisc R a := fun w hw z hz => by
    by_cases hzw : z = w
    · exact hzw ▸ hD hw
    · exact BordismPresentation.openHoledDisc_subset R a (hL.subset w hw ⟨hz, hzw⟩).1
  -- in the coordinate `H` the legs are radii
  have hray : ∀ w ∈ vertices R a, ∀ z, ‖z‖ ≤ 1 → (z = ‖z‖ * T.symm w ↔ H z ∈ L w) := by
    intro w hw z hz
    have h1 : z ∈ (fun t : ℝ => (t : ℂ) * T.symm w) '' Icc 0 1 ↔ H z ∈ L w := by
      rw [← G.injective.mem_set_image, hGL w hw, T.image_symm]
      rfl
    rw [← h1]
    refine ⟨fun e => ⟨‖z‖, ⟨norm_nonneg z, hz⟩, e.symm⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    simp [hT1 w hw, abs_of_nonneg ht.1]
  have huρ : ∀ w ∈ vertices R a, ∀ z ∈ holedDisc R a, u (ρ z) ∈ L (ρ w) ↔ z ∈ L w :=
    fun w hw z hz => by
      rw [← huL _ (hv hw), ← hρ w hw, u.injective.mem_set_image]
      exact hi.mem_image_iff (hLD w hw) hz
  have hρv : ρ v ≠ v₀ := fun e => hne (hi (hD hva) (hD hv₀) (e.trans h₀.symm))
  have hp₀ : p ∈ L v₀ := (hL.isArc v₀ hv₀).left_mem
  have hpv : p ∈ L v := (hL.isArc v hva).left_mem
  have hup : u (ρ p) = p := (hL.inter_eq _ (hv hva) v₀ hv₀ hρv).subset
    ⟨(huρ v hva p (hLD v hva hpv)).2 hpv, h₀ ▸ (huρ v₀ hv₀ p (hLD v hva hpv)).2 hp₀⟩
  have hH0 : H 0 = p := (hL.inter_eq v hva v₀ hv₀ hne).subset
    ⟨(hray v hva 0 (by simp)).1 (by simp), (hray v₀ hv₀ 0 (by simp)).1 (by simp)⟩
  -- the map in this coordinate
  let g : ℂ → ℂ := H.symm ∘ (u ∘ ρ) ∘ H
  have hg0 : g 0 = 0 := by
    show H.symm (u (ρ (H 0))) = 0
    rw [hH0, hup, ← hH0, H.symm_apply_apply]
  have huo : IsOrientationPreservingAt u (ρ p) := by
    refine BordismPresentation.GenusZero.isOrientationPreservingAt_of_eventuallyEq_id u
      (p := R + 1) ?_ _
    have hR : (R + 1 : ℂ) ∈ (closedBall (0 : ℂ) R)ᶜ := fun hR => by
      have := (Complex.re_le_norm _).trans (mem_closedBall_zero_iff.1 hR)
      simp at this
      linarith
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hR] with w hw
    exact hu.mem_left w fun h => hw (ball_subset_closedBall h.1)
  have hgo : IsOrientationPreservingAt g 0 := by
    have := (huo.comp ho).conj_of_leftInverse (h := H.symm) (h' := H) hup
      (.of_forall H.apply_symm_apply) (.of_forall H.symm_apply_apply)
      (.of_forall fun _ => H.symm.continuous.continuousAt)
      (.of_forall fun _ => H.continuous.continuousAt)
    rwa [← hH0, H.symm_apply_apply] at this
  have hHD : H 0 ∈ openHoledDisc R a := hH0 ▸ (hL.subset v hva ⟨hpv, (hL.isArc v hva).ne⟩).1
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 (((H.continuous.continuousAt.eventually
    ((BordismPresentation.isOpen_openHoledDisc R a).mem_nhds hHD)).and
      (hgo.1.eventually (ball_mem_nhds (g 0) one_pos))).and (ball_mem_nhds (0 : ℂ) one_pos))
  have hω : ∀ w ∈ vertices R a, ∃ x : Circle, (x : ℂ) = T.symm w := fun w hw =>
    ⟨⟨T.symm w, mem_sphere_zero_iff_norm.2 (hT1 w hw)⟩, rfl⟩
  choose! ω hω using hω
  have hfin : (vertices R a).Finite := (a.finite_toSet.image _).insert _
  have hTω : ∀ w ∈ vertices R a, T (ω w) = w := fun w hw => by rw [hω w hw, T.apply_symm_apply]
  have key := hgo.eq_of_rays hg0 (hfin.image ω) (σ := fun x => ω (ρ (T x)))
    (by
      rintro _ ⟨w, hw, rfl⟩
      simp only [hTω w hw]
      exact mem_image_of_mem ω (hv hw)) hδ (by
      rintro _ ⟨w, hw, rfl⟩ z - hz
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hδg (y := z) (by rwa [dist_zero_right])
      rw [hg0, dist_zero_right] at h₂
      simp only [hTω w hw]
      rw [hω w hw, hω _ (hv hw), hray w hw z (mem_ball_zero_iff.1 h₃).le, hray _ (hv hw) _ h₂.le,
        ← huρ w hw _ (BordismPresentation.openHoledDisc_subset R a h₁)]
      show H (H.symm (u (ρ (H z)))) ∈ _ ↔ _
      rw [H.apply_symm_apply]) (mem_image_of_mem ω hv₀) (by simp only [hTω v₀ hv₀, h₀])
    (mem_image_of_mem ω hva)
  simp only [hTω v hva] at key
  rw [← hTω _ (hv hva), key, hTω v hva]

end FurtherTheorems.MaximalMarkings

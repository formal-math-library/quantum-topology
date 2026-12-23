/-
Equivariant holomorphic maps with removable singularities are constant.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods
import Mathlib.Analysis.Complex.AbsMax

/-!
# Equivariant holomorphic maps

A holomorphic map off the orbit of the marked point, with values in a strictly convex space, that a
cocompact group moves by isometries and that extends to the marked point is constant.

## Main result

* `LaszloRoute.exists_eq_const_of_removable`
-/

noncomputable section

open Complex Filter Set Topology
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

namespace LaszloRoute

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [StrictConvexSpace ℝ V] [CompleteSpace V] {R : Γ → V →L[ℂ] V} {u s : ℂ → V}

/-- **Equivariant holomorphic maps with removable singularities are constant**, and the constant is
an invariant vector. -/
theorem exists_eq_const_of_removable (h : IsProperCocompact ι) (hR : ∀ γ v, ‖R γ v‖ = ‖v‖)
    (hu : ∀ γ, ∀ z ∈ offMarked ι, u (moebius (ι γ) z) = R γ (u z))
    (hd : ∀ z ∈ offMarked ι, DifferentiableAt ℂ u z) (hs : AnalyticAt ℂ s I)
    (hus : ∀ᶠ z in 𝓝[≠] I, u z = s z) :
    ∃ c, (∀ z ∈ offMarked ι, u z = c) ∧ ∀ γ, R γ c = c := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hO := isOpen_offMarked h
  have hoff : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, w ∈ offMarked ι := fun z hz =>
    eventually_moebius_ne h hI hz
  -- the extension
  have h1 : ∀ y ∈ upperHalfPlaneSet, ∃ t : ℂ → V, AnalyticAt ℂ t y ∧ ∀ᶠ z in 𝓝[≠] y, u z = t z := by
    intro y hy
    by_cases hy' : y ∈ offMarked ι
    · exact ⟨u, analyticAt_iff_eventually_differentiableAt.2
        (eventually_of_mem (hO.mem_nhds hy') hd), Eventually.of_forall fun _ => rfl⟩
    · obtain ⟨δ, hδ⟩ : ∃ δ, moebius (ι δ) y = I := by
        by_contra! hn
        exact hy' ⟨hy, hn⟩
      have hm := (analyticAt_moebius (ι δ) hy).1
      refine ⟨fun x => R δ⁻¹ (s (moebius (ι δ) x)),
        ((R δ⁻¹).analyticAt _).comp (hs.comp_of_eq hm hδ), ?_⟩
      have ht := tendsto_moebius_nhdsNE (ι δ) hy
      rw [hδ] at ht
      filter_upwards [ht.eventually hus, hoff y hy] with x hx hx'
      rw [← hx, ← hu δ⁻¹ _ (moebius_mem_offMarked δ hx'), map_inv, moebius_inv_moebius _ hx'.1]
  set v : ℂ → V := fun y => limUnder (𝓝[≠] y) u with hv
  have hv1 : ∀ {y t}, ContinuousAt t y → (∀ᶠ z in 𝓝[≠] y, u z = t z) → v y = t y := fun ht he =>
    ((ht.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.symm)).limUnder_eq
  have hvu : ∀ y ∈ offMarked ι, v y = u y := fun y hy =>
    hv1 (hd y hy).continuousAt (Eventually.of_forall fun _ => rfl)
  have hva : ∀ y ∈ upperHalfPlaneSet, AnalyticAt ℂ v y := fun y hy => by
    obtain ⟨t, ht, he⟩ := h1 y hy
    refine ht.congr ((eventually_nhdsWithin_iff.1 (he.and (hoff y hy))).mono fun x hx => ?_)
    rcases eq_or_ne x y with rfl | hxy
    · exact (hv1 ht.continuousAt he).symm
    · rw [hvu x (hx hxy).2, (hx hxy).1]
  have hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖v (moebius (ι γ) z)‖ = ‖v z‖ := fun γ z hz => by
    have h2 : ContinuousAt (fun w => ‖v (moebius (ι γ) w)‖) z :=
      ((hva _ (moebius_mem _ hz)).continuousAt.comp
        (analyticAt_moebius (ι γ) hz).1.continuousAt).norm
    refine tendsto_nhds_unique_of_eventuallyEq (h2.tendsto.mono_left nhdsWithin_le_nhds)
      ((hva z hz).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) ?_ (l := 𝓝[≠] z)
    filter_upwards [hoff z hz] with w hw
    rw [hvu w hw, hvu _ (moebius_mem_offMarked γ hw), hu γ w hw, hR]
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  obtain ⟨γ₀, hγ₀⟩ := hcov I hI
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩
    (fun z hz => (hva z (hKU hz)).continuousAt.norm.continuousWithinAt)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
    (fun z hz => (hva z hz).differentiableAt.differentiableWithinAt) (hKU hz₀) (fun z hz => by
      obtain ⟨γ, hγ⟩ := hcov z hz
      exact (hinv γ z hz).symm.le.trans (hmax hγ))
  have hc : ∀ z ∈ offMarked ι, u z = v z₀ := fun z hz => (hvu z hz).symm.trans (hconst hz.1)
  obtain ⟨z, hz⟩ := (hoff I hI).exists
  exact ⟨v z₀, hc, fun γ => (congrArg (R γ) (hc z hz)).symm.trans
    ((hu γ z hz).symm.trans (hc _ (moebius_mem_offMarked γ hz)))⟩

end LaszloRoute

end

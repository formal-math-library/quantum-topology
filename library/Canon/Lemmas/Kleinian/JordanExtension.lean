/-
Jordan discs from extensions to the boundary of the half-plane.
-/
import Canon.Lemmas.Kleinian.Gluing.Data
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps

/-!
# Recognising Jordan discs

A connected open set of the sphere which avoids a Jordan curve and has its frontier in it is a
Jordan disc.  In particular the open image of the half-plane by a map which extends continuously
and injectively to the completed closed half-plane is one.

## Main results

* `Kleinian.Gluing.isJordanDisc_of_frontier_subset`: the criterion by the frontier.
* `Kleinian.Gluing.isJordanDisc_of_extension`: the criterion by an extension.
-/

open Set Topology Hyperbolic
open scoped OnePoint

noncomputable section

namespace Kleinian.Gluing

open Uniformisation

/-- The completed closed half-plane is the open one with the completed line. -/
theorem closedUpper_eq_union : closedUpper = upperSphere ∪ realCircle := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [infty_mem_closedUpper, infty_mem_realCircle]
  | coe z => simp [le_iff_lt_or_eq, eq_comm]

/-- A connected open set that avoids a Jordan curve and has its frontier in it is a Jordan
disc. -/
theorem isJordanDisc_of_frontier_subset {U J : Set (OnePoint ℂ)}
    (hJ : Surface.IsSimpleClosedCurve J) (hUo : IsOpen U) (hUc : IsConnected U)
    (hd : Disjoint U J) (hfr : frontier U ⊆ J) : IsJordanDisc U := by
  obtain ⟨H, rfl⟩ := exists_homeomorph_realCircle hJ
  have hcompl : (H '' realCircle)ᶜ = H '' upperSphere ∪ H '' lowerSphere := by
    rw [← H.image_compl, ← image_union]
    congr 1
    ext x
    induction x using OnePoint.rec with
    | infty => simp [infty_mem_realCircle]
    | coe z => simp [lt_or_lt_iff_ne, eq_comm]
  have hsub : U ⊆ H '' upperSphere ∪ H '' lowerSphere := hcompl ▸ hd.subset_compl_right
  have key : ∀ (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ), U ⊆ ψ '' upperSphere →
      ψ '' upperSphere ⊆ (H '' realCircle)ᶜ → IsJordanDisc U := fun ψ hψ hψ' => by
    refine ⟨ψ, hψ.antisymm ?_⟩
    refine subset_of_isPreconnected hUo ?_ ?_ (disjoint_left.2 fun x hx hx' => hψ' hx (hfr hx'))
    · exact (((convex_halfSpace_im_gt 0).isPreconnected).image _
        OnePoint.continuous_coe.continuousOn).image _ ψ.continuous.continuousOn
    · exact hUc.nonempty.mono fun x hx => ⟨hψ hx, hx⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hUc.isPreconnected _ _
      (H.isOpenMap _ isOpen_upperSphere) (H.isOpenMap _ isOpen_lowerSphere) hsub
      (by rw [(disjoint_image_of_injective H.injective
        disjoint_upperSphere_lowerSphere).inter_eq, inter_empty]) with h | h
  · exact key H h (hcompl ▸ subset_union_left)
  · have e : conjSphere.trans H '' upperSphere = H '' lowerSphere := by
      refine (image_comp H conjSphere upperSphere).trans (congrArg (H '' ·) ?_)
      refine Subset.antisymm mapsTo_conjSphere_upper.image_subset fun x hx => ?_
      exact ⟨_, mapsTo_conjSphere_lower hx, conjSphere_conjSphere x⟩
    exact key (conjSphere.trans H) (e ▸ h) (e ▸ hcompl ▸ subset_union_right)

/-- **Jordan discs from boundary extensions.**  The image of the open half-plane, if it is open,
is a Jordan disc as soon as the map is continuous and injective on the completed closed
half-plane. -/
theorem isJordanDisc_of_extension {Φ : OnePoint ℂ → OnePoint ℂ}
    (hc : ContinuousOn Φ closedUpper) (hi : InjOn Φ closedUpper)
    (ho : IsOpen (Φ '' upperSphere)) : IsJordanDisc (Φ '' upperSphere) := by
  have hu : upperSphere ⊆ closedUpper := closedUpper_eq_union ▸ subset_union_left
  have hr : realCircle ⊆ closedUpper := closedUpper_eq_union ▸ subset_union_right
  have hclosed : IsClosed (Φ '' closedUpper) :=
    (isCompact_closedUpper.image_of_continuousOn hc).isClosed
  refine isJordanDisc_of_frontier_subset ?_ ho ?_ ?_ ?_ (J := Φ '' realCircle)
  · set e := (sphereMoebius cayley).symm
    have he : e '' ((↑) '' Metric.sphere (0 : ℂ) 1) = realCircle := by
      rw [← image_cayley_realCircle, image_image]
      simp [e]
    have hmem : ∀ t : Circle, e ((t : ℂ) : OnePoint ℂ) ∈ closedUpper := fun t =>
      hr (he ▸ mem_image_of_mem _ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 t.norm_coe)))
    have hcc : Continuous fun t : Circle => Φ (e ((t : ℂ) : OnePoint ℂ)) :=
      hc.comp_continuous (e.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val))
        hmem
    refine ⟨_, (hcc.isClosedEmbedding fun s t h => Subtype.ext (OnePoint.coe_injective
      (e.injective (hi (hmem s) (hmem t) h)))).isEmbedding, ?_⟩
    rw [← he, image_image, image_image]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, mem_sphere_zero_iff_norm.2 t.norm_coe, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  · exact ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image _
      OnePoint.continuous_coe.continuousOn |>.image _ (hc.mono hu)
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hi (hr hy) (hu hx) hxy
    subst this
    obtain ⟨z, hz, rfl⟩ := hx
    exact (ne_of_gt hz) (coe_mem_realCircle.1 hy)
  · intro x hx
    rw [ho.frontier_eq] at hx
    obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono hu) hclosed hx.1
    rw [closedUpper_eq_union] at hy
    exact hy.elim (fun h => absurd ⟨y, h, rfl⟩ hx.2) fun h => mem_image_of_mem _ h

end Kleinian.Gluing

end

/-
Compact sets outside the spheres of a cut.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut

/-!
# The distance from the spheres of a cut

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_add_lt_norm`: a compact set outside the
  spheres of a cut lies outside larger spheres.
-/

open Set Metric

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}

/-- **A compact set outside the spheres of a cut** lies outside slightly larger spheres. -/
theorem exists_add_lt_norm (hρ : V.IsCut ρ) {K : Set Space} (hK : IsCompact K) (h : K ⊆ V.cut ρ) :
    ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e v, φ e v ∈ K → ρ φ e + δ < ‖v‖ := by
  have key : ∀ x : V.region.feet × Bool, ∃ r ∈ Ioc (ρ x.1 x.2) 2,
      ∀ v : Space, x.1.1 x.2 v ∈ K → r ≤ ‖v‖ := fun x => by
    have h1 : IsCompact (closedBall (0 : Space) 2 ∩ x.1.1 x.2 ⁻¹' K) :=
      (isCompact_closedBall 0 2).inter_right
        (hK.isClosed.preimage (V.region.isFeet.contDiff _ x.1.2 x.2).continuous)
    obtain ⟨r, hr, hr'⟩ := h1.exists_forall_le' continuous_norm.continuousOn fun v hv =>
      (mem_cut.1 (h hv.2)).2 _ x.1.2 x.2 v rfl
    refine ⟨min r 2, ⟨lt_min hr (hρ.mem _ x.1.2 x.2).2, min_le_right _ _⟩, fun v hv => ?_⟩
    rcases le_total ‖v‖ 2 with h2 | h2
    · exact (min_le_left _ _).trans (hr' v ⟨mem_closedBall_zero_iff.2 h2, hv⟩)
    · exact (min_le_right _ _).trans h2
  choose r hr hr' using key
  have : Finite V.region.feet := V.region.isFeet.finite
  obtain ⟨δ, hδ, h1⟩ := Pi.exists_forall_pos_add_lt fun x => (hr x).1
  exact ⟨δ, hδ, fun φ hφ e v hv => (h1 (⟨φ, hφ⟩, e)).trans_le (hr' (⟨φ, hφ⟩, e) v hv)⟩

end FurtherNotions.RelativeHandlebody.OneHandlebody

end

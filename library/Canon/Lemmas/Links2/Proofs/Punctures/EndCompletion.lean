import Canon.HomologyTheories.Proofs.Surface.Completion
import Canon.Lemmas.Links2.Punctures.Filled

/-!
# The completion of a surface at its ends fills in its punctures

`HomologyTheories.EndCompletion` adjoins to a surface one point for each of its ends, where charts
of the ends by the punctured plane are given. In the coordinates that the charts give on the
punctured unit discs the ends are punctures, and the completion is the surface with these punctures
filled in.
-/

open Metric Set Topology

namespace Published2.Links.Punctures

open HomologyTheories

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  {e : ι → OpenPartialHomeomorph ℂ X}

/-- The ends of a surface as punctures: the coordinates are the charts of the ends on the punctured
unit discs. -/
noncomputable def endPunctures (he : Surface.IsEndCharts e) : Punctures ℂ X ι where
  chart j v := e j v
  isOpenEmbedding_chart j := by
    refine .of_continuous_injective_isOpenMap ((e j).continuousOn.comp_continuous
      continuous_subtype_val fun v => he.mem_source v.2.1) (fun v w h =>
        Subtype.ext (he.eq_of_apply_eq v.2.1 w.2.1 h).2) fun s hs => ?_
    rw [show (fun v : puncturedBall ℂ => e j v) '' s = e j '' (Subtype.val '' s) from
      image_comp (e j) Subtype.val s]
    refine (e j).isOpen_image_of_subset_source
      ((puncturedBall ℂ).2.isOpenEmbedding_subtypeVal.isOpenMap s hs) ?_
    rintro _ ⟨v, -, rfl⟩
    exact he.mem_source v.2.1
  disjoint_range_chart _ _ hij := (he.pairwise_disjoint hij).mono
    (range_subset_iff.2 fun v => he.mem_target v.2.1)
    (range_subset_iff.2 fun v => he.mem_target v.2.1)
  isClosed_image_chart j r hr := by
    convert he.isClosed_image j (isClosed_closedBall (x := 0) (ε := r)) isBounded_closedBall using 1
    ext x
    refine ⟨fun ⟨v, hv, hx⟩ => ⟨v, ⟨mem_closedBall_zero_iff.2 hv, v.2.1⟩, hx⟩,
      fun ⟨z, hz, hx⟩ => ?_⟩
    have hzr := mem_closedBall_zero_iff.1 hz.1
    exact ⟨⟨z, hz.2, hzr.trans_lt hr⟩, hzr, hx⟩

/-- **The completion of a surface at its ends is the surface with the punctures filled in**: the
inclusions of the surface, the filled charts of the ends and the adjoined points correspond. -/
theorem exists_homeomorph_endCompletion (he : Surface.IsEndCharts e) :
    ∃ h : (endPunctures he).Filled ≃ₜ EndCompletion e,
      (∀ x, h ((endPunctures he).inclusion x) = EndCompletion.inclusion e x) ∧
      (∀ j v, h ((endPunctures he).disc j v) = EndCompletion.endMap e j v) ∧
      ∀ j, h ((endPunctures he).point j) = EndCompletion.point e j := by
  obtain ⟨h, h₁, h₂⟩ := (endPunctures he).exists_homeomorph
    (EndCompletion.isOpenEmbedding_inclusion (e := e)) (d := fun j v => EndCompletion.endMap e j v)
    (fun j => (EndCompletion.isOpenEmbedding_endMap he j).comp
      isOpen_ball.isOpenEmbedding_subtypeVal)
    (fun j v => EndCompletion.endMap_of_ne j v.2.1)
    (fun i j h => (EndCompletion.eq_of_endMap_eq he h).1) (by
      simp only [EndCompletion.endMap_zero]
      exact compl_range_inl)
  exact ⟨h, h₁, h₂, fun j => (h₂ j _).trans (EndCompletion.endMap_zero j)⟩

end Published2.Links.Punctures

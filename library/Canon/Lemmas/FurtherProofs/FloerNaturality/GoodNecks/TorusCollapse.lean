/-
Collapsing the old surface of a stabilised one to a point of the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckCollapse
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.TorusSide

/-!
# The collapse of the model onto the torus

The model of a stabilised surface maps continuously onto the torus: all but the torus side of the
neck goes to the puncture, and the points of the torus off the disc of radius two are kept.

## Main results

* `FurtherProofs.FloerNaturality.exists_torusCollapse`: the collapse.
-/

open Filter Metric Set Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

open FloerAnalysis.Stab HeegaardFloer

/-- **The collapse of the model onto the torus.**  It sends all but the torus side to the puncture
and keeps the points of the torus off the disc of radius two. -/
theorem exists_torusCollapse {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (c : BoundaryCoordinates X 1) (hc : (c.coord 0).target = ball 0 4) :
    ∃ κ : ModelSurface c → AngleTorus, Continuous κ ∧ (∀ e ∉ torusSide c, κ e = torusCenter) ∧
      ∀ y ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2, newMap c y ∈ torusSide c ∧
        (∀ e, κ e = y ↔ e = newMap c y) ∧ 𝓝 y ≤ map κ (𝓝 (newMap c y)) := by
  classical
  set κ : ModelSurface c → AngleTorus := fun e => if e ∈ (newMap c).target then
    squashDisc torusCoordinates ((newMap c).symm e) else torusCenter with hκ
  have hsrc : ∀ y ∉ (torusCoordinates.coord 0).symm '' closedBall 0 1, y ∈ (newMap c).source :=
    fun y hy => by
      rw [newMap_source c hc]
      exact fun h => hy (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have hκn : ∀ y ∈ (newMap c).source, κ (newMap c y) = squashDisc torusCoordinates y :=
    fun y hy => by
      simp only [hκ, if_pos ((newMap c).map_source hy), (newMap c).left_inv hy]
  have hκ₀ : ∀ e ∉ torusSide c, κ e = torusCenter := fun e he => by
    by_cases h : e ∈ (newMap c).target
    · have hy : (newMap c).symm e ∈ (torusCoordinates.coord 0).symm '' closedBall 0 1 :=
        not_not.1 fun hy => he ⟨_, hy, (newMap c).right_inv h⟩
      obtain ⟨v, hv, hve⟩ := hy
      have hvt : v ∈ (torusCoordinates.coord 0).target :=
        torusCoordinates.closedBall_subset 0 hv
      simp only [hκ, if_pos h, ← hve]
      refine squashDisc_of_le ((torusCoordinates.coord 0).map_target hvt) ?_
      rw [(torusCoordinates.coord 0).right_inv hvt]
      exact mem_closedBall_zero_iff.1 hv
    · simp only [hκ, if_neg h]
  have hcenter : torusCenter ∈ (torusCoordinates.coord 0).symm '' closedBall 0 2 :=
    ⟨0, by simp, by
      rw [← torusCoordinates.coord_point 0]
      exact (torusCoordinates.coord 0).left_inv (torusCoordinates.point_mem 0)⟩
  have h12 : ∀ y ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2,
      y ∉ (torusCoordinates.coord 0).symm '' closedBall 0 1 := fun y hy h =>
    hy (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  refine ⟨κ, continuous_iff_continuousAt.2 fun e => ?_, hκ₀, fun y hy =>
    ⟨⟨y, h12 y hy, rfl⟩, fun e => ⟨fun he => ?_, ?_⟩, ?_⟩⟩
  · by_cases h : e ∈ (newMap c).target
    · refine ((continuous_squashDisc torusCoordinates_target).continuousAt.comp
        ((newMap c).continuousAt_symm h)).congr ?_
      filter_upwards [(newMap c).open_target.mem_nhds h] with e' he'
      simp only [hκ, if_pos he', Function.comp_apply]
    · refine (continuousAt_const (y := torusCenter)).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        fun hcl => h (closure_torusSide_subset c hc hcl)] with e' he'
      exact (hκ₀ e' fun hs => he' (subset_closure hs)).symm
  · by_cases h : e ∈ torusSide c
    · obtain ⟨y', hy', rfl⟩ := h
      rw [hκn y' (hsrc y' hy'), squashDisc_eq_iff hy] at he
      rw [he]
    · exact absurd (((hκ₀ e h).symm.trans he) ▸ hcenter) hy
  · rintro rfl
    rw [hκn y (hsrc y (h12 y hy)), squashDisc_eq_iff hy]
  · rw [← (newMap c).map_nhds_eq (hsrc y (h12 y hy)), map_map]
    refine (Filter.map_id.symm.trans (Filter.map_congr ?_)).le
    filter_upwards [(isClosed_disc torusCoordinates_target (r := 2) (by
      norm_num)).isOpen_compl.mem_nhds hy] with y' hy'
    rw [Function.comp_apply, hκn y' (hsrc y' (h12 y' hy')), id]
    exact ((squashDisc_eq_iff hy').2 rfl).symm

end FurtherProofs.FloerNaturality

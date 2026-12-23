/-
Any edge of the star of a piece may be the distinguished one.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Turn

/-!
# The choice of the distinguished edges

Any hole of a standard sphere with holes may be put outside.  So any edge of the star of a piece
leads to the outer circle in some chart, and may be the distinguished one.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRowMap.exists_chart`: a chart with the same star.
* `FurtherTheorems.MaximalMarkings.IsPieceStar.exchange`: another edge of a star is distinguished.
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P U V : Set S} {G D : Set (Set S)} {R R' : ℝ} {a a' : Finset ℂ}
  {ρ : ℂ → ℂ} {v v' : ℂ} {φ : ℂ → S}

/-- A homeomorphism of the plane which moves only points of a disc with holes may be applied before
a chart. -/
theorem isPieceChart_comp_of_fixing (h : IsRowDisc R a) {u : ℂ ≃ₜ ℂ}
    (hu : u ∈ Homeomorph.fixing (openHoledDisc R a)ᶜ) (hφ : IsPieceChart X C V R a φ) :
    IsPieceChart X C V R a (φ ∘ u) ∧ (φ ∘ u) '' openHoledDisc R a = φ '' openHoledDisc R a := by
  have hfix : ∀ z ∉ openHoledDisc R a, u z = z := hu
  have hopen : ∀ z, u z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc R a := fun z => by
    by_cases hz : z ∈ openHoledDisc R a
    · exact iff_of_true (by_contra fun h => h (by rwa [u.injective (hfix _ h)])) hz
    · rw [hfix z hz]
  have hcircle : ∀ K ∈ circles R a, EqOn u id K := fun K hK z hz => hfix z
    (circle_spec (by linarith [h.half_lt]) (fun w hw => (h.mem w hw).2) h.pairwise hK hz).2.1
  refine isPieceChart_changeModel hφ u.continuous.continuousOn (fun z hz => ?_)
    ⟨fun z hz => (hopen z).2 hz, u.injective.injOn, fun z hz => ?_⟩ (fun z _ => ?_) (fun K hK => ?_)
    fun p hp => ?_
  · by_cases hzo : z ∈ openHoledDisc R a
    exacts [openHoledDisc_subset _ _ ((hopen z).2 hzo), (hfix z hzo).symm ▸ hz]
  · exact ⟨u.symm z, (hopen _).1 (by rwa [u.apply_symm_apply]), u.apply_symm_apply z⟩
  · refine GenusZero.isOrientationPreservingAt_of_eventuallyEq_id u (p := R + 1) ?_ z
    have hR : (R + 1 : ℂ) ∈ (closedBall (0 : ℂ) R)ᶜ := fun hR => by
      have := (Complex.re_le_norm _).trans (mem_closedBall_zero_iff.1 hR)
      simp at this
      linarith
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hR] with w hw
    exact hfix w fun h => hw (ball_subset_closedBall h.1)
  · exact ⟨u.injective.injOn, by rwa [(hcircle K hK).image_eq, image_id]⟩
  · obtain ⟨K, hK, hpK⟩ := exists_circle_of_vertex (by linarith [h.half_lt]) hp
    rwa [hcircle K hK hpK]

/-- **A chart with the same star.**  A homeomorphism between discs with a row of holes which keeps
the lower half turns a chart into a chart in which the standard star is the same. -/
theorem IsRowMap.exists_chart (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a')
    (h : IsRowDisc R a) (hv : ‖v‖ < R) (hvi : v.im < -1 / 2) (hv' : ‖v'‖ < R')
    (hvi' : v'.im < -1 / 2) (hφ : IsPieceChart X C V R a φ) :
    ∃ φ' : ℂ → S, IsPieceChart X C V R' a' φ' ∧
      φ' '' openHoledDisc R' a' = φ '' openHoledDisc R a ∧
      ∀ p ∈ vertices R' a', φ' '' segment ℝ v' p = φ '' segment ℝ v (ρ p) := by
  obtain ⟨u, hu, hus⟩ := hρ.exists_standardStar h' h hv hvi hv' hvi'
  obtain ⟨h1, h2⟩ := isPieceChart_comp_of_fixing h hu.mem_left hφ
  refine ⟨φ ∘ u ∘ ρ, hρ.isPieceChart h' h1, (hρ.image_openHoledDisc (φ ∘ u)).trans h2,
    fun p hp => ?_⟩
  rw [← hus p hp, image_comp, image_comp]

/-- Some round circle surrounds all holes. -/
theorem IsRowDisc.exists_isRoundCut_zero (h : IsRowDisc R a) : ∃ r, IsRoundCut R a (0 : ℝ) r := by
  have h0 : 0 < R := one_half_pos.trans h.half_lt
  have key : ∀ᶠ r in 𝓝[<] R, (∀ w ∈ a, ‖w‖ + 1 / 2 < r) ∧ 0 < r :=
    (((Finset.eventually_all a).2 fun w hw => eventually_gt_nhds (h.mem w hw).2).and
      (eventually_gt_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr, hr0⟩, hrR⟩ := (key.and self_mem_nhdsWithin).exists
  refine ⟨r, h.mem, h.pairwise, hr0, fun z hz => mem_openHoledDisc_iff.2 ?_⟩
  rw [Complex.ofReal_zero, mem_sphere_zero_iff_norm] at hz
  exact ⟨hz.trans_lt hrR, fun w hw => by linarith [norm_sub_norm_le z w, hr w hw]⟩

/-- **Another edge of a star may be distinguished.** -/
theorem IsPieceStar.exchange (h : IsPieceStar X C P U G D) {A : Set S} (hA : A ∈ G) :
    IsPieceStar X C P U G {A} := by
  rcases h with ⟨R, a, G₀, D₀, φ, hG, hφ, rfl, rfl, rfl⟩ | ⟨-, rfl, -⟩
  · obtain ⟨ha, hd, v, hv, hvi, rfl, rfl⟩ := hG
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hA
    have h : IsRowDisc R a := ⟨half_lt_of_vertex hv hvi, ha, hd⟩
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨R, a, _, _, φ, ⟨ha, hd, v, hv, hvi, rfl, rfl⟩, hφ, rfl, rfl,
        image_singleton.symm⟩
    obtain ⟨r, hr⟩ := h.exists_isRoundCut_zero
    obtain ⟨R', a', -, -, ρ, h', -, hρ, hρq, -⟩ := exists_isRowMap_turn h hr hq
    obtain ⟨t, ht, htR⟩ := exists_between h'.half_lt
    have hv' : ‖(-t * Complex.I : ℂ)‖ < R' := by simpa [abs_of_pos (one_half_pos.trans ht)]
    have hvi' : (-t * Complex.I : ℂ).im < -1 / 2 := by simp; linarith
    obtain ⟨φ', hφ', hφU, hφs⟩ := hρ.exists_chart h' h hv hvi hv' hvi' hφ
    refine Or.inl ⟨R', a', _, _, φ', ⟨h'.mem, h'.pairwise, _, hv', hvi', rfl, rfl⟩, hφ', hφU, ?_,
      ?_⟩
    · rw [← hρ.image_vertices h' h, image_image, image_image, image_image]
      exact image_congr fun p hp => (hφs p hp).symm
    · rw [image_singleton, hφs _ (mem_insert _ _), hρq]
  · exact hA.elim

end FurtherTheorems.MaximalMarkings

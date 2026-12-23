/-
The stars of a pair of pants are joined.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Generation
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.PantsChange
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.PieceStars
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwistWord
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Row
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Turn

/-!
# The stars of a pair of pants

Each star of a pair of pants is the standard tripod in some chart by the standard pair of pants.
Two charts differ by a symmetry of order three, by half twists and by full turns of the holes, up
to isotopy.  The symmetry only changes the distinguished edge, the half twist is a braiding, and the
full turns are words in both.  So any two stars of a pair of pants are joined.

## Main definition

* `FurtherTheorems.MaximalMarkings.chartStar`: the standard tripod in a chart.

## Main results

* `FurtherTheorems.MaximalMarkings.IsChartOf.starsJoined`: the tripods of two charts are joined.
* `FurtherTheorems.MaximalMarkings.starsJoined_pants`: so are any two stars.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open BordismPresentation BordismPresentation.GenusZero FurtherNotions.LegoGraph
open Surface hiding Marking MarkingClass holeCentre

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The half twist carries a turn of the right hole to the turn of the left one. -/
theorem halfTwist_turn (θ : ℝ) (z : ℂ) :
    halfTwist (turn 1 θ (1 / 2) (3 / 5) z) = turn (-1) θ (1 / 2) (3 / 5) (halfTwist z) := by
  have hexp : ∀ x : ℝ, ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  -- the half twist near the right hole
  have key : ∀ z : ℂ, ‖z - 1‖ < 3 / 5 → halfTwist z = -1 - (z - 1) *
      Complex.exp ((-Real.pi * profile (1 / 2) (3 / 5) ‖z - 1‖ : ℝ) * Complex.I) := by
    intro z hz
    have hu : ‖turn 1 (-Real.pi) (1 / 2) (3 / 5) z - 1‖ < 3 / 5 := by rwa [norm_turn_sub]
    have h1 : 3 / 5 ≤ ‖turn 1 (-Real.pi) (1 / 2) (3 / 5) z - -1‖ := by
      have := norm_sub_norm_le (2 : ℂ) (-(turn 1 (-Real.pi) (1 / 2) (3 / 5) z - 1))
      rw [norm_neg, Complex.norm_ofNat] at this
      rw [show turn 1 (-Real.pi) (1 / 2) (3 / 5) z - -1 =
        2 - -(turn 1 (-Real.pi) (1 / 2) (3 / 5) z - 1) by ring]
      linarith
    have h2 : ‖turn 1 (-Real.pi) (1 / 2) (3 / 5) z‖ ≤ 8 / 5 := by
      have := norm_le_norm_sub_add (turn 1 (-Real.pi) (1 / 2) (3 / 5) z) 1
      rw [norm_one] at this
      linarith
    show turn 0 Real.pi (8 / 5) 2 (turn (-1) _ _ _ _) = _
    rw [turn_of_ge (by norm_num) h1, turn_pi_of_le h2, turn]
    ring
  by_cases hz : ‖z - 1‖ < 3 / 5
  · have h1 : halfTwist z - -1 = -(z - 1) *
        Complex.exp ((-Real.pi * profile (1 / 2) (3 / 5) ‖z - 1‖ : ℝ) * Complex.I) := by
      rw [key z hz]
      ring
    have h2 : ‖halfTwist z - -1‖ = ‖z - 1‖ := by rw [h1, norm_mul, hexp, mul_one, norm_neg]
    have h3 := norm_turn_sub 1 θ (1 / 2) (3 / 5) z
    rw [key _ (h3.trans_lt hz), h3, turn, turn, h2, h1]
    ring
  · rw [turn_of_ge (by norm_num) (not_lt.1 hz), turn_of_ge (by norm_num)]
    by_contra h
    refine hz ?_
    set u := -(halfTwist z - -1) with hu
    set w := 1 + u * Complex.exp ((Real.pi * profile (1 / 2) (3 / 5) ‖u‖ : ℝ) * Complex.I) with hw
    have h1 : ‖w - 1‖ = ‖u‖ := by rw [hw, add_sub_cancel_left, norm_mul, hexp, mul_one]
    have h2 : ‖u‖ < 3 / 5 := by rw [hu, norm_neg]; exact not_le.1 h
    have h3 : halfTwist w = halfTwist z := by
      rw [key w (h1.trans_lt h2), h1, hw, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
      push_cast
      rw [show (Real.pi : ℂ) * (profile (1 / 2) (3 / 5) ‖u‖ : ℝ) * Complex.I +
        -Real.pi * (profile (1 / 2) (3 / 5) ‖u‖ : ℝ) * Complex.I = 0 by ring, Complex.exp_zero, hu]
      ring
    have h4 : w = z := halfTwistHomeo.injective (by simpa [coe_halfTwistHomeo] using h3)
    rw [← h4, h1]
    exact h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {C : Set (Set S)} {P U : Set S} {φ ψ : ℂ → S}

/-- The map `φ` is a chart of the piece `U` by the standard pair of pants. -/
structure IsChartOf (X : ESurface I S) (C : Set (Set S)) (P U : Set S) (φ : ℂ → S) : Prop where
  isPieceChart : IsPieceChart X C (P ∪ X.markedPoints) 2 pantsHoles φ
  image_eq : φ '' openHoledDisc 2 pantsHoles = U

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A symmetry of the standard pair of pants may be applied first. -/
theorem IsChartOf.comp (hφ : IsChartOf X C P U φ) {ρ : ℂ → ℂ} (hρ : IsModelMap ρ 2 pantsHoles) :
    IsChartOf X C P U (φ ∘ ρ) :=
  ⟨(hρ.isPieceChart hφ.1).1, (hρ.isPieceChart hφ.1).2.trans hφ.2⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- So may the half twist. -/
theorem IsChartOf.comp_halfTwist (hφ : IsChartOf X C P U φ) : IsChartOf X C P U (φ ∘ halfTwist) :=
  ⟨BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist hφ.1, by
    rw [image_comp, halfTwist_image_open, hφ.2]⟩

/-- The standard tripod in a chart of a pair of pants, with the leg to the outer circle
distinguished. -/
def chartStar (φ : ℂ → S) : Set (Set S) × Set (Set S) :=
  ((fun p => φ '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles,
    {φ '' segment ℝ (-Complex.I) outerPoint})

/-- The standard tripod is a standard graph. -/
theorem isStandardGraph_tripod :
    IsStandardGraph 2 pantsHoles (segment ℝ (-Complex.I) '' vertices 2 pantsHoles)
      {segment ℝ (-Complex.I) outerPoint} := by
  refine ⟨pantsHoles_spec, ?_, -Complex.I, by simp, by norm_num, rfl, by simp [outerPoint]⟩
  rw [pantsHoles, Finset.coe_insert, Finset.coe_singleton, pairwise_pair]
  norm_num [dist_eq_norm]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The tripod of a chart is a star of its pair of pants. -/
theorem IsChartOf.isStar (hφ : IsChartOf X C P U φ) :
    IsStar X C P U (chartStar φ).1 (chartStar φ).2 :=
  .inl ⟨2, pantsHoles, _, _, φ, Finset.card_le_two, isStandardGraph_tripod, hφ.1, hφ.2,
    by simp [chartStar, image_image], by simp [chartStar]⟩

omit [TopologicalSpace S] in
/-- Two charts which agree on the standard tripod have the same tripod. -/
theorem chartStar_congr
    (h : ∀ p ∈ vertices 2 pantsHoles, EqOn φ ψ (segment ℝ (-Complex.I) p)) :
    chartStar φ = chartStar ψ :=
  Prod.ext (image_congr fun p hp => (h p hp).image_eq)
    (congrArg singleton (h _ (by simp [vertices, outerPoint])).image_eq)

/-- The legs of the standard tripod lie in the closed pair of pants. -/
theorem leg_subset {p : ℂ} (hp : p ∈ vertices 2 pantsHoles) :
    segment ℝ (-Complex.I) p ⊆ holedDisc 2 pantsHoles :=
  segment_subset_holedDisc pantsHoles_spec (by simp) (by norm_num) hp

/-- The half twist leads to a joined tripod. -/
theorem IsChartOf.starsJoined_halfTwist (hφ : IsChartOf X C P U φ) :
    StarsJoined X C P U (chartStar (φ ∘ halfTwist)) (chartStar φ) := by
  intro M N hM hN hMC hMP hMN hs ht
  subst hMC hMP
  obtain ⟨hφ', he⟩ := hφ.comp_halfTwist
  refine isMoveRelation_isJoined.braiding hM hN ⟨hMN.curves, hMN.points,
    segment ℝ (-Complex.I) '' vertices 2 pantsHoles, {segment ℝ (-Complex.I) outerPoint}, φ,
    ⟨⟨_, isStandardGraph_tripod⟩, hMN.curves ▸ hMN.points ▸ hφ.1, ?_, ?_⟩,
    ⟨⟨_, isStandardGraph_tripod⟩, hφ', ?_, ?_⟩,
    hφ.2.symm ▸ hMN.edgesAgreeOff (he ▸ hφ'.2.2.1)⟩
  · rw [hφ.2, image_image]
    exact congrArg Prod.fst ht
  · rw [hφ.2, image_singleton]
    exact congrArg Prod.snd ht
  · rw [he, image_image]
    exact congrArg Prod.fst hs
  · rw [he, image_singleton]
    exact congrArg Prod.snd hs

/-- A map which permutes the legs of the standard tripod leads to a joined tripod. -/
theorem starsJoined_rotation {ρ : ℂ → ℂ} (hρ : ρ '' vertices 2 pantsHoles = vertices 2 pantsHoles)
    (hL : ∀ p ∈ vertices 2 pantsHoles,
      ρ '' segment ℝ (-Complex.I) p = segment ℝ (-Complex.I) (ρ p)) (φ : ℂ → S) :
    StarsJoined X C P U (chartStar (φ ∘ ρ)) (chartStar φ) := by
  refine .of_eq ?_
  show (fun p => (φ ∘ ρ) '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles =
    (fun p => φ '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles
  conv_rhs => rw [← hρ]
  rw [image_image]
  exact image_congr fun p hp => by rw [image_comp, hL p hp]

/-- An isotopy of the pair of pants leads to a joined tripod. -/
theorem IsChartOf.starsJoined_isotopy (hφ : IsChartOf X C P U φ) (hC : IsCutSystem I C P)
    {u : ℂ ≃ₜ ℂ}
    (hu : Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ) u 1) :
    StarsJoined X C P U (chartStar φ) (chartStar (φ ∘ u)) := by
  obtain ⟨hφ, rfl⟩ := hφ
  obtain ⟨h, hh, hfix, hhu⟩ :=
    exists_pushHomeo_of_isOpen (hC.isOpen_piece Subset.rfl hφ.2.2.1) hφ hu
  have hv : ∀ p ∈ vertices 2 pantsHoles, (h : S ≃ₜ S) '' (φ '' segment ℝ (-Complex.I) p) =
      (φ ∘ u) '' segment ℝ (-Complex.I) p := fun p hp => by
    rw [image_image]
    exact image_congr fun z hz => hhu z (leg_subset hp hz)
  refine .of_isotopy hh hφ.2.2.1 hfix ?_ ?_
  · show (fun A => (h : S ≃ₜ S) '' A) '' ((fun p => φ '' segment ℝ (-Complex.I) p) '' _) = _
    rw [image_image]
    exact image_congr hv
  · show (fun A => (h : S ≃ₜ S) '' A) '' {φ '' segment ℝ (-Complex.I) outerPoint} = _
    rw [image_singleton]
    exact congrArg singleton (hv _ (by simp [vertices, outerPoint]))

/-- A full turn of the right hole moves only inner points. -/
theorem turn_of_notMem {z : ℂ} (hz : z ∉ openHoledDisc 2 pantsHoles) :
    turnHomeo 1 (2 * Real.pi) (1 / 2) (3 / 5) z = z := by
  show turn 1 (2 * Real.pi) (1 / 2) (3 / 5) z = z
  rcases le_or_gt ‖z - 1‖ (1 / 2) with h | h
  · rw [turn_of_le (by norm_num) h]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    ring
  refine turn_of_ge (by norm_num) ?_
  rcases lt_or_ge ‖z‖ 2 with h0 | h0
  · have h1 : ‖z + 1‖ ≤ 1 / 2 := not_lt.1 fun h1 => hz (mem_openHoledDisc_pants.2 ⟨h0, h1, h⟩)
    have := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at this
    linarith
  · have := norm_sub_norm_le z 1
    rw [norm_one] at this
    linarith

/-- A full turn of the right hole leads to a joined tripod. -/
theorem IsChartOf.starsJoined_turn (hφ : IsChartOf X C P U φ) (hC : IsCutSystem I C P) :
    StarsJoined X C P U (chartStar φ)
      (chartStar (φ ∘ turnHomeo 1 (2 * Real.pi) (1 / 2) (3 / 5))) := by
  obtain ⟨ρ, hρ, v0, v1, v2, hL, w, hw, hword⟩ := exists_tripodRotation_word
  have hρv : ρ '' vertices 2 pantsHoles = vertices 2 pantsHoles := by
    rw [PantsModel.vertices_eq, image_insert_eq, image_insert_eq, image_singleton, v0, v1, v2]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  set t := turnHomeo 1 (2 * Real.pi) (1 / 2) (3 / 5) with ht
  have hw' : ∀ z ∉ openHoledDisc 2 pantsHoles, w z = z := fun z hz => hw.mem_left z hz
  have htm := isModelMap_of_forall_notMem_open fun z hz => turn_of_notMem hz
  have hwm : IsModelMap w.symm 2 pantsHoles := isModelMap_of_forall_notMem_open fun z hz => by
    rw [w.symm_apply_eq, hw' z hz]
  -- the chart from which the word leads to `φ`
  have h0 := (hφ.comp htm).comp hwm
  have h1 := h0.comp_halfTwist
  have h2 := h1.comp hρ
  have h3 := h2.comp_halfTwist
  have h4 : chartStar ((((((φ ∘ t) ∘ w.symm) ∘ halfTwist) ∘ ρ) ∘ halfTwist) ∘ ρ) = chartStar φ := by
    refine chartStar_congr fun p hp z hz => ?_
    replace hz := leg_subset hp hz
    have htz : t.symm z ∈ holedDisc 2 pantsHoles := by
      obtain ⟨y, hy, rfl⟩ := htm.bijOn.surjOn hz
      rwa [ht, Homeomorph.symm_apply_apply]
    have := hword (t.symm z) htz
    rw [show turn 1 (2 * Real.pi) (1 / 2) (3 / 5) (t.symm z) = z from t.apply_symm_apply z] at this
    simp only [Function.comp_apply, this, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  have h5 : StarsJoined X C P U (chartStar ((φ ∘ t) ∘ w.symm)) (chartStar (φ ∘ t)) :=
    ((hφ.comp htm).starsJoined_isotopy hC hw.inv_one).symm
  rw [← h4]
  exact .trans h3.isStar (starsJoined_rotation hρv hL _) <|
    .trans h2.isStar h2.starsJoined_halfTwist <|
    .trans h1.isStar (starsJoined_rotation hρv hL _) <|
    .trans h0.isStar h0.starsJoined_halfTwist h5

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A homeomorphism of the model with two holes may be applied first. -/
theorem IsChartOf.comp_pantsConj (hφ : IsChartOf X C P U φ) {g : ℂ ≃ₜ ℂ}
    (hg : IsModelHomeo 2 g) : IsChartOf X C P U (φ ∘ pantsConj g) :=
  ⟨(isPieceChart_comp_pantsConj hφ.1 hg).1, (isPieceChart_comp_pantsConj hφ.1 hg).2.trans hφ.2⟩

/-- **Words** in the half twist and the turns of the holes lead to joined tripods. -/
theorem IsChartOf.starsJoined_word (hφ : IsChartOf X C P U φ) (hC : IsCutSystem I C P)
    {w : ℂ ≃ₜ ℂ} (hw : w ∈ Subgroup.closure (elementaryHomeos 2)) :
    StarsJoined X C P U (chartStar φ) (chartStar (φ ∘ pantsConj w)) := by
  induction hw using Subgroup.closure_induction generalizing φ with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain rfl : i = 0 := by omega
      rw [pantsConj_adjacentTwist, coe_halfTwistHomeo]
      exact hφ.starsJoined_halfTwist.symm
    · have h := hφ.comp_pantsConj (isModelHomeo_holeTwist le_rfl hj)
      rw [pantsConj_holeTwist hj] at h ⊢
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · have e0 : holeCentre 2 0 = -1 := by norm_num [holeCentre]
        rw [e0] at h ⊢
        refine .trans hφ.comp_halfTwist.isStar hφ.starsJoined_halfTwist.symm ?_
        refine .trans h.comp_halfTwist.isStar ?_ h.starsJoined_halfTwist
        have e : (φ ∘ turnHomeo (-1) (2 * Real.pi) (1 / 2) (3 / 5)) ∘ halfTwist =
            (φ ∘ halfTwist) ∘ turnHomeo 1 (2 * Real.pi) (1 / 2) (3 / 5) :=
          funext fun z => congrArg φ (halfTwist_turn (2 * Real.pi) z).symm
        rw [e]
        exact hφ.comp_halfTwist.starsJoined_turn hC
      · have e1 : holeCentre 2 1 = 1 := by norm_num [holeCentre]
        rw [e1]
        exact hφ.starsJoined_turn hC
  | one =>
    rw [map_one]
    exact .of_eq rfl
  | mul x y hx _ ihx ihy =>
    have h := hφ.comp_pantsConj (isModelHomeo_of_mem_closure le_rfl hx)
    rw [map_mul]
    exact (ihx hφ).trans h.isStar (ihy h)
  | inv x hx ih =>
    have h := hφ.comp_pantsConj (isModelHomeo_of_mem_closure le_rfl (inv_mem hx))
    have e : (φ ∘ pantsConj x⁻¹) ∘ pantsConj x = φ := by
      funext z
      show φ ((pantsConj x⁻¹ * pantsConj x) z) = φ z
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have := ih h
    rw [e] at this
    exact this.symm

/-- Symmetries of the pair of pants which permute the legs of the standard tripod bring the outer
circle to every circle. -/
theorem exists_rotation {K : Set ℂ} (hK : K ∈ circles 2 pantsHoles) : ∃ σ : ℂ → ℂ,
    IsModelMap σ 2 pantsHoles ∧ σ '' vertices 2 pantsHoles = vertices 2 pantsHoles ∧
      (∀ p ∈ vertices 2 pantsHoles,
        σ '' segment ℝ (-Complex.I) p = segment ℝ (-Complex.I) (σ p)) ∧ σ '' sphere 0 2 = K := by
  obtain ⟨ρ, hρ, v0, v1, v2, hL⟩ := exists_tripodRotation
  have hρv : ρ '' vertices 2 pantsHoles = vertices 2 pantsHoles := by
    rw [PantsModel.vertices_eq, image_insert_eq, image_insert_eq, image_singleton, v0, v1, v2]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hout : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles := mem_pantsCircles.2 (.inl rfl)
  have hright : sphere (1 : ℂ) (1 / 2) ∈ circles 2 pantsHoles :=
    mem_pantsCircles.2 (.inr (.inr rfl))
  have hleft : sphere (-1 : ℂ) (1 / 2) ∈ circles 2 pantsHoles :=
    mem_pantsCircles.2 (.inr (.inl rfl))
  have h0 : ρ '' sphere 0 2 = sphere 1 (1 / 2) :=
    eq_of_mem_pantsCircles (hρ.image_mem_circles _ hout) hright
      (v0 ▸ mem_image_of_mem ρ (by simp [outerPoint])) (by simp [rightPoint])
  have h1 : ρ '' sphere 1 (1 / 2) = sphere (-1) (1 / 2) :=
    eq_of_mem_pantsCircles (hρ.image_mem_circles _ hright) hleft
      (v1 ▸ mem_image_of_mem ρ (by simp [rightPoint]))
      (by rw [mem_sphere_iff_norm, leftPoint, sub_sub_cancel_left]; simp)
  rcases mem_pantsCircles.1 hK with rfl | rfl | rfl
  · exact ⟨id, isModelMap_of_forall_notMem (k := Homeomorph.refl ℂ) fun _ _ => rfl, image_id _,
      fun _ _ => image_id _, image_id _⟩
  · refine ⟨ρ ∘ ρ, hρ.comp hρ, by rw [image_comp, hρv, hρv], fun p hp => ?_,
      by rw [image_comp, h0, h1]⟩
    rw [image_comp, hL p hp, hL _ (hρv ▸ mem_image_of_mem ρ hp), Function.comp_apply]
  · exact ⟨ρ, hρ, hρv, hL, h0⟩

/-- The legs of the standard tripod lie below the holes, and in a sector at the lowest point of the
outer circle. -/
theorem im_le_of_mem_leg {p z : ℂ} (hp : p ∈ vertices 2 pantsHoles)
    (hz : z ∈ segment ℝ (-Complex.I) p) :
    z.im ≤ -(1 / 2) ∧ (9 / 5 ≤ ‖z‖ → ‖z‖ ^ 2 / 2 ≤ -z.im) := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [PantsModel.vertices_eq] at hp
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  rcases hp with rfl | rfl | rfl <;>
    simp [leftPoint, rightPoint, outerPoint] at hsq ⊢ <;>
    (refine ⟨by nlinarith, fun h => ?_⟩; rw [hsq])
  all_goals
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 5) h 2
    rw [hsq] at h2
    nlinarith

/-- **The tripods of two charts** of a pair of pants are joined. -/
theorem IsChartOf.starsJoined (hφ : IsChartOf X C P U φ) (hψ : IsChartOf X C P U ψ)
    (hC : IsCutSystem I C P) : StarsJoined X C P U (chartStar φ) (chartStar ψ) := by
  have hout : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles := mem_pantsCircles.2 (.inl rfl)
  have hsub : ∀ {K}, K ∈ circles 2 pantsHoles → K ⊆ holedDisc 2 pantsHoles := fun hK z hz =>
    mem_pants_iff.2 (.inr ⟨_, hK, hz⟩)
  obtain ⟨g₀, g₀', hc₀, hc₀', hm₀, hm₀', hl₀, hr₀, heq₀, ho₀⟩ :=
    exists_chartChange hφ.1 hψ.1 (hφ.2.trans hψ.2.symm)
  -- a symmetry brings the outer circle to the right place
  obtain ⟨σ, hσ, hσv, hσL, hσ0⟩ :=
    exists_rotation (exists_image_circle hc₀ hc₀' hm₀ hm₀' hl₀ hr₀ ho₀ hout)
  have hχ := hφ.comp hσ
  refine .trans hχ.isStar (starsJoined_rotation hσv hσL φ).symm ?_
  obtain ⟨g, g', hc, hc', hm, hm', hl, hr, heq, ho⟩ :=
    exists_chartChange hχ.1 hψ.1 (hχ.2.trans hψ.2.symm)
  have hσg : EqOn (σ ∘ g) g₀ (holedDisc 2 pantsHoles) := by
    refine EqOn.of_subset_closure (s := openHoledDisc 2 pantsHoles) (fun z hz => ?_)
      (hσ.continuousOn.comp hc hm) hc₀ (openHoledDisc_subset 2 _) closure_pants.ge
    have hzK := openHoledDisc_subset 2 _ hz
    exact hφ.1.2.1 (hσ.bijOn_open.mapsTo ((ho z hzK).2 hz)) ((ho₀ z hzK).2 hz)
      ((heq hzK).trans (heq₀ hzK).symm)
  have hg0 : g '' sphere 0 2 = sphere 0 2 := by
    refine (hσ.bijOn.injOn.image_eq_image_iff
      (hsub (exists_image_circle hc hc' hm hm' hl hr ho hout)) (hsub hout)).1 ?_
    rw [← image_comp, (hσg.mono (hsub hout)).image_eq, hσ0]
  have hv : MapsTo g (vertices 2 pantsHoles) (vertices 2 pantsHoles) := fun v hv => by
    obtain ⟨K, hK, hvK⟩ := exists_circle_of_vertex two_pos hv
    have hgK := exists_image_circle hc hc' hm hm' hl hr ho hK
    obtain ⟨v', hv', hvK'⟩ := exists_vertex_mem zero_le_two hgK
    have h1 : (φ ∘ σ) (g v) ∈ P ∪ X.markedPoints :=
      heq (hsub hK hvK) ▸ hψ.1.2.2.2.2.2 hv
    rwa [IsCutSystem.eq_of_mem_circle hC hχ.1 hgK (mem_image_of_mem g hvK) hvK' h1
      (hχ.1.2.2.2.2.2 hv')]
  have hor : ∃ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt g z := by
    have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := by
      simp [openHoledDisc, pantsHoles]
      norm_num
    refine ⟨0, h0, (preservesOrientationAt_comp_iff
      (hχ.1.2.2.2.1 _ ((ho _ (openHoledDisc_subset 2 _ h0)).2 h0))
      (isOpen_openHoledDisc 2 pantsHoles) (hc.mono (openHoledDisc_subset 2 _))
      (hl.injOn.mono (openHoledDisc_subset 2 _)) h0).1 ((hψ.1.2.2.2.1 0 h0).congr ?_)⟩
    filter_upwards [(isOpen_openHoledDisc 2 _).mem_nhds h0] with w hw
    exact (heq (openHoledDisc_subset 2 _ hw)).symm
  obtain ⟨G, hG, hGs⟩ := exists_modelHomeo_eqOn hc hc' hm hm' hl hr ho hg0 hv hor
  obtain ⟨w, hw, hiso⟩ := exists_mem_closure_modelIsotopic le_rfl hG
  have hχw := hχ.comp_pantsConj (isModelHomeo_of_mem_closure le_rfl hw)
  have he : chartStar ψ = chartStar (((φ ∘ σ) ∘ pantsConj w) ∘ pantsConj (w⁻¹ * G)) := by
    refine chartStar_congr fun p hp z hz => ?_
    have hz' := im_le_of_mem_leg hp hz
    rw [← heq (leg_subset hp hz)]
    show (φ ∘ σ) (g z) = (φ ∘ σ) ((pantsConj w * pantsConj (w⁻¹ * G)) z)
    rw [hGs z (leg_subset hp hz) hz'.1 hz'.2, ← map_mul, mul_inv_cancel_left]
  rw [he]
  exact (hχ.starsJoined_word hC hw).trans hχw.isStar
    (hχw.starsJoined_isotopy hC (isotopicThrough_pantsConj hiso))

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The star of a pair of pants is the standard tripod in some chart. -/
theorem exists_chartStar {R : ℝ} {a : Finset ℂ} {G₀ D₀ : Set (Set ℂ)} (h2 : a.card = 2)
    (hG : IsStandardGraph R a G₀ D₀) (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) :
    ∃ χ, IsChartOf X C P (φ '' openHoledDisc R a) χ ∧
      (chartStar χ).1 = (fun s => φ '' s) '' G₀ := by
  obtain ⟨ha, hd, v, hv, hv', rfl, -⟩ := hG
  obtain ⟨σ, hσ, he⟩ := exists_isModelMap_star ha hd h2 hv hv'
  refine ⟨φ ∘ σ, ⟨(hσ.isPieceChart hφ).1, (hσ.isPieceChart hφ).2⟩, ?_⟩
  rw [← he, image_image, image_image]
  exact image_congr fun p _ => image_comp φ σ _

/-- **Any two stars** of a pair of pants are joined. -/
theorem starsJoined_pants (hC : IsCutSystem I C P) {R R' : ℝ} {a a' : Finset ℂ}
    {G G' D D' : Set (Set ℂ)} (h2 : a.card = 2) (h2' : a'.card = 2)
    (hG : IsStandardGraph R a G D) (hG' : IsStandardGraph R' a' G' D')
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ)
    (hψ : IsPieceChart X C (P ∪ X.markedPoints) R' a' ψ)
    (h : φ '' openHoledDisc R a = ψ '' openHoledDisc R' a') (B B' : Set (Set S)) :
    StarsJoined X C P (φ '' openHoledDisc R a) ((fun s => φ '' s) '' G, B)
      ((fun s => ψ '' s) '' G', B') := by
  obtain ⟨χ, hχ, he⟩ := exists_chartStar h2 hG hφ
  obtain ⟨χ', hχ', he'⟩ := exists_chartStar h2' hG' hψ
  rw [← h] at hχ'
  exact .trans hχ.isStar (.of_eq he.symm) (.trans hχ'.isStar (hχ.starsJoined hχ' hC) (.of_eq he'))

end FurtherTheorems.MaximalMarkings

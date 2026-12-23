/-
Good plans of insertions exist.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Blend
import Canon.Lemmas.Lasagna.GlTwo.Insert.ChartChange
import Canon.Lemmas.Lasagna.GlTwo.Insert.MiddleChart
import Canon.Lemmas.Lasagna.GlTwo.Insert.Plan
import Canon.Lemmas.Lasagna.GlTwo.Insert.RadialShrink
import Canon.Lemmas.Lasagna.GlTwo.Reading.FrameValue

/-!
# Good plans of insertions

The view is a rotation that takes the pole off the outer link.  The coordinates of the middle ball
gather the middle link in the cap, carry a small ball over the inner balls and are the view seen
from the cone point near the centre.  The radial change spreads the core over a ball beyond that
small one.  The width of the collars is then chosen below all that has to hold near the closed
balls, and the radii below all that has to hold near the cone points.

## Main result

* `Lasagna.GlTwo.exists_insertPlan`: for every insertion, core and cap there is a good plan.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric CompactFamily

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- What holds near the closed ball holds on a slightly larger one. -/
theorem exists_pos_forall_of_eventually_nhdsSet {p : E4 → Prop}
    (h : ∀ᶠ v in 𝓝ˢ (closedBall (0 : E4) 1), p v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖v‖ ≤ 1 + 2 * δ → p v := by
  obtain ⟨U, hU, hsub, hp⟩ := eventually_nhdsSet_iff_exists.1 h
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E4) 1).exists_cthickening_subset_open hU hsub
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  exact ⟨δ / 2, half_pos hδ, fun v hv =>
    hp v (hδU (mem_closedBall_zero_iff.2 (by linarith)))⟩

/-- An open set over the image of a ball holds the images near it. -/
theorem eventually_ball_mem (b : Ball (Manifold.Orientation.euclidean 4)) {O : Set E4}
    (hO : IsOpen O) (hsub : b.image ⊆ O) :
    ∀ᶠ v in 𝓝ˢ (closedBall (0 : E4) 1), b.toFun v ∈ O := by
  obtain ⟨he, hs, -, -, -⟩ := ballChart_spec b
  refine eventually_of_mem (((ballChart b).continuousOn.isOpen_inter_preimage
    (ballChart b).open_source hO).mem_nhdsSet.2 fun v hv => ⟨hs hv, ?_⟩) fun v hv => he ▸ hv.2
  show ballChart b v ∈ O
  rw [he]
  exact hsub ⟨v, hv, rfl⟩

/-- The points seen in a cap round the south are a neighbourhood of it, which misses the pole. -/
theorem image_skyPoint_ball {ε : ℝ} (hε : 0 < ε) :
    skyPoint '' ball 0 ε ∈ 𝓝 (skyPoint 0) ∧ Pole.pole ∉ skyPoint '' ball 0 ε := by
  refine ⟨((Knot.isOpenEmbedding_stereoInv.isOpenMap.comp
    Knot.mirrorMap.toHomeomorph.isOpenMap) _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self hε, rfl⟩, ?_⟩
  rintro ⟨y, -, e⟩
  have h : skyPoint y ∈ ({Knot.spherePole}ᶜ : Set S3) := by
    rw [← Knot.range_stereoInv_eq_compl_pole]
    exact mem_range_self _
  exact h (e.trans spherePole_eq_pole.symm)

/-- The radial change that spreads the core. -/
theorem exists_spreadingChange {ρ c : ℝ} (hρ : 0 < ρ) (hρc : ρ ≤ c) (hc : c < 1) :
    ∃ M : BallChange ℝ, (∀ s y, ‖y‖ ≤ ρ → M.coord (s, y) = (c / ρ) • y) ∧
      (∀ s y, ρ ≤ ‖y‖ → ‖y‖ ≤ 1 → ∃ r, c ≤ r ∧ r ≤ 1 ∧ M.coord (s, y) = r • (‖y‖⁻¹ • y) ∧
        (‖y‖ = 1 → r = 1)) ∧
      (∀ s x, ‖x‖ ≤ c → M.coordInv (s, x) = (ρ / c) • x) := by
  have hc0 := hρ.trans_le hρc
  obtain ⟨k, φ, hφ, hφk, hkpos, hkp, hkq, hmono⟩ := exists_radialShrink (div_pos hρ hc0)
    ((div_le_one hc0).2 hρc) hc0 (show c < (c + 1) / 2 by linarith)
  have hsub : closedBall (0 : E4) ((c + 1) / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by linarith)
  have hinv : ∀ y, φ 1 (invFun (φ 1) y) = y := rightInverse_invFun (hφ.bijective 1).2
  have hsmall : ∀ x : E4, ‖x‖ ≤ c → φ 1 x = (ρ / c) • x := fun x hx => by
    rw [hφk, hkp _ hx]
  have hfar : ∀ r, 1 ≤ r → r * k r = r := fun r hr => by rw [hkq r (by linarith), mul_one]
  refine ⟨isotopyChange hφ.inverse hsub, fun s y hy => ?_, fun s y hy hy1 => ?_,
    fun s x hx => ?_⟩
  · have h : φ 1 ((c / ρ) • y) = y := by
      rw [hsmall _ (by rw [norm_smul, Real.norm_of_nonneg (div_pos hc0 hρ).le, div_mul_eq_mul_div,
        div_le_iff₀ hρ]; exact mul_le_mul_of_nonneg_left hy hc0.le), smul_smul,
        div_mul_div_cancel₀ hc0.ne', div_self hρ.ne', one_smul]
    exact (hφ.bijective 1).1 ((hinv y).trans h.symm)
  · set x := invFun (φ 1) y
    have e : k ‖x‖ • x = y := (hφk x).symm.trans (hinv y)
    have hn : ‖y‖ = ‖x‖ * k ‖x‖ := by
      rw [← e, norm_smul, Real.norm_of_nonneg (hkpos _).le, mul_comm]
    have hge : c ≤ ‖x‖ := not_lt.1 fun hlt => by
      have h := hmono (norm_nonneg x) hc0.le hlt
      simp only [← hn, hkp c le_rfl, mul_div_cancel₀ _ hc0.ne'] at h
      linarith
    refine ⟨‖x‖, hge, not_lt.1 fun hlt => ?_, ?_, fun h1 => ?_⟩
    · rw [hn, hfar _ hlt.le] at hy1
      linarith
    · show x = _
      rw [hn, ← e, smul_smul, smul_smul]
      have hx := (hc0.trans_le hge).ne'
      rw [show ‖x‖ * (‖x‖ * k ‖x‖)⁻¹ * k ‖x‖ = 1 by
        have hk := (hkpos ‖x‖).ne'
        field_simp, one_smul]
    · exact hmono.injOn (norm_nonneg x) (zero_le_one (α := ℝ))
        (show ‖x‖ * k ‖x‖ = 1 * k 1 by rw [← hn, h1, hfar 1 le_rfl])
  · show invFun (invFun (φ 1)) x = _
    refine ((hφ.bijective 1).1.comp fun _ _ h => h) ?_
    have h := leftInverse_invFun (hφ.bijective 1).1 x
    have hb : Injective (invFun (φ 1)) := (hφ.inverse.bijective 1).1
    rw [← hsmall x hx]
    exact congrArg (φ 1) (hb ((rightInverse_invFun (hφ.inverse.bijective 1).2 x).trans
      (h.symm.trans rfl)))

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}

/-- Small constant widths serve for a frame standing still. -/
theorem exists_still_width (F : BallFrame ℝ D) :
    ∃ w : ℝ, 0 < w ∧ ∀ δ, 0 < δ → δ ≤ w →
      IsCollarWidth (F.comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const) fun _ => δ := by
  obtain ⟨w, hw⟩ := exists_collarWidth F
  have h : IsCollarWidth (F.comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const) fun _ => w 0 :=
    ⟨fun _ => hw.pos 0, contDiff_const, fun i _ => hw.mem i 0, fun i j _ => hw.apart i j 0⟩
  exact ⟨w 0, hw.pos 0, fun δ hδ hle =>
    h.of_le h (fun _ => hδ) contDiff_const fun _ => le_max_of_le_left hle⟩

/-- Small constant radii serve at a cone point of a frame standing still. -/
theorem exists_still_radius (F : BallFrame ℝ D) (i : ι) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ ≤ r →
      IsStraightRadius ((F.comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const).chartMap i)
        ((F.comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const).chartDom i) fun _ => δ := by
  obtain ⟨ρ, hρ⟩ := exists_straightRadius (F.isOpen_chartDom i) (F.mem_chartDom_zero i)
    (F.contDiffOn_chartMap i) (F.chartMap_zero i) (F.injective_linearPart i)
  have h : IsStraightRadius
      ((F.comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const).chartMap i)
      ((F.comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const).chartDom i) fun _ => ρ 0 :=
    hρ.comap (F.isOpen_chartDom i) (F.contDiffOn_chartMap i) contDiff_const
  exact ⟨ρ 0, hρ.pos 0, fun δ hδ hle =>
    h.of_le h (fun _ => hδ) contDiff_const fun _ => le_max_of_le_left hle⟩

/-- The coordinates of one ball may be changed to be the offsets near its cone point. -/
theorem exists_germChange (V : BallChange ℝ) (c : ι → BallChange ℝ) (i : ι) (A : BallChange ℝ)
    {C : Set E4} (hC : IsCompact C) (hCb : C ⊆ ball 0 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hA : c i = A) :
    ∃ B : BallChange ℝ, (∀ p x, B.sphereDiffeo p x = A.sphereDiffeo 0 x) ∧
      C ⊆ (fun y => B.coord (0, y)) '' ball 0 a ∧
      ∀ c' : ι → BallChange ℝ, c' i = B →
        ∀ᶠ v in 𝓝 (0 : E4), (frameOf D V c').chartMap i (0, v) = v := by
  subst hA
  set F := frameOf D V c
  set O : Set E4 := (fun v => ((0 : ℝ), v)) ⁻¹' F.chartDom i with hOdef
  have hOo : IsOpen O := (F.isOpen_chartDom i).preimage (continuous_const.prodMk continuous_id)
  have hO0 : (0 : E4) ∈ O := F.mem_chartDom_zero i 0
  have hs : ∀ v ∈ O, ((0 : ℝ), F.chartMap i (0, v)) ∈ (c i).chart.source := fun v hv =>
    (c i).mem_source' 0 _ (le_of_lt hv.2)
  set g : E4 → E4 := fun v => (c i).coord (0, F.chartMap i (0, v))
  have hg : ContDiffOn ℝ ∞ g O := fun v hv =>
    ((((c i).contDiffAt_coord (hs v hv)).comp v (f := fun v => ((0 : ℝ), F.chartMap i (0, v)))
      (contDiffAt_const.prodMk (((F.contDiffOn_chartMap i).contDiffAt
        ((F.isOpen_chartDom i).mem_nhds hv)).comp v
          (f := fun v => ((0 : ℝ), v)) (contDiffAt_const.prodMk contDiffAt_id))))).contDiffWithinAt
  have hg0 : g 0 = (c i).coord (0, 0) :=
    congrArg (fun y => (c i).coord (0, y)) (F.chartMap_zero i 0)
  have hdet : 0 < (fderiv ℝ g 0).det := by
    have h1 : HasFDerivAt (fun v => F.chartMap i (0, v)) (linearPart (F.chartMap i) 0) 0 :=
      (((F.contDiffOn_chartMap i).contDiffAt
        ((F.isOpen_chartDom i).mem_nhds hO0)).differentiableAt (by simp)).hasFDerivAt.comp
          (0 : E4) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : E4))
    have h2 := ((c i).hasFDerivAt_coord ((c i).mem_source' 0 0 (by simp)))
    rw [← F.chartMap_zero i 0] at h2
    rw [show fderiv ℝ g 0 = _ from (h2.comp (f := fun v => F.chartMap i (0, v)) (0 : E4) h1).fderiv,
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      F.linearPart_chartMap, F.chartMap_zero]
    exact mul_pos ((c i).positive' 0) (F.det_coneMapLinear_pos i 0)
  obtain ⟨B, hBs, hB0, hBg, hBC⟩ :=
    (c i).exists_adjustedChange 0 hC hCb ha ha1 (hOo.mem_nhds hO0) hg hg0 hdet
  refine ⟨B, hBs, hBC 0, fun c' hc' => ?_⟩
  subst hc'
  have hplace : (frameOf D V c').place i 0 = F.place i 0 := by
    show V.toView.place (0, _) = V.toView.place (0, _)
    rw [BallFrame.middle, BallFrame.middle, coord_frameOf, coord_frameOf, hB0]
  filter_upwards [hBg 0, hOo.mem_nhds hO0,
    closedBall_mem_nhds (0 : E4) one_pos] with v hv hvO hv1
  rw [mem_closedBall_zero_iff] at hv1
  have hseen : (frameOf D V c').seen i (0, v) = F.seen i (0, v) := by
    simp only [BallFrame.seen, hplace]
    rfl
  have ht : ((0 : ℝ), (ballChart (D.ball i)).symm (F.seen i (0, v)).2) ∈ (c i).chart.target :=
    hvO.1.2
  show (c' i).coordInv (0, (ballChart (D.ball i)).symm ((frameOf D V c').seen i (0, v)).2) = v
  rw [hseen, ← (c i).coord_coordInv ht]
  show (c' i).coordInv (0, g v) = v
  rw [← hv, (c' i).coordInv_coord ((c' i).mem_source' 0 v hv1)]

/-- Within a small radius a cone point of a diagram spread from a core sees only the core. -/
theorem eventually_norm_place_lt {ι' : Type} [Finite ι'] {L' : ι' → SphereLink} {T' : SphereLink}
    (E : Lasagna.Diagram L' T') {M B : BallChange ℝ} {ρ r a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 0 < r) (ha : a ≤ r) (ha1 : a ≤ 1)
    (hM : ∀ x, ‖x‖ ≤ r → M.coordInv (0, x) = (ρ / r) • x) {j : ι'} {y : E4} (hy : ‖y‖ < a)
    (hyB : B.coord (0, y) = (E.ball j).toFun 0) :
    ∀ᶠ v in 𝓝 (0 : E4), ‖spaceToBall (((frameOf E (M.trans B) fun _ => BallChange.still).comap
      (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const).place j 0 + spaceTime v)‖ < ρ := by
  set F := frameOf E (M.trans B) fun _ => BallChange.still with hF
  refine ((contDiff_spaceToBall.continuous.comp
    (continuous_const.add spaceTime.continuous)).norm.continuousAt).eventually_lt_const ?_
  rw [BallFrame.place_comap]
  show ‖spaceToBall (F.place j 0 + spaceTime 0)‖ < ρ
  rw [map_zero, add_zero]
  have hs : (BallChange.still : BallChange ℝ).coord ((0 : ℝ), (0 : E4)) = 0 := rfl
  have hm : F.middle j 0 = B.coord (0, y) := by
    rw [BallFrame.middle, hF, coord_frameOf, hs, hyB]
  have hn : ‖(ρ / r) • y‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hρ hr).le, div_mul_eq_mul_div, div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left (hy.trans_le ha) hρ
  have hp : F.place j 0 = ballToSpace ((ρ / r) • y) := by
    show ballToSpace ((M.trans B).coordInv (0, F.middle j 0)) = _
    rw [hm]
    refine congrArg ballToSpace ?_
    show M.coordInv (0, B.coordInv (0, B.coord (0, y))) = _
    rw [B.coordInv_coord (B.mem_source' 0 y (hy.le.trans ha1)), hM y (hy.le.trans ha)]
  rw [hp, (ballToSpace_spec (hn.trans hρ1)).2]
  exact hn

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D' : Lasagna.Diagram (Sum.elim L₁ L₂) T}

/-- The changes between the parametrisations of an insertion exist. -/
theorem exists_transitions (h : IsInsertion D₁ D₂.ball D₂.surface D'.ball D'.surface) :
    ∃ t : ι₁ ⊕ ι₂ → BallChange ℝ, (∀ i y, ‖y‖ ≤ 1 → (t i).coord (0, y) = y) ∧
      (∀ j, ∀ᶠ v in 𝓝ˢ (closedBall (0 : E4) 1), (D'.ball (.inl j)).toFun
        ((t (.inl j)).coord (0, v)) = (D₂.ball none).toFun ((D₁.ball j).toFun v)) ∧
      ∀ i, ∀ᶠ v in 𝓝ˢ (closedBall (0 : E4) 1), (D'.ball (.inr i)).toFun
        ((t (.inr i)).coord (0, v)) = (D₂.ball (some i)).toFun v := by
  have hl : ∀ j, ∃ c : BallChange ℝ, (∀ y, ‖y‖ ≤ 1 → c.coord (0, y) = y) ∧
      ∀ᶠ v in 𝓝ˢ (closedBall (0 : E4) 1), (D'.ball (.inl j)).toFun (c.coord (0, v)) =
        (D₂.ball none).toFun ((D₁.ball j).toFun v) := fun j => by
    obtain ⟨h1, h1s, h1d, h1d', -⟩ := ballChart_spec (D₁.ball j)
    obtain ⟨h2, h2s, h2d, h2d', -⟩ := ballChart_spec (D₂.ball none)
    set e := (ballChart (D₁.ball j)).trans (ballChart (D₂.ball none))
    have he : ∀ v, e v = (D₂.ball none).toFun ((D₁.ball j).toFun v) := fun v =>
      (congrFun h2 _).trans (congrArg _ (congrFun h1 v))
    obtain ⟨c, hc⟩ := exists_ballTransition (D'.ball (.inl j)) e
      (h2d.comp (h1d.mono inter_subset_left) fun x hx => hx.2)
      (h1d'.comp (h2d'.mono inter_subset_left) fun x hx => hx.2)
      (fun v hv => ⟨h1s hv, h2s (ball_subset_closedBall (D₁.image_subset' j
        ⟨v, hv, (congrFun h1 v).symm⟩))⟩)
      fun v hv => (he v).trans (h.1 j v hv).symm
    exact ⟨c, (hc 0).1, (hc 0).2.mono fun v hv => hv.trans (he v)⟩
  have hr : ∀ i, ∃ c : BallChange ℝ, (∀ y, ‖y‖ ≤ 1 → c.coord (0, y) = y) ∧
      ∀ᶠ v in 𝓝ˢ (closedBall (0 : E4) 1), (D'.ball (.inr i)).toFun (c.coord (0, v)) =
        (D₂.ball (some i)).toFun v := fun i => by
    obtain ⟨h1, h1s, h1d, h1d', -⟩ := ballChart_spec (D₂.ball (some i))
    obtain ⟨c, hc⟩ := exists_ballTransition (D'.ball (.inr i)) (ballChart (D₂.ball (some i))) h1d
      h1d' h1s fun v hv => (congrFun h1 v).trans (h.2.1 i v hv).symm
    exact ⟨c, (hc 0).1, (hc 0).2.mono fun v hv => hv.trans (congrFun h1 v)⟩
  choose tl htl using hl
  choose tr htr using hr
  exact ⟨Sum.elim tl tr, fun i => i.rec (fun j => (htl j).1) fun j => (htr j).1,
    fun j => (htl j).2, fun i => (htr i).2⟩

/-- **Good plans exist.** -/
theorem exists_insertPlan (h : IsInsertion D₁ D₂.ball D₂.surface D'.ball D'.surface) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ S : InsertPlan D₁ D₂ D', S.IsGood ρ ε := by
  -- the view
  obtain ⟨q, hq, -⟩ := exists_notMem_carrier_of_finite T finite_empty
  set V : BallChange ℝ := BallChange.rotation (γ := fun _ => q) contMDiff_const
  -- the middle ball
  obtain ⟨hW, hWpole⟩ := image_skyPoint_ball hε
  obtain ⟨A, hA⟩ := exists_gatherChange (P := ℝ) K (skyPoint 0) hW
  set C : Set E4 := ⋃ j, (D₁.ball j).image
  have hC : IsCompact C := isCompact_iUnion fun j => by
    obtain ⟨he, hs, -, -, -⟩ := ballChart_spec (D₁.ball j)
    exact (isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (he ▸ (ballChart (D₁.ball j)).continuousOn.mono hs)
  obtain ⟨B, hBs, hBC, hBgerm⟩ := exists_germChange (D := D₂) V
    (fun i => i.elim A fun _ => BallChange.still) none A hC (iUnion_subset D₁.image_subset')
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) rfl
  set U : Set E4 := (fun y => B.coord (0, y)) '' ball 0 (1 / 2) with hUdef
  have hU : IsOpen U := (B.slice 0).isOpen_image_of_subset_source isOpen_ball fun y hy =>
    B.mem_source' 0 y (by linarith [mem_ball_zero_iff.1 hy])
  -- the radial change
  set r₀ : ℝ := (max ρ (3 / 4) + 1) / 2 with hr₀def
  have hm1 : max ρ (3 / 4 : ℝ) < 1 := max_lt hρ1 (by norm_num)
  have hρr : ρ ≤ r₀ := by linarith [le_max_left ρ (3 / 4)]
  have hr₀ : 3 / 4 < r₀ := by linarith [le_max_right ρ (3 / 4)]
  have hr₁ : r₀ < 1 := by linarith
  obtain ⟨M, hMc, hMo, hMi⟩ := exists_spreadingChange hρ hρr hr₁
  obtain ⟨t, ht, htl, htr⟩ := exists_transitions h
  -- the frames
  set c₂ : Option ι₂ → BallChange ℝ := fun i => i.elim B fun _ => BallChange.still with hc₂
  set F₁ := (frameOf D₁ (M.trans B) fun _ => BallChange.still).comap
    (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const with hF₁
  set F₂ := (frameOf D₂ V c₂).comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const with hF₂
  -- the width
  obtain ⟨w₁, hw₁0, hw₁⟩ := exists_still_width (frameOf D₁ (M.trans B) fun _ => BallChange.still)
  obtain ⟨w₂, hw₂0, hw₂⟩ := exists_still_width (frameOf D₂ V c₂)
  obtain ⟨w₃, hw₃0, hw₃⟩ := exists_still_width (frameOf D' V t)
  obtain ⟨w₀, hw₀0, hw₀⟩ := exists_pos_forall_of_eventually_nhdsSet
    ((eventually_all.2 htl).and ((eventually_all.2 htr).and (eventually_all.2 fun j =>
      eventually_ball_mem (D₁.ball j) hU ((subset_iUnion _ j).trans hBC))))
  set δ := min w₀ (min w₁ (min w₂ w₃))
  have hδ : 0 < δ := lt_min hw₀0 (lt_min hw₁0 (lt_min hw₂0 hw₃0))
  have hδ₀ : δ ≤ w₀ := min_le_left _ _
  have hδ₁ : δ ≤ w₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ w₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃ : δ ≤ w₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the radii
  choose s₁ hs₁0 hs₁ using exists_still_radius (frameOf D₁ (M.trans B) fun _ => BallChange.still)
  choose s₂ hs₂0 hs₂ using exists_still_radius (frameOf D₂ V c₂)
  have hcore : ∀ j, ∀ᶠ v in 𝓝 (0 : E4), ‖spaceToBall (F₁.place j 0 + spaceTime v)‖ < ρ := by
    intro j
    obtain ⟨y, hy, e⟩ := hBC (mem_iUnion.2 ⟨j, (0 : E4), mem_closedBall_self zero_le_one, rfl⟩)
    exact eventually_norm_place_lt D₁ hρ hρ1 (by linarith) (a := 1 / 2) (by linarith) (by norm_num)
      (hMi 0) (mem_ball_zero_iff.1 hy) e
  choose e₁ he₁0 he₁ using fun j => nhds_basis_closedBall.eventually_iff.1 (hcore j)
  obtain ⟨e₂, he₂0, he₂⟩ := nhds_basis_closedBall.eventually_iff.1 (hBgerm c₂ rfl)
  -- the plan
  let := Fintype.ofFinite ι₁
  let := Fintype.ofFinite ι₂
  refine ⟨{ view := V, middle := B, shrink := M, transition := t
            flow := ⟨1 / 2, 3 / 4, δ, by norm_num, by norm_num, by norm_num, hδ⟩
            core := r₀, bound := (r₀ + 1) / 2
            innerRadius := fun j => min (s₁ j) (e₁ j)
            outerRadius := fun i => min (s₂ i) (min e₂ r₀)
            innerTwist := fun j => F₁.fitTwist 0 j
            outerTwist := fun i => F₂.fitTwist 0 (some i) }, ?_⟩
  exact {
    view_pole := (BallChange.sphereDiffeo_rotation_pole (γ := fun _ => q) contMDiff_const 0).symm
      ▸ hq
    cap := fun x hx => by
      obtain ⟨y, hy, e⟩ := hA 0 x (hBs 0 x ▸ hx)
      exact ⟨y, mem_ball_zero_iff.1 hy, e.symm⟩
    middle_pole := fun hx => hWpole (hA 0 _ (hBs 0 Pole.pole ▸ hx))
    rho_le := hρr
    rim_lt_core := hr₀
    core_lt := show r₀ < (r₀ + 1) / 2 by linarith
    bound_lt := show (r₀ + 1) / 2 < 1 by linarith
    shrink_core := fun y hy => hMc 0 y hy
    shrink_off := fun y hy hy1 => hMo 0 y hy hy1
    shrink_sphere := Diffeomorph.ext fun x => Subtype.ext <| by
      have hx := mem_sphere_zero_iff_norm.1 x.2
      obtain ⟨r, -, -, e, h1⟩ := hMo 0 x (hx.symm ▸ hρ1.le) hx.le
      show M.coord (0, (x : E4)) = x
      rw [e, h1 hx, hx, inv_one, one_smul, one_smul]
    transition_id := ht
    transition_inl := fun j v hv => (hw₀ v (hv.trans (by linarith))).1 j
    transition_inr := fun i v hv => (hw₀ v (hv.trans (by linarith))).2.1 i
    outer_width := hw₂ δ hδ hδ₂
    inner_width := hw₁ δ hδ hδ₁
    whole_width := fun A' =>
      have h' := hw₃ δ hδ hδ₃
      ⟨h'.pos, h'.contDiff, h'.mem, h'.apart⟩
    collar_inner := fun j v hv => by
      obtain ⟨y, hy, e⟩ := (hw₀ v (hv.trans (by linarith))).2.2 j
      exact ⟨y, mem_ball_zero_iff.1 hy, e⟩
    inner_radius := fun j => hs₁ j _ (lt_min (hs₁0 j) (he₁0 j)) (min_le_left _ _)
    outer_radius := fun i =>
      hs₂ i _ (lt_min (hs₂0 i) (lt_min he₂0 (by linarith))) (min_le_left _ _)
    inner_core := fun j v hv =>
      he₁ j (mem_closedBall_zero_iff.2 (hv.trans (min_le_right _ _)))
    middle_radius := (min_le_right _ _).trans (min_le_right _ _)
    middle_germ := fun v hv => he₂ (mem_closedBall_zero_iff.2
      (hv.trans ((min_le_right _ _).trans (min_le_left _ _))))
    inner_fits := fun j => F₁.fits_fitTwist 0 j 0
    outer_fits := fun i => F₂.fits_fitTwist 0 (some i) 0 }

end Lasagna.GlTwo

end

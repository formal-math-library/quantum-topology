/-
The collars of the middle ball, and the pushed readings of an insertion.
-/
import Canon.Lemmas.Lasagna.GlTwo.Insert.CollarPush
import Canon.Lemmas.Lasagna.GlTwo.Insert.Whole

/-!
# The collar charts of an insertion

The coordinates of the middle ball are a chart in which the flow of a plan keeps the region of the
inner diagram, and followed by the parametrisation of the ball one in which it keeps that of the
whole.  The part that the flow moves meets no inner ball, so the readings of the setups can be
followed by it.

## Main results

* `InsertPlan.IsGood.isCollarChart_inner`, `InsertPlan.IsGood.isCollarChart_middle`: the charts.
* `InsertPlan.IsGood.isPushable_inner`, `InsertPlan.IsGood.isPushable_whole`: the readings.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A change keeps the tangent spaces of the sphere. -/
private theorem inner_fderiv_coordInv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : BallChange P) (p : P) {x w : E4} (hx : ‖x‖ = 1) (hw : ⟪x, w⟫ = 0) :
    ⟪A.coordInv (p, x), fderiv ℝ (fun y => A.coordInv (p, y)) x w⟫ = 0 := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const w).congr_deriv (one_smul ℝ w)).const_add x
  have hN : HasFDerivAt (fun y : E4 => ‖y‖⁻¹ • y) _ x :=
    ((hasDerivAt_inv (norm_ne_zero_iff.2 hx0)).comp_hasFDerivAt x
      (hasFDerivAt_norm_of_ne hx0)).smul (hasFDerivAt_id x)
  have hγ : HasDerivAt (fun t : ℝ => ‖x + t • w‖⁻¹ • (x + t • w)) w 0 :=
    (hN.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_deriv (by simp [hw, hx])
  have hcomp := (A.hasFDerivAt_coordInv (A.mem_target p hx.le)).comp_hasDerivAt_of_eq 0 hγ
    (by simp [hx])
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ≠ 0 :=
    hline.continuousAt.eventually_ne (by simpa using hx0)
  have h0 := hcomp.norm_sq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (hev.mono fun t ht => by
      show ‖A.coordInv (p, ‖x + t • w‖⁻¹ • (x + t • w))‖ ^ 2 = 1
      rw [A.norm_coordInv_eq_one p (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ht)]), one_pow]))
  simpa [hx] using h0

/-- A reading can be followed by a flow in a chart whose moving part misses the inner balls. -/
private theorem isPushable_toReading {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    {D : Lasagna.Diagram L T} {F : BallFrame ℝ D} {Tw : ι → Twist ℝ} (X : ConeSetup F Tw)
    (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
    (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) {d : FlowData}
    {e : OpenPartialHomeomorph E4 E4} (he : d.IsCollarChart e D)
    (hne : ∀ i p v y, ‖v‖ ≤ 1 → d.inner ≤ ‖y‖ → ‖y‖ ≤ 1 + d.width → F.coord i (p, v) ≠ e y) :
    (X.toReading hfit hpole).IsPushable (d.chartPush e) := by
  have hmiss : ∀ i p v, ‖v‖ ≤ 1 →
      F.coord i (p, v) ∉ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner) := by
    rintro i p v hv ⟨y, ⟨hy, hy'⟩, hye⟩
    exact hne i p v y hv (not_lt.1 fun h => hy' (mem_ball_zero_iff.2 h))
      (mem_closedBall_zero_iff.1 hy) hye.symm
  refine he.isPushable _ (fun q hq => hq) (fun p i z hd hq => ?_) (fun p z hz _ => ?_) hpole
    (fun p₀ W hW => X.exists_coneMap_mem p₀ hW) fun q hq hm w ho => ?_
  · have hn : X.IsNear i (p, z) := X.isNear_of_dist_lt hd
    show X.coneMap (p, z) ∉ _
    rw [X.coneMap_of_near hn]
    refine hmiss i p _ (le_of_eq ?_)
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.straightMap_ne_zero hn (hq i)))]
  · show ‖X.coneMap (p, z)‖ = 1
    rw [(X.coneMap_of_nonneg (q := (p, z)) hz).2]
    exact norm_eq_of_mem_sphere _
  · obtain ⟨v, hv⟩ := X.exists_fderiv_coneMap (p := q.1) (z := q.2) hq ho fun i u hu hx =>
      absurd ((show X.coneMap q = F.coord i (q.1, u) from hx) ▸ hm) (hmiss i q.1 u hu.le)
    refine ⟨v, ?_⟩
    have h := ((X.contDiffAt_coneMap hq).differentiableAt (by simp)).hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    rw [show fderiv ℝ (fun u => X.coneMap (q.1, u)) q.2 = _ from h.fderiv] at hv
    exact hv

namespace InsertPlan

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ}
  (hS : S.IsGood ρ ε)
include hS

private theorem IsGood.mem_source_slice {y : E4} (hy : ‖y‖ ≤ 1 + 2 * S.flow.width) :
    y ∈ (S.middle.slice 0).source :=
  (hS.mem_source_middleChart hy).1

/-- Deep inside, the flow moves nothing onto the inner balls. -/
private theorem IsGood.ball_ne_slice (j : ι₁) {v y : E4} (hv : ‖v‖ ≤ 1 + 2 * S.flow.width)
    (hy : ‖y‖ ≤ 1 + 2 * S.flow.width) (hin : S.flow.inner ≤ ‖y‖) :
    (D₁.ball j).toFun v ≠ S.middle.coord (0, y) := fun h => by
  obtain ⟨y', hy', e⟩ := hS.collar_inner j v hv
  have : y' = y := (S.middle.slice 0).injOn
    (hS.mem_source_slice (by linarith [S.flow.inner_lt_rim, S.flow.rim_le_one, S.flow.width_pos]))
    (hS.mem_source_slice hy) (e.trans h)
  exact absurd (this ▸ hy') (not_lt.2 hin)

/-- **The middle coordinates are a collar chart of the inner diagram.** -/
theorem IsGood.isCollarChart_inner : S.flow.IsCollarChart (S.middle.slice 0) D₁ where
  contDiffOn y hy := ((S.middle.contDiffAt_coord hy).comp y (f := fun y => ((0 : ℝ), y))
    (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  contDiffOn_symm y hy := ((S.middle.contDiffAt_coordInv hy).comp y (f := fun y => ((0 : ℝ), y))
    (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  mem_source _ hy := hS.mem_source_slice (mem_closedBall_zero_iff.1 hy)
  sphere y hy h1 := by
    have hs := hS.mem_source_slice (show ‖y‖ ≤ 1 + 2 * S.flow.width by
      linarith [S.flow.width_pos])
    rw [← S.middle.coordInv_coord hs]
    exact S.middle.norm_coordInv_eq_one 0 h1
  region s y hin hy hR := by
    have hs := hS.mem_source_slice (show ‖y‖ ≤ 1 + 2 * S.flow.width by
      linarith [S.flow.width_pos])
    have hy1 : ‖y‖ ≤ 1 := by
      rw [← S.middle.coordInv_coord hs]
      exact S.middle.norm_coordInv_le 0 (mem_closedBall_zero_iff.1 hR.1)
    have hm := S.flow.le_profile (s := s) hy1
    have hmi := S.flow.inner_le_profile (s := s) hin
    rw [← S.flow.norm_map (s, y)] at hm hmi
    refine ⟨mem_closedBall_zero_iff.2 (S.middle.norm_coord_le 0 hm.2), fun hmem => ?_⟩
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hmem
    exact hS.ball_ne_slice j (by linarith [mem_ball_zero_iff.1 hq, S.flow.width_pos])
      (by linarith [hm.2, S.flow.width_pos]) hmi e
  cross u hu hS₁ U g hg hU z := by
    have h1 : ‖S.middle.slice 0 u‖ = 1 := S.middle.norm_coord_eq_one 0 hu
    obtain ⟨f, hf, hfx, hne⟩ := exists_frame_outer D₁ hS₁ h1
    obtain ⟨w, hw, hwz⟩ := hg.exists_preimage_mem_ker (ℓ := innerSL ℝ (S.middle.slice 0 u)) hf
      (hfx ▸ hS₁) (hfx ▸ hU) (by rwa [innerSL_apply_apply]) z
    rw [hfx] at hwz
    refine ⟨w, hwz, ?_, fun _ => hw⟩
    have hu' : S.middle.coordInv (0, S.middle.slice 0 u) = u :=
      S.middle.coordInv_coord (S.middle.mem_source' 0 u hu.le)
    have h2 := inner_fderiv_coordInv S.middle 0 h1 hw
    rwa [hu'] at h2

/-- The part of the middle chart outside the inner one meets no ball of the whole. -/
private theorem IsGood.coord_whole_ne (A : BallChange ℝ) (p : ℝ) (i : ι₁ ⊕ ι₂) {v y : E4}
    (hv : ‖v‖ ≤ 1) (hy : ‖y‖ ≤ 1 + 2 * S.flow.width) (hin : S.flow.inner ≤ ‖y‖) :
    (S.wholeFrame A).coord i (p, v) ≠ S.middleChart y := by
  have hv' : ‖v‖ ≤ 1 + 2 * S.flow.width := by linarith [S.flow.width_pos]
  rcases i with j | i
  · intro h
    obtain ⟨y', hy', e⟩ := hS.exists_whole_inl A p j hv'
    have : y' = y := S.middleChart.injOn (hS.mem_source_middleChart (by
      linarith [S.flow.inner_lt_rim, S.flow.rim_le_one, S.flow.width_pos]))
      (hS.mem_source_middleChart hy) (e.symm.trans h)
    exact absurd (this ▸ hy') (not_lt.2 hin)
  · exact hS.coord_whole_inr_ne A p i hv' hy

/-- **The chart of the middle ball is a collar chart of the whole.** -/
theorem IsGood.isCollarChart_middle
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    S.flow.IsCollarChart S.middleChart D where
  contDiffOn := (ballChart_spec (D₂.ball none)).2.2.1.comp
    (hS.isCollarChart_inner.contDiffOn.mono inter_subset_left) fun _ hy => hy.2
  contDiffOn_symm := hS.isCollarChart_inner.contDiffOn_symm.comp
    ((ballChart_spec (D₂.ball none)).2.2.2.1.mono inter_subset_left) fun _ hy => hy.2
  mem_source _ hy := hS.mem_source_middleChart (mem_closedBall_zero_iff.1 hy)
  sphere y hy h1 := absurd h1 (hS.norm_middleChart_lt (by linarith [S.flow.width_pos])).ne
  region s y hin hy _ := by
    have hm : ‖S.flow.map (s, y)‖ ≤ 1 + 2 * S.flow.width :=
      (S.flow.norm_map_lt (by linarith [S.flow.width_pos])).le
    have hmi : S.flow.inner ≤ ‖S.flow.map (s, y)‖ :=
      (S.flow.inner_le_profile (s := s) hin).trans_eq (S.flow.norm_map (s, y)).symm
    refine ⟨mem_closedBall_zero_iff.2 (hS.norm_middleChart_lt hm).le, fun hmem => ?_⟩
    obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hmem
    have hq1 := (mem_ball_zero_iff.1 hq).le
    have hq' := mem_closedBall_zero_iff.2 hq1
    rcases i with j | i
    · rw [h.1 j q hq', S.middleChart_apply] at e
      obtain ⟨y', hy', e'⟩ := hS.collar_inner j q (by linarith [S.flow.width_pos])
      rw [← e', ← S.middleChart_apply, ← S.middleChart_apply] at e
      exact absurd (S.middleChart.injOn (hS.mem_source_middleChart (by
        linarith [S.flow.inner_lt_rim, S.flow.rim_le_one, S.flow.width_pos]))
        (hS.mem_source_middleChart hm) e ▸ hy') (not_lt.2 hmi)
    · rw [h.2.1 i q hq', ← S.coord_outer_some 0 i, ← S.coord_outer_none 0] at e
      exact hS.outer_width.apart (some i) none 0 q _ (Option.some_ne_none i)
        (by linarith [S.flow.width_pos]) hm e
  cross u hu hSu U g hg hU z := by
    set x := S.middleChart u
    set b := S.middle.coord (0, u)
    have hb : ‖b‖ = 1 := S.middle.norm_coord_eq_one 0 hu
    have hxb : x = (D₂.ball none).toFun b := S.middleChart_apply u
    have hu' : ‖u‖ ≤ 1 + 2 * S.flow.width := by linarith [S.flow.width_pos]
    have hR : x ∈ diagramRegion D₂ := by
      refine ⟨mem_closedBall_zero_iff.2 (hS.norm_middleChart_lt hu').le, fun hmem => ?_⟩
      obtain ⟨_ | i, q, hq, e⟩ := mem_iUnion.1 hmem
      · rw [hxb] at e
        have := eq_of_ball_eq _ (ball_subset_closedBall hq) (mem_closedBall_zero_iff.2 hb.le) e
        exact (mem_ball_zero_iff.1 hq).ne (this ▸ hb)
      · rw [← S.coord_outer_some 0 i] at e
        exact hS.outer_width.apart (some i) none 0 q u (Option.some_ne_none i)
          (by linarith [mem_ball_zero_iff.1 hq, S.flow.width_pos]) hu'
          (e.trans (S.coord_outer_none 0 u).symm)
    have hS₂ : x ∈ D₂.surface.carrier := (mem_insertion_iff_of_mem_region h hR).1 hSu
    obtain ⟨f, hf, hfx, a, hne, hfa⟩ := exists_frame_inner D₂ (i := none) hb (hxb ▸ hS₂)
    rw [← hxb] at hfx
    have hℓ : ⟪u, fderiv ℝ S.middleChart.symm x (fderiv ℝ (D₂.ball none).toFun b a)⟫ ≠ 0 := by
      rw [hxb]
      exact S.outerFrame.inner_coordInv_ball none 0 hu hb
        ((S.middleChart_apply u).symm.trans (S.coord_outer_none 0 u).symm) hne
    rw [← hfa] at hℓ
    obtain ⟨w, hw, hwz⟩ := (equation_outer h hg).exists_preimage_mem_ker
      (ℓ := (innerSL ℝ u).comp (fderiv ℝ S.middleChart.symm x)) hf (hfx ▸ hS₂) (hfx ▸ hU)
      (by rwa [ContinuousLinearMap.comp_apply, innerSL_apply_apply]) z
    rw [hfx] at hwz
    exact ⟨w, hwz, hw, fun h1 => absurd h1 (hS.norm_middleChart_lt hu').ne⟩

/-- **The inner reading can be followed by the flow.** -/
theorem IsGood.isPushable_inner
    (hfit : ∀ j p, (S.innerTwists j).Fits p (S.innerFrame.coneDir j p ⁻¹' (L₁ j).carrier))
    (hpole : ∀ p, S.innerFrame.view.output p Pole.pole ∉ K.carrier) :
    (hS.innerSetup.toReading hfit hpole).IsPushable (S.flow.chartPush (S.middle.slice 0)) :=
  isPushable_toReading _ hfit hpole hS.isCollarChart_inner fun j p v y hv hin hy => by
    rw [S.coord_inner]
    exact hS.ball_ne_slice j (by linarith [S.flow.width_pos])
      (by linarith [S.flow.width_pos]) hin

/-- **A reading of the whole can be followed by the flow.** -/
theorem IsGood.isPushable_whole
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) {A : BallChange ℝ}
    {Tw : ι₁ ⊕ ι₂ → Twist ℝ} (X : ConeSetup (S.wholeFrame A) Tw)
    (hfit : ∀ i p, (Tw i).Fits p ((S.wholeFrame A).coneDir i p ⁻¹' (Sum.elim L₁ L₂ i).carrier))
    (hpole : ∀ p, (S.wholeFrame A).view.output p Pole.pole ∉ T.carrier) :
    (X.toReading hfit hpole).IsPushable (S.flow.chartPush S.middleChart) :=
  isPushable_toReading X hfit hpole (hS.isCollarChart_middle h) fun i p v y hv hin hy =>
    hS.coord_whole_ne A p i hv (by linarith [S.flow.width_pos]) hin

end InsertPlan

end Lasagna.GlTwo

end

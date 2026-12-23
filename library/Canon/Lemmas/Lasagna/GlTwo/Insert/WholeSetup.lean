/-
The setup for the frame of an inserted diagram.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.GlueInverse
import Canon.Lemmas.Lasagna.GlTwo.Coned.Similar
import Canon.Lemmas.Lasagna.GlTwo.Insert.Whole
import Canon.Lemmas.Lasagna.GlTwo.Reading.FrameValue

/-!
# Models of insertions and their setups

A model for a plan puts a scaled core map into the middle chart.  Over the core the frame of the
whole is then the frame of the inner diagram seen through the gluing map, and at the outer balls it
is that of the outer one.  So radii of the two setups, the inner ones scaled, serve for the whole.

## Main definitions and results

* `InsertPlan.Model`: the core map, the map of the middle chart and the view of the whole.
* `InsertPlan.Model.isSimilarOn`: the whole over the core.
* `InsertPlan.Model.setup`: the setup of the whole.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

/-- The offset from the cone point, at size `1`, of the place of an inner point in the cap. -/
def capVector (w : R3 × ℝ) : E4 := spaceTime.symm (glueMap 0 1 (1 / 4) w)

theorem smul_capVector (c : R3 × ℝ) (b : ℝ) (w : R3 × ℝ) :
    c + spaceTime (b • capVector w) = glueMap c b (1 / 4) w := by
  rw [capVector, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simp only [glueMap, Prod.fst_add, Prod.smul_fst, Prod.fst_zero, zero_add, smul_smul, one_mul]
    congr 2
    ring
  · simp [glueMap]

/-- Where `spaceToBall` is in the open ball time is negative. -/
theorem snd_neg_of_norm_spaceToBall_lt {w : R3 × ℝ} (h : ‖spaceToBall w‖ < 1) : w.2 < 0 :=
  not_le.1 fun h0 => h.ne (norm_spaceToBall_eq_one h0)

namespace InsertPlan

/-- A core map of size `b` put into the middle chart of a plan. -/
structure Model (S : InsertPlan D₁ D₂ D) (ρ ε : ℝ) where
  /-- The size. -/
  size : ℝ
  /-- The core map. -/
  coreMap : E4 → E4
  /-- The map of the middle chart. -/
  middleMap : E4 → E4
  /-- The change that gives the view of the whole. -/
  view : BallChange ℝ
  /-- The views are related by the map. -/
  isWholeView : S.IsWholeView view middleMap
  /-- The size is positive. -/
  size_pos : 0 < size
  /-- It is small. -/
  size_le : 16 * size ≤ S.outerRadius none
  /-- The core radius is positive. -/
  rho_pos : 0 < ρ
  /-- It is below `1`. -/
  rho_lt_one : ρ < 1
  /-- The cap has positive radius. -/
  cap_pos : 0 < ε
  /-- The core map is injective. -/
  injective : Injective coreMap
  /-- Only small vectors go into the unit ball. -/
  norm_lt_four : ∀ u, ‖coreMap u‖ ≤ 1 → ‖u‖ < 4
  /-- On the core the core map is the model of space-time, above the cone point. -/
  core : ∀ w, ‖spaceToBall w‖ ≤ ρ → 0 < 1 + w.2 / 4 ∧ coreMap (capVector w) = spaceToBall w
  /-- Over the cap it keeps directions. -/
  cap : ∀ w, ρ ≤ ‖spaceToBall w‖ → ∀ x : R3, ‖x‖ < ε →
    ‖spaceToBall w‖⁻¹ • spaceToBall w = (skyPoint x : E4) →
    0 < 1 + w.2 / 4 ∧ ρ ≤ ‖coreMap (capVector w)‖ ∧
      ‖coreMap (capVector w)‖⁻¹ • coreMap (capVector w) = (skyPoint x : E4)
  /-- And only those points have these directions. -/
  cap_converse : ∀ u, ρ ≤ ‖coreMap u‖ → ∀ x : R3, ‖x‖ < ε →
    ‖coreMap u‖⁻¹ • coreMap u = (skyPoint x : E4) →
    ∃ w, capVector w = u ∧ ρ ≤ ‖spaceToBall w‖ ∧
      ‖spaceToBall w‖⁻¹ • spaceToBall w = (skyPoint x : E4)
  /-- Further out the map is the spin, at radii outside the spread core. -/
  outer : ∀ v, 4 * size ≤ ‖v‖ → ∃ r, S.core ≤ r ∧ (‖v‖ ≤ S.bound → r ≤ S.bound) ∧
    (S.bound ≤ ‖v‖ → r = ‖v‖) ∧ middleMap v = r • (‖v‖⁻¹ •
      spin (Twist.const (0 : R3) 1 one_pos : Twist ℝ) (fun _ => S.outerRadius none) (0, v))
  /-- Near the centre it is the scaled core map, spread. -/
  inner : ∀ v, 2 * ‖v‖ ≤ S.outerRadius none →
    (‖coreMap (size⁻¹ • v)‖ ≤ ρ → middleMap v = (S.core / ρ) • coreMap (size⁻¹ • v)) ∧
    (ρ ≤ ‖coreMap (size⁻¹ • v)‖ → ∃ r, S.core ≤ r ∧ r ≤ S.bound ∧
      middleMap v = r • (‖coreMap (size⁻¹ • v)‖⁻¹ • coreMap (size⁻¹ • v)))

variable {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ} (hS : S.IsGood ρ ε)

include hS in
/-- Within the radius the outer view at the middle place is the chart. -/
theorem IsGood.view_outer_middle {p : ℝ} {v : E4} (hv : ‖v‖ ≤ S.outerRadius none) :
    S.outerFrame.view.toFun (p, S.outerFrame.place none p + spaceTime v) = S.middleChart v := by
  obtain ⟨ht, -⟩ := (hS.outer_radius none).mem p v hv
  have e : S.outerFrame.coord none (p, S.outerFrame.coordInv none (S.outerFrame.seen none (p, v))) =
      S.outerFrame.view.toFun (p, S.outerFrame.place none p + spaceTime v) :=
    S.outerFrame.coord_coordInv none ht
  have hm : S.outerFrame.coordInv none (S.outerFrame.seen none (p, v)) = v := hS.middle_germ v hv
  rw [hm] at e
  rw [← S.coord_outer_none p v]
  exact e.symm

namespace Model

variable (M : S.Model ρ ε)

/-- The similarity of the core: translation part. -/
def origin : R3 × ℝ := S.outerFrame.place none 0 + (0, M.size)

theorem origin_add_smul {w : R3 × ℝ} (hw : w.2 ≤ 1 / 4) :
    M.origin + (M.size * (1 / 4)) • w =
      glueMap (S.outerFrame.place none 0) M.size (1 / 4) w := by
  refine Prod.ext ?_ ?_
  · simp [origin, glueMap, glueSpread_of_le hw]
  · simp [origin, glueMap]
    ring

theorem norm_capVector_lt (M : S.Model ρ ε) {w : R3 × ℝ} (hw : ‖spaceToBall w‖ ≤ ρ) : ‖capVector w‖ < 4 :=
  M.norm_lt_four _ (by rw [(M.core w hw).2]; exact hw.trans M.rho_lt_one.le)

theorem two_mul_norm_le (M : S.Model ρ ε) {u : E4} (hu : ‖u‖ < 4) : 2 * ‖M.size • u‖ ≤ S.outerRadius none := by
  rw [norm_smul, Real.norm_of_nonneg M.size_pos.le]
  nlinarith [M.size_pos, M.size_le, mul_lt_mul_of_pos_left hu M.size_pos]

include hS

/-- **Over the core the whole is seen as the inner diagram is.** -/
theorem view_core {p : ℝ} {w : R3 × ℝ} (hw : ‖spaceToBall w‖ ≤ ρ) :
    (S.wholeFrame M.view).view.toFun
        (p, glueMap (S.outerFrame.place none 0) M.size (1 / 4) w) =
      (D₂.ball none).toFun (S.innerFrame.view.toFun (p, w)) := by
  have hv := M.two_mul_norm_le (M.norm_capVector_lt hw)
  have hn : ‖M.size • capVector w‖ ≤ S.outerRadius none := by
    linarith [norm_nonneg (M.size • capVector w)]
  have hm := hS.middle_radius
  have h1 := hS.view_outer_middle (p := p) hn
  rw [show S.outerFrame.place none p = S.outerFrame.place none 0 from rfl, smul_capVector] at h1
  have h2 := (M.inner _ hv).1
  rw [inv_smul_smul₀ M.size_pos.ne', (M.core w hw).2] at h2
  rw [M.isWholeView.view_eq hS (by linarith [hS.core_lt, hS.bound_lt, S.flow.width_pos]) h1,
    h2 hw, middleChart_apply, view_inner, hS.shrink_core _ hw]

/-- The part of space-time over the open core. -/
theorem isSimilarOn (p : ℝ) :
    S.innerFrame.IsSimilarOn (S.wholeFrame M.view) p p Sum.inl (D₂.ball none).toFun
      M.origin (M.size * (1 / 4)) {w | w.2 < 0 ∧ ‖spaceToBall w‖ < ρ} where
  pos := mul_pos M.size_pos (by norm_num)
  isOpen := (isOpen_lt continuous_snd continuous_const).inter
    (isOpen_lt contDiff_spaceToBall.continuous.norm continuous_const)
  neg w hw := by
    refine ⟨hw.1, ((S.wholeFrame M.view).view.norm_lt_one_iff p _).1 ?_⟩
    rw [M.origin_add_smul (by linarith [hw.1]), M.view_core hS hw.2.le]
    exact mem_ball_zero_iff.1 (D₂.image_subset' none ⟨_, mem_closedBall_zero_iff.2
      (S.innerFrame.view.norm_le_one _ _), rfl⟩)
  place_mem j := by
    refine ⟨(S.innerFrame.place_spec j p).1, ?_⟩
    have h := hS.inner_core j 0 (by simpa using ((hS.inner_radius j).pos 0).le)
    rwa [map_zero, add_zero] at h
  injOn _ hy _ hy' e := eq_of_ball_eq _ hy hy' e
  view w hw := by rw [M.origin_add_smul (by linarith [hw.1]), M.view_core hS hw.2.le]
  sphereCoord j := by
    show (S.transition (.inl j)).sphereDiffeo 0 = BallChange.still.sphereDiffeo 0
    rw [hS.transition_sphereDiffeo]
    exact Diffeomorph.ext fun x => Subtype.ext rfl
  coord j := mem_nhdsSet_iff_forall.2 fun y hy => eventually_of_mem
    ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖y‖ < 1 + 2 * S.flow.width by
        linarith [mem_closedBall_zero_iff.1 hy, S.flow.width_pos]))
    fun v hv => hS.coord_whole_inl M.view p j (le_of_lt hv)

omit hS in
theorem place_whole (i : ι₁ ⊕ ι₂) (p : ℝ) :
    (S.wholeFrame M.view).place i p = (S.wholeFrame M.view).place i 0 := rfl

/-- The radii of the whole. -/
def radius (M : S.Model ρ ε) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim (fun j => M.size * (1 / 4) * S.innerRadius j) fun i => S.outerRadius (some i)

/-- The twists of the whole. -/
def twists (_M : S.Model ρ ε) : ι₁ ⊕ ι₂ → Twist ℝ :=
  Sum.elim S.innerTwists fun i => S.outerTwists (some i)

theorem chartMap_inl {p : ℝ} {j : ι₁} {v : E4} (hv : ‖v‖ ≤ S.innerRadius j) :
    (p, (M.size * (1 / 4)) • v) ∈ (S.wholeFrame M.view).chartDom (.inl j) ∧
      (S.wholeFrame M.view).chartMap (.inl j) (p, (M.size * (1 / 4)) • v) =
        S.innerFrame.chartMap j (p, v) := by
  have hsim := M.isSimilarOn hS 0
  have hd := (hS.inner_radius j).mem 0 v hv
  set x := S.innerFrame.chartMap j (0, v)
  have hx : ‖x‖ ≤ 1 + 2 * S.flow.width := by
    have : ‖x‖ < 1 := hd.2
    linarith [S.flow.width_pos]
  have hO : S.innerFrame.place j 0 + spaceTime v ∈ {w : R3 × ℝ | w.2 < 0 ∧ ‖spaceToBall w‖ < ρ} :=
    ⟨snd_neg_of_norm_spaceToBall_lt ((hS.inner_core j v hv).trans M.rho_lt_one),
      hS.inner_core j v hv⟩
  have h1 : (S.wholeFrame M.view).seen (.inl j) (p, (M.size * (1 / 4)) • v) =
      (p, (S.wholeFrame M.view).coord (.inl j) (p, x)) := by
    show (p, (S.wholeFrame M.view).view.toFun (p, (S.wholeFrame M.view).place (.inl j) p +
      spaceTime ((M.size * (1 / 4)) • v))) = _
    rw [M.place_whole, hsim.place_eq, map_smul, add_assoc, ← smul_add,
      show (S.wholeFrame M.view).view.toFun (p, _) = _ from hsim.view _ hO,
      hS.coord_whole_inl M.view p j hx]
    exact Prod.ext rfl (congrArg (D₂.ball none).toFun (S.innerFrame.coord_coordInv j hd.1).symm)
  have hs := (S.wholeFrame M.view).mem_source' (.inl j) p x hd.2.le
  have h2 : (S.wholeFrame M.view).coordInv (.inl j)
      ((S.wholeFrame M.view).seen (.inl j) (p, (M.size * (1 / 4)) • v)) = x := by
    rw [h1, (S.wholeFrame M.view).coordInv_coord _ hs]
  exact ⟨⟨h1 ▸ (S.wholeFrame M.view).mem_target _ hs, lt_of_eq_of_lt (congrArg _ h2) hd.2⟩, h2⟩

omit hS in
/-- In a frame that stands still only the offsets matter for the differential. -/
theorem _root_.Lasagna.GlTwo.fderiv_snd_eq {G : ℝ × E4 → E4} {p : ℝ} {v : E4}
    (hG : DifferentiableAt ℝ G (p, v)) (w : E4) :
    fderiv ℝ G (p, v) (0, w) = fderiv ℝ (fun x => G (p, x)) v w := by
  rw [show fderiv ℝ (fun x => G (p, x)) v = _ from
    (hG.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) p v)).fderiv]
  rfl

theorem isStraightRadius_inl (j : ι₁) :
    IsStraightRadius ((S.wholeFrame M.view).chartMap (.inl j))
      ((S.wholeFrame M.view).chartDom (.inl j)) fun _ => M.radius (.inl j) := by
  set l := M.size * (1 / 4)
  have hl : 0 < l := mul_pos M.size_pos (by norm_num)
  have h₁ := hS.inner_radius j
  set F := S.wholeFrame M.view
  have hlin : ∀ p v, linearPart (F.chartMap (.inl j)) p (l • v) =
      linearPart (S.innerFrame.chartMap j) p v := fun p v => by
    have e := (M.isSimilarOn hS 0).linearPart_eq j v
    simp only [BallFrame.linearPart_chartMap] at e ⊢
    exact e
  have hscale : ∀ {v : E4}, ‖v‖ ≤ M.radius (.inl j) → ∃ u, v = l • u ∧ ‖u‖ ≤ S.innerRadius j :=
    fun {v} hv => ⟨l⁻¹ • v, (smul_inv_smul₀ hl.ne' v).symm, by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
      exact hv⟩
  refine ⟨fun _ => mul_pos hl (h₁.pos 0), contDiff_const, fun p v hv => ?_, fun p v hv => ?_,
    fun p => ?_⟩
  · obtain ⟨u, rfl, hu⟩ := hscale hv
    exact (M.chartMap_inl hS hu).1
  · obtain ⟨u, rfl, hu⟩ := hscale hv
    rw [(M.chartMap_inl hS hu).2, hlin]
    exact h₁.small p u hu
  · obtain ⟨m, hm, hlow, hnear⟩ := h₁.near p
    refine ⟨m / l, div_pos hm hl, fun w => ?_, fun v hv w => ?_⟩
    · have h := hlow (l⁻¹ • w)
      rw [← hlin p, smul_inv_smul₀ hl.ne', norm_smul, norm_inv, Real.norm_of_nonneg hl.le] at h
      rwa [div_eq_mul_inv, mul_assoc]
    · obtain ⟨u, rfl, hu⟩ := hscale hv
      have hd := (M.chartMap_inl hS (p := p) hu).1
      have hG := ((F.contDiffOn_chartMap (.inl j)).contDiffAt
        ((F.isOpen_chartDom _).mem_nhds hd)).differentiableAt (n := ∞) (by simp)
      have hG₁ := ((S.innerFrame.contDiffOn_chartMap j).contDiffAt
        ((S.innerFrame.isOpen_chartDom j).mem_nhds (h₁.mem p u hu))).differentiableAt
          (n := ∞) (by simp)
      have hev : (fun x => F.chartMap (.inl j) (p, l • x)) =ᶠ[𝓝 u]
          fun x => S.innerFrame.chartMap j (p, x) := by
        have hx : ∀ᶠ x in 𝓝 u, (p, x) ∈ S.innerFrame.chartDom j ∧
            S.innerFrame.place j 0 + spaceTime x ∈
              {z : R3 × ℝ | z.2 < 0 ∧ ‖spaceToBall z‖ < ρ} :=
          Filter.Eventually.and (((S.innerFrame.isOpen_chartDom j).preimage
            (continuous_const.prodMk continuous_id)).mem_nhds (h₁.mem p u hu))
          ((continuous_const.add spaceTime.continuous).continuousAt.eventually
            ((M.isSimilarOn hS 0).isOpen.mem_nhds
              ⟨snd_neg_of_norm_spaceToBall_lt ((hS.inner_core j u hu).trans M.rho_lt_one),
                hS.inner_core j u hu⟩))
        filter_upwards [hx] with x hx
        exact (M.isSimilarOn hS 0).chartMap_eq j hx.1 hx.2 (hS.coord_whole_inl M.view 0 j (by
          have : ‖S.innerFrame.chartMap j (0, x)‖ < 1 := hx.1.2
          linarith [S.flow.width_pos]))
      have e := ((hG.hasFDerivAt.comp (l • u) (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (l • u))).comp u
        ((hasFDerivAt_id u).const_smul l)).fderiv.symm.trans hev.fderiv_eq
      have e' := congrArg (fun A : E4 →L[ℝ] E4 => A (l⁻¹ • w)) e
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_inv_smul₀ hl.ne', ← fderiv_snd_eq hG₁] at e'
      have h := hnear u hu (l⁻¹ • w)
      rw [← hlin p, smul_inv_smul₀ hl.ne', ← e', norm_smul, norm_inv,
        Real.norm_of_nonneg hl.le] at h
      exact h.trans (le_of_eq (by ring))

theorem isStraightRadius_inr (i : ι₂) :
    IsStraightRadius ((S.wholeFrame M.view).chartMap (.inr i))
      ((S.wholeFrame M.view).chartDom (.inr i)) fun _ => M.radius (.inr i) := by
  have h₂ := hS.outer_radius (some i)
  set F := S.wholeFrame M.view
  have hlin : ∀ p, linearPart (F.chartMap (.inr i)) p =
      linearPart (S.outerFrame.chartMap (some i)) p := fun p => by
    rw [linearPart, linearPart, (M.isWholeView.eventually_chartMap_inr hS p i).fderiv_eq]
  refine ⟨h₂.pos, contDiff_const, fun p v hv => ((M.isWholeView.chartMap_inr hS) (h₂.mem p v hv)).1,
    fun p v hv => ?_, fun p => ?_⟩
  · rw [(M.isWholeView.chartMap_inr hS (h₂.mem p v hv)).2, hlin]
    exact h₂.small p v hv
  · obtain ⟨m, hm, hlow, hnear⟩ := h₂.near p
    refine ⟨m, hm, fun w => hlin p ▸ hlow w, fun v hv w => ?_⟩
    rw [hlin, Filter.EventuallyEq.fderiv_eq (eventually_of_mem
      ((S.outerFrame.isOpen_chartDom (some i)).mem_nhds (h₂.mem p v hv))
        fun x hx => (M.isWholeView.chartMap_inr hS hx).2)]
    exact hnear v hv w

/-- **The setup of the whole.** -/
def setup : ConeSetup (S.wholeFrame M.view) M.twists where
  width _ := S.flow.width
  isWidth' := hS.whole_width M.view
  radius i _ := M.radius i
  isRadius'
    | .inl j => M.isStraightRadius_inl hS j
    | .inr i => M.isStraightRadius_inr hS i

/-- Its twists fit. -/
theorem fits (i : ι₁ ⊕ ι₂) (p : ℝ) :
    (M.twists i).Fits p ((S.wholeFrame M.view).coneDir i p ⁻¹' (Sum.elim L₁ L₂ i).carrier) := by
  rcases i with j | i
  · show (S.innerTwists j).Fits p ((S.wholeFrame M.view).coneDir (.inl j) 0 ⁻¹' (L₁ j).carrier)
    rw [(M.isSimilarOn hS 0).coneDir_eq j]
    exact Twist.Fits.of_eq (hS.inner_fits j) rfl rfl
  · show (S.outerTwists (some i)).Fits p
      ((S.wholeFrame M.view).coneDir (.inr i) 0 ⁻¹' (L₂ i).carrier)
    rw [M.isWholeView.coneDir_inr hS 0 i]
    exact Twist.Fits.of_eq (hS.outer_fits i) rfl rfl

end Model

end InsertPlan

end Lasagna.GlTwo

end

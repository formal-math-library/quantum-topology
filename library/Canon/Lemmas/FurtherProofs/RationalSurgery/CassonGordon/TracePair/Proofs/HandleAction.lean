/-
The action and the level of the cover of a collar with its handle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EquivariantGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.Handle

/-!
# Action and level of the filled cover

The roots of unity act on the cover with its handle, freely off the new origin.  On it there is a
nonnegative invariant function, the level, whose sublevel sets are compact: it is `e ^ t` times a
profile of the belt along the collar and extends over the handle.

## Main definitions and results

* `Knot.CassonGordon.Collar.eq_one_of_smul_eq_filled`: the action is free off the origin.
* `Knot.CassonGordon.Collar.level`, `Knot.CassonGordon.Collar.isCompact_level_le`.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface (pairEquiv cornerRot)

/-- The excess of a radius over one: `R - R⁻¹` from one on, zero before. -/
def excess (R : ℝ) : ℝ := max 0 (R - (max 1 R)⁻¹)

/-- The excess is continuous. -/
theorem continuous_excess : Continuous excess :=
  continuous_const.max (continuous_id.sub ((continuous_const.max continuous_id).inv₀
    fun R => (zero_lt_one.trans_le (le_max_left 1 R)).ne'))

/-- The excess from one on. -/
theorem excess_of_one_le {R : ℝ} (h : 1 ≤ R) : excess R = R - R⁻¹ := by
  rw [excess, max_eq_right h, max_eq_right (sub_nonneg.2 ((inv_le_one_of_one_le₀ h).trans h))]

/-- The excess up to one. -/
theorem excess_of_le_one {R : ℝ} (h : R ≤ 1) : excess R = 0 := by
  rw [excess, max_eq_left h, inv_one, max_eq_left (by linarith)]

/-- The excess is positive exactly above one. -/
theorem excess_pos_iff {R : ℝ} : 0 < excess R ↔ 1 < R := by
  refine ⟨fun h => not_le.1 fun hR => h.ne' (excess_of_le_one hR), fun h => ?_⟩
  rw [excess_of_one_le h.le, sub_pos]
  exact (inv_lt_one_of_one_lt₀ h).trans h

/-- The radius less one is at most the excess. -/
theorem sub_one_le_excess (R : ℝ) : R - 1 ≤ excess R := by
  rcases le_or_gt R 1 with h | h
  · rw [excess_of_le_one h]
    linarith
  · rw [excess_of_one_le h.le]
    linarith [inv_le_one_of_one_le₀ h.le]

/-- The stretch multiplies the excess. -/
theorem excess_norm_discStretch {s : ℝ} (hs : 0 < s) (z : ℂ) :
    excess ‖discStretch s z‖ = s * excess ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [excess_of_le_one]
  have hp := norm_pos_iff.2 hz
  rw [norm_discStretch hs hz]
  rcases le_or_gt ‖z‖ 1 with h | h
  · rw [excess_of_le_one h, mul_zero, excess_of_le_one]
    rw [← hyperbolicRadius_zero]
    refine strictMono_hyperbolicRadius.monotone (mul_nonpos_of_nonneg_of_nonpos hs.le ?_)
    linarith [(one_le_inv₀ hp).2 h]
  · have h' : 0 < s * (‖z‖ - ‖z‖⁻¹) := mul_pos hs (by linarith [inv_lt_one_of_one_lt₀ h])
    rw [excess_of_one_le h.le, excess_of_one_le (one_lt_hyperbolicRadius h').le,
      hyperbolicRadius_sub_inv]

/-- The profile of the belt. -/
def beltProfile (w : ℂ) : ℝ := levelScale (excess ‖w‖)

/-- The profile is continuous. -/
theorem continuous_beltProfile : Continuous beltProfile :=
  (contDiff_levelScale (n := 0)).continuous.comp (continuous_excess.comp continuous_norm)

/-- The level scale is at least one from one on. -/
theorem one_le_levelScale {m : ℝ} (h : 1 ≤ m) : 1 ≤ levelScale m := by
  have h0 := Real.smoothTransition.nonneg (m - 1)
  have h1 := Real.smoothTransition.le_one (m - 1)
  rw [levelScale]
  nlinarith

/-- The factor `levelScale x / x`, one near zero. -/
def levelFactor (x : ℝ) : ℝ := levelScale (max x (1 / 2)) / max x (1 / 2)

/-- The factor is continuous. -/
theorem continuous_levelFactor : Continuous levelFactor :=
  ((contDiff_levelScale (n := 0)).continuous.comp (continuous_id.max continuous_const)).div
    (continuous_id.max continuous_const) fun x => by
      have : (0 : ℝ) < max x (1 / 2) := lt_max_of_lt_right one_half_pos
      exact this.ne'

/-- The factor is one up to one. -/
theorem levelFactor_of_le_one {x : ℝ} (h : x ≤ 1) : levelFactor x = 1 := by
  rw [levelFactor, levelScale_of_le (max_le h (by norm_num)),
    div_self (lt_max_of_lt_right one_half_pos).ne']

/-- The defining equation of the factor. -/
theorem mul_levelFactor (x : ℝ) : x * levelFactor x = levelScale x := by
  rcases le_or_gt x (1 / 2) with h | h
  · rw [levelFactor_of_le_one (by linarith), levelScale_of_le (by linarith), mul_one]
  · rw [levelFactor, max_eq_left h.le, mul_div_cancel₀ _ (by linarith)]

/-- The level on the handle. -/
def handleLevel (z : ℂ × ℂ) : ℝ := excess ‖z.2‖ * levelFactor (‖z.1‖ * excess ‖z.2‖)

/-- The level on the handle is continuous. -/
theorem continuous_handleLevel : Continuous handleLevel :=
  (continuous_excess.comp (continuous_norm.comp continuous_snd)).mul
    (continuous_levelFactor.comp ((continuous_norm.comp continuous_fst).mul
      (continuous_excess.comp (continuous_norm.comp continuous_snd))))

/-- The levels agree on the overlap. -/
theorem exp_mul_beltProfile_handlePoint (q : ℤ) {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    Real.exp (handlePoint q z).2 * beltProfile (handlePoint q z).1.1 = handleLevel z := by
  have hp := norm_pos_iff.2 hz
  show Real.exp (-Real.log ‖z.1‖) * levelScale (excess ‖discStretch ‖z.1‖ _‖) = _
  rw [excess_norm_discStretch hp, Real.exp_neg, Real.exp_log hp, norm_mul, Circle.norm_coe,
    mul_one, handleLevel, ← mul_levelFactor, mul_assoc, inv_mul_cancel_left₀ hp.ne']

namespace Belt

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (β : Belt N)

/-- The profile on the manifold, one off the belt. -/
def profile : N → ℝ := extend β.map (fun x => beltProfile x.1) 1

/-- The profile in the belt. -/
@[simp]
theorem profile_map (x : ℂ × Circle) : β.profile (β.map x) = beltProfile x.1 :=
  β.isOpenEmbedding.injective.extend_apply _ _ x

/-- The profile off the belt. -/
theorem profile_of_notMem {y : N} (hy : y ∉ range β.map) : β.profile y = 1 := by
  rw [profile, extend_apply' _ _ _ hy, Pi.one_apply]

/-- The profile is at most two. -/
theorem profile_le_two (y : N) : β.profile y ≤ 2 := by
  by_cases hy : y ∈ range β.map
  · obtain ⟨x, rfl⟩ := hy
    rw [profile_map]
    exact levelScale_le_two
  · rw [β.profile_of_notMem hy]
    exact one_le_two

/-- The profile is nonnegative. -/
theorem profile_nonneg (y : N) : 0 ≤ β.profile y := by
  by_cases hy : y ∈ range β.map
  · obtain ⟨x, rfl⟩ := hy
    rw [profile_map, beltProfile]
    rcases (show 0 ≤ excess ‖x.1‖ from le_max_left _ _).eq_or_lt with h | h
    · rw [← h, levelScale_of_le zero_le_one]
    · exact (levelScale_pos h).le
  · rw [β.profile_of_notMem hy]
    exact zero_le_one

/-- The profile is continuous. -/
theorem continuous_profile [T2Space N] : Continuous β.profile :=
  continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range β.map
    · obtain ⟨x, rfl⟩ := hy
      refine β.isOpenEmbedding.continuousAt_iff.1 ?_
      rw [show β.profile ∘ β.map = fun x => beltProfile x.1 from funext β.profile_map]
      exact (continuous_beltProfile.comp continuous_fst).continuousAt
    · have hK : IsClosed (β.map '' (closedBall 0 3 ×ˢ univ)) :=
        (((isCompact_closedBall 0 3).prod isCompact_univ).image
          β.isOpenEmbedding.continuous).isClosed
      refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
      by_cases hz' : z ∈ range β.map
      · obtain ⟨x, rfl⟩ := hz'
        have hx : 3 < ‖x.1‖ := not_le.1 fun h =>
          hz ⟨x, ⟨mem_closedBall_zero_iff.2 h, mem_univ _⟩, rfl⟩
        rw [profile_map, beltProfile, levelScale_of_two_le]
        exact le_trans (by linarith) (sub_one_le_excess _)
      · rw [β.profile_of_notMem hz']

end Belt

namespace Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
  (p : ℕ) [NeZero p] {β : Belt N} (col : Collar β W) (q : ℤ)

/-- The gluing commutes with the roots of unity. -/
theorem isEquivariantGluing_handle :
    let _ := rotAction p q
    CassonGordon.IsEquivariantGluing (Multiplicative (ZMod p)) (col.handle p q) := by
  let _ := rotAction p q
  refine ⟨fun g x hx => ?_, fun g x hx => ?_⟩
  · rw [col.handle_U p q] at hx ⊢
    exact (col.handleMap_rot p q g hx).1
  · rw [col.handle_U p q] at hx
    rw [col.handle_σ p q]
    exact (col.handleMap_rot p q g hx).2

/-- The roots of unity act on the filled cover. -/
instance : MulAction (Multiplicative (ZMod p)) (col.Filled p q) :=
  letI := rotAction p q
  CassonGordon.gluedAction (col.isEquivariantGluing_handle p q)

/-- The action on the handle. -/
theorem smul_inl (g : Multiplicative (ZMod p)) (x : EuclideanSpace ℝ (Fin 4)) :
    g • (col.handle p q).inl x = (col.handle p q).inl (cornerRot p ((-q : ℤ) : ZMod p) g x) :=
  rfl

/-- The action on the cover. -/
theorem smul_inr (g : Multiplicative (ZMod p)) (y : RootSpace p col.angle) :
    g • (col.handle p q).inr y = (col.handle p q).inr (g • y) :=
  let _ := rotAction p q
  CassonGordon.gluedSMul_inr (col.isEquivariantGluing_handle p q) g y

/-- The rotated points of the overlap are glued to the moved ones. -/
theorem inl_rot_eq_inr_smul (g : Multiplicative (ZMod p)) :
    ∀ x ∈ (col.handle p q).U, (col.handle p q).inl (cornerRot p ((-q : ℤ) : ZMod p) g x) =
      (col.handle p q).inr (g • (col.handle p q).σ x) := fun x hx =>
  let _ := rotAction p q
  (col.handle p q).inl_eq_inr_iff.2
    ⟨(col.isEquivariantGluing_handle p q).smul_mem g x hx,
      (col.isEquivariantGluing_handle p q).σ_smul g x hx⟩

/-- The action is smooth. -/
theorem contMDiff_smul_filled (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : col.Filled p q → col.Filled p q) := by
  have hD := col.isSmooth_handle p q
  refine OpenGluing.contMDiff_desc hD
    (f := fun x => (col.handle p q).inl (cornerRot p ((-q : ℤ) : ZMod p) g x))
    (g := fun y => (col.handle p q).inr (g • y)) (col.inl_rot_eq_inr_smul p q g) ?_ ?_
  · exact (OpenGluing.contMDiff_inl hD).comp
      (cornerRot p ((-q : ℤ) : ZMod p) g).toContinuousLinearEquiv.contDiff.contMDiff
  · exact (OpenGluing.contMDiff_inr hD).comp (RootSpace.contMDiff_smul g)

/-- The action is continuous. -/
instance : ContinuousConstSMul (Multiplicative (ZMod p)) (col.Filled p q) :=
  ⟨fun g => (col.contMDiff_smul_filled p q g).continuous⟩

/-- The new origin. -/
def origin : col.Filled p q := (col.handle p q).inl 0

/-- **The action is free off the origin.** -/
theorem eq_one_of_smul_eq_filled {g : Multiplicative (ZMod p)} {y : col.Filled p q}
    (hy : y ≠ col.origin p q) (hq : IsUnit ((q : ℤ) : ZMod p)) (h : g • y = y) : g = 1 := by
  obtain ⟨x | x, rfl⟩ := (col.handle p q).surjective_proj y
  swap
  · change g • (col.handle p q).inr x = (col.handle p q).inr x at h
    rw [col.smul_inr p q] at h
    exact RootSpace.eq_one_of_smul_eq ((col.handle p q).inr_injective h)
  change g • (col.handle p q).inl x = (col.handle p q).inl x at h
  rw [col.smul_inl p q] at h
  obtain ⟨z, rfl⟩ := pairEquiv.surjective x
  have h' := pairEquiv.injective ((cornerRot_pairEquiv q g z).symm.trans
    ((col.handle p q).inl_injective h))
  rcases eq_or_ne z.1 0 with h1 | h1
  · have h2 : z.2 ≠ 0 := fun h2 => hy (by
      show (col.handle p q).inl (pairEquiv z) = (col.handle p q).inl 0
      rw [show z = 0 from Prod.ext h1 h2, map_zero])
    have e : ZMod.toCircle g.toAdd ^ (-q) = 1 :=
      Circle.coe_injective ((mul_eq_right₀ h2).1 (congrArg Prod.snd h'))
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, ← AddChar.map_zero_eq_one
      (ZMod.toCircle (N := p))] at e
    have e' := ZMod.injective_toCircle e
    rw [Int.cast_neg, neg_mul, neg_eq_zero, hq.mul_right_eq_zero] at e'
    exact Multiplicative.toAdd.injective e'
  · have e : ZMod.toCircle g.toAdd = 1 :=
      Circle.coe_injective ((mul_eq_right₀ h1).1 (congrArg Prod.fst h'))
    rw [← AddChar.map_zero_eq_one (ZMod.toCircle (N := p))] at e
    exact Multiplicative.toAdd.injective (ZMod.injective_toCircle e)

/-- The level on the cover of the collar, zero off it. -/
def collarLevel : RootSpace p col.angle → ℝ :=
  extend (col.lift p) (fun x => Real.exp x.2 * β.profile x.1.proj) 0

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 4) ∞ W] [NeZero p] in
/-- The level in the collar. -/
@[simp]
theorem collarLevel_lift (x : RootSpace p β.angle × ℝ) :
    col.collarLevel p (col.lift p x) = Real.exp x.2 * β.profile x.1.proj :=
  (col.lift_injective p).extend_apply _ _ x

/-- The level on the collar is continuous. -/
theorem continuous_collarLevel [T2Space N] [T2Space W] : Continuous (col.collarLevel p) :=
  continuous_iff_continuousAt.2 fun y => by
    have hc := col.isCylinderEnd_lift p
    by_cases hy : y ∈ range (col.lift p)
    · obtain ⟨x, rfl⟩ := hy
      refine hc.isOpenEmbedding.continuousAt_iff.1 ?_
      rw [show col.collarLevel p ∘ col.lift p = fun x => Real.exp x.2 * β.profile x.1.proj from
        funext (col.collarLevel_lift p)]
      exact ((Real.continuous_exp.comp continuous_snd).mul (β.continuous_profile.comp
        (RootSpace.continuous_proj.comp continuous_fst))).continuousAt
    · rw [ContinuousAt, show col.collarLevel p y = 0 from extend_apply' _ _ _ hy]
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(hc.isClosed_tail (Real.log (ε / 2))).isOpen_compl.mem_nhds
        fun h => hy (image_subset_range _ _ h)] with z hz
      by_cases hz' : z ∈ range (col.lift p)
      · obtain ⟨x, rfl⟩ := hz'
        have hx : x.2 < Real.log (ε / 2) := not_le.1 fun h => hz ⟨x, ⟨mem_univ _, h⟩, rfl⟩
        rw [collarLevel_lift, Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (β.profile_nonneg _))]
        calc Real.exp x.2 * β.profile x.1.proj ≤ Real.exp x.2 * 2 :=
              mul_le_mul_of_nonneg_left (β.profile_le_two _) (Real.exp_pos _).le
          _ < ε := by
              have h1 := Real.exp_lt_exp.2 hx
              rw [Real.exp_log (by positivity)] at h1
              linarith
      · rw [show col.collarLevel p z = 0 from extend_apply' _ _ _ hz', dist_self]
        exact hε

/-- **The level.** -/
def level : col.Filled p q → ℝ :=
  (col.handle p q).desc (fun x => handleLevel (pairEquiv.symm x)) (col.collarLevel p)

/-- The levels agree on the overlap. -/
theorem handleLevel_eq_collarLevel : ∀ x ∈ (col.handle p q).U,
    handleLevel (pairEquiv.symm x) = col.collarLevel p ((col.handle p q).σ x) := by
  intro x hx
  rw [col.handle_U p q] at hx
  rw [col.handle_σ p q, ← exp_mul_beltProfile_handlePoint q hx]
  show _ = col.collarLevel p (col.lift p (β.lift p (handlePoint q (pairEquiv.symm x)).1, _))
  rw [collarLevel_lift, Belt.proj_lift, Belt.profile_map]
  rfl

/-- The level on the handle. -/
theorem level_inl (x : EuclideanSpace ℝ (Fin 4)) :
    col.level p q ((col.handle p q).inl x) = handleLevel (pairEquiv.symm x) := rfl

/-- The level on the cover. -/
theorem level_inr (y : RootSpace p col.angle) :
    col.level p q ((col.handle p q).inr y) = col.collarLevel p y :=
  (col.handle p q).desc_inr (col.handleLevel_eq_collarLevel p q) y

/-- The level is continuous. -/
theorem continuous_level [T2Space N] [T2Space W] : Continuous (col.level p q) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨x | x, rfl⟩ := (col.handle p q).surjective_proj y
    · refine ((col.handle p q).isOpenEmbedding_inl.continuousAt_iff (x := x)).1 ?_
      exact (continuous_handleLevel.comp pairEquiv.symm.continuous).continuousAt
    · refine ((col.handle p q).isOpenEmbedding_inr.continuousAt_iff (x := x)).1 ?_
      rw [show col.level p q ∘ (col.handle p q).inr = col.collarLevel p from
        funext (col.level_inr p q)]
      exact (col.continuous_collarLevel p).continuousAt

/-- **The sublevel sets are compact.** -/
theorem isCompact_level_le [T2Space N] [T2Space W] (c : ℝ) :
    IsCompact {y | col.level p q y ≤ c} := by
  set T := max 0 c
  have hc := col.isCylinderEnd_lift p
  have hK₁ : IsCompact ((col.handle p q).inr '' (col.lift p '' (univ ×ˢ Ioi T))ᶜ) :=
    (hc.isCompact_core T).image (col.handle p q).continuous_inr
  have hK₂ : IsCompact ((col.handle p q).inl ''
      (pairEquiv '' (closedBall 0 1 ×ˢ closedBall 0 (T + 1)))) :=
    (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 (T + 1))).image
      pairEquiv.continuous).image (col.handle p q).continuous_inl
  refine (hK₁.union hK₂).of_isClosed_subset
    (isClosed_le (col.continuous_level p q) continuous_const) fun y hy => ?_
  obtain ⟨x | x, rfl⟩ := (col.handle p q).surjective_proj y
  · change handleLevel (pairEquiv.symm x) ≤ c at hy
    by_cases hx : (pairEquiv.symm x).1 = 0
    · refine Or.inr ⟨x, ⟨pairEquiv.symm x, ⟨by simp [hx], ?_⟩, pairEquiv.apply_symm_apply x⟩, rfl⟩
      rw [handleLevel, hx, norm_zero, zero_mul, levelFactor_of_le_one zero_le_one, mul_one] at hy
      rw [mem_closedBall_zero_iff]
      linarith [sub_one_le_excess ‖(pairEquiv.symm x).2‖, le_max_right 0 c]
    · by_cases hmem : (col.handle p q).σ x ∈ col.lift p '' (univ ×ˢ Ioi T)
      swap
      · have hxU : x ∈ (col.handle p q).U := by rw [col.handle_U p q]; exact hx
        exact Or.inl ⟨_, hmem, (col.handle p q).inr_σ hxU⟩
      rw [col.handle_σ p q] at hmem
      obtain ⟨⟨z, t⟩, ⟨-, ht⟩, he⟩ := hmem
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (col.lift_injective p he)
      have ht' : T < -Real.log ‖(pairEquiv.symm x).1‖ := ht
      have h1 : ‖(pairEquiv.symm x).1‖ ≤ 1 := by
        by_contra h
        have := Real.log_pos (not_le.1 h)
        linarith [le_max_left 0 c]
      refine Or.inr ⟨x, ⟨pairEquiv.symm x, ⟨mem_closedBall_zero_iff.2 h1, ?_⟩,
        pairEquiv.apply_symm_apply x⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      set a := ‖(pairEquiv.symm x).1‖ with ha
      have hpa : 0 < a := norm_pos_iff.2 hx
      set e := excess ‖(pairEquiv.symm x).2‖
      rcases le_or_gt (a * e) 1 with h | h
      · rw [handleLevel, show excess ‖(pairEquiv.symm x).2‖ = e from rfl, ← ha,
          levelFactor_of_le_one h, mul_one] at hy
        linarith [sub_one_le_excess ‖(pairEquiv.symm x).2‖, le_max_right 0 c]
      · exfalso
        have hval : a * handleLevel (pairEquiv.symm x) = levelScale (a * e) := by
          rw [handleLevel, ← mul_assoc]
          exact mul_levelFactor _
        have h2 := one_le_levelScale h.le
        have h3 : a < Real.exp (-T) := by
          have := Real.exp_lt_exp.2 (show Real.log a < -T by linarith)
          rwa [Real.exp_log hpa] at this
        have h4 : Real.exp (-T) * (T + 1) ≤ 1 := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos T), mul_one]
          exact Real.add_one_le_exp T
        have h6 : a * c < 1 := calc
          a * c ≤ a * (T + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 c]) hpa.le
          _ < Real.exp (-T) * (T + 1) :=
            mul_lt_mul_of_pos_right h3 (by linarith [le_max_left 0 c])
          _ ≤ 1 := h4
        linarith [mul_le_mul_of_nonneg_left hy hpa.le]
  · change col.level p q ((col.handle p q).inr x) ≤ c at hy
    rw [col.level_inr p q] at hy
    by_cases hmem : x ∈ col.lift p '' (univ ×ˢ Ioi T)
    swap
    · exact Or.inl ⟨x, hmem, rfl⟩
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hmem
    rw [collarLevel_lift] at hy
    have ht' : T < t := ht
    have hlt : β.profile z.proj < 1 := by
      by_contra h
      have h1 : Real.exp t ≤ c := le_trans (le_mul_of_one_le_right (Real.exp_pos t).le
        (not_lt.1 h)) hy
      linarith [Real.add_one_le_exp t, le_max_right 0 c]
    obtain ⟨w, hw⟩ := β.exists_lift_eq p (y := z) (not_not.1 fun h => by
      rw [β.profile_of_notMem h] at hlt
      exact lt_irrefl _ hlt)
    rw [← hw, Belt.proj_lift, Belt.profile_map] at hlt hy
    have hx1 : excess ‖w‖ ≤ 1 := not_lt.1 fun h => hlt.not_ge (one_le_levelScale h.le)
    rw [beltProfile, levelScale_of_le hx1] at hy
    have hσ : col.lift p (z, t) ∈ (col.handle p q).V := (col.handle_V p q).ge
      ⟨((w, z.root), t), congrArg (fun y => col.lift p (y, t)) hw⟩
    have hinv : (col.handle p q).τ (col.lift p (z, t)) =
        pairEquiv (handlePair q ((w, z.root), t)) := by
      have hU : pairEquiv (handlePair q ((w, z.root), t)) ∈ (col.handle p q).U := by
        rw [col.handle_U p q]
        show (pairEquiv.symm (pairEquiv (handlePair q ((w, z.root), t)))).1 ≠ 0
        rw [pairEquiv.symm_apply_apply]
        exact handlePair_fst_ne_zero _ _
      rw [show col.lift p (z, t) = (col.handle p q).σ (pairEquiv (handlePair q ((w, z.root), t))) by
        rw [col.handle_σ p q]
        show _ = col.beltLift p (handlePoint q (pairEquiv.symm _))
        rw [pairEquiv.symm_apply_apply, handlePoint_handlePair]
        exact (congrArg (fun y => col.lift p (y, t)) hw).symm, (col.handle p q).τ_σ _ hU]
    refine Or.inr ⟨_, ⟨handlePair q ((w, z.root), t), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      show ‖((Real.exp (-t) : ℝ) : ℂ) * (z.root : ℂ)‖ ≤ 1
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith [le_max_left 0 c])
    · rw [mem_closedBall_zero_iff]
      show ‖discStretch (Real.exp t) w * _‖ ≤ _
      rw [norm_mul, Circle.norm_coe, mul_one]
      have h1 := excess_norm_discStretch (Real.exp_pos t) w
      linarith [sub_one_le_excess ‖discStretch (Real.exp t) w‖, le_max_right 0 c]
    · show _ = (col.handle p q).inr (col.lift p (z, t))
      rw [(col.handle p q).inr_of_mem hσ, hinv]

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon

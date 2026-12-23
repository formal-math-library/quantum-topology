/-
A closed curve swept round a tube about another.
-/
import Canon.Lemmas.GordonLitherland.ComplementSweep
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.MeridianCircle

/-!
# Rings of push-offs of a closed curve

Let `d` be an embedded closed curve and `u`, `v` two fields along it, independent of its velocity,
which after one period both return or are both reversed.  The push-offs `ringPush d u v ε θ` of
`d`, run twice, in the directions `cos θ u + sin θ v` sweep a tube.  The increase of their solid
angle over a turn of `θ` vanishes at points off the closed tube and does not vanish on `d`.

## Main definitions

* `Knot.GordonLitherland.ringPush`, `Knot.GordonLitherland.sweepIncrease`.
* `Knot.GordonLitherland.IsRingFrame`.

## Main results

* `Knot.GordonLitherland.IsRingFrame.continuousOn_sweepIncrease`.
* `Knot.GordonLitherland.IsRingFrame.eventually_sweepIncrease_eq_zero`.
* `Knot.GordonLitherland.IsRingFrame.eventually_sweepIncrease_ne_zero`.
-/

open Set Topology Filter
open scoped ContDiff RealInnerProductSpace

noncomputable section

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

namespace Knot.GordonLitherland

variable {d u v : ℝ → E3} {ε : ℝ}

/-- The push-off of `d`, run twice, in the direction `cos θ u + sin θ v`. -/
def ringPush (d u v : ℝ → E3) (ε θ : ℝ) (t : ℝ) : E3 :=
  d (2 * t) + ε • (Real.cos θ • u (2 * t) + Real.sin θ • v (2 * t))

/-- The increase of the solid angle at `z` of the push-offs while their angle runs from `a` to
`b`. -/
def sweepIncrease (d u v : ℝ → E3) (ε a b : ℝ) (z : E3) : ℝ :=
  AddCircle.liftIncrease (fun θ => solidAngleAt (ringPush d u v ε θ) z) a b

/-- The fields `u`, `v` form, with the velocity, a frame along the embedded closed curve `d`; after
one period both return or both are reversed. -/
structure IsRingFrame (d u v : ℝ → E3) : Prop where
  /-- The curve is smooth. -/
  contDiff_curve : ContDiff ℝ ∞ d
  /-- The first field is smooth. -/
  contDiff_fst : ContDiff ℝ ∞ u
  /-- The second field is smooth. -/
  contDiff_snd : ContDiff ℝ ∞ v
  /-- The curve is closed. -/
  periodic : Function.Periodic d (2 * Real.pi)
  /-- The curve is embedded. -/
  injective : ∀ s t, d s = d t → ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- The fields are independent of each other and of the velocity. -/
  indep : ∀ t (a b c : ℝ), a • deriv d t + b • u t + c • v t = 0 → a = 0 ∧ b = 0 ∧ c = 0
  /-- After a period both fields return or both are reversed. -/
  exists_sign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ t, u (t + 2 * Real.pi) = σ • u t ∧ v (t + 2 * Real.pi) = σ • v t

/-- A smooth function of a parameter and a time has a velocity continuous in both. -/
theorem continuous_deriv_snd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P × ℝ → E3} (hG : ContDiff ℝ ∞ G) :
    Continuous fun q : P × ℝ => deriv (fun t => G (q.1, t)) q.2 := by
  have h : ∀ q : P × ℝ, deriv (fun t => G (q.1, t)) q.2 = fderiv ℝ G q (0, 1) := fun q =>
    ((hG.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  simp only [h]
  exact (hG.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The estimates that keep a transverse translation away. -/
private theorem false_of_transverse_bounds {ε T W γ η M N Δ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hW : 0 < W) (hγ : 0 < γ) (hη : 0 < η) (hN : γ / 2 < N) (h₁ : ε * N ≤ W * (η * Δ))
    (h₂ : T * Δ ≤ 2 * (ε * M)) (h₃ : η * (4 * M * W) ≤ γ / 2 * T) : False := by
  have a₁ : T * (ε * (γ / 2)) < T * (ε * N) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hN hε) hT
  have a₂ : T * (ε * N) ≤ T * (W * (η * Δ)) := mul_le_mul_of_nonneg_left h₁ hT.le
  have a₃ : W * η * (T * Δ) ≤ W * η * (2 * (ε * M)) :=
    mul_le_mul_of_nonneg_left h₂ (mul_pos hW hη).le
  have a₄ : ε * (η * (4 * M * W)) ≤ ε * (γ / 2 * T) := mul_le_mul_of_nonneg_left h₃ hε.le
  have a₅ : 0 < ε * (γ * T) := mul_pos hε (mul_pos hγ hT)
  linarith

/-- A curve translated a little in directions transverse to it at its passages through `z` misses
`z`. -/
theorem eventually_add_smul_ne {Z : Type*} [TopologicalSpace Z] {Zc : Set Z} (hZc : IsCompact Zc)
    {K : Set ℝ} (hK : IsCompact K) {q : ℝ → E3} (hq : Differentiable ℝ q) {N : Z × ℝ → E3}
    (hN : Continuous N) {z : E3}
    (hdir : ∀ ζ ∈ Zc, ∀ t ∈ K, q t = z → deriv q t ≠ 0 ∧ ∀ a : ℝ, N (ζ, t) ≠ a • deriv q t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ζ ∈ Zc, ∀ t ∈ K, q t + ε • N (ζ, t) ≠ z := by
  have h := (hZc.prod hK).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε x => 0 < ε → q x.2 + ε • N x ≠ z) fun x hx => by
      by_cases hxz : q x.2 = z
      · obtain ⟨hT, hNT⟩ := hdir x.1 hx.1 x.2 hx.2 hxz
        set T := deriv q x.2 with hTdef
        set w := N x - (⟪T, N x⟫ / ‖T‖ ^ 2) • T with hw
        have hT0 : 0 < ‖T‖ := norm_pos_iff.2 hT
        have hwT : ⟪w, T⟫ = 0 := by
          rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            real_inner_comm T (N x)]
          field_simp
          ring
        have hw0 : w ≠ 0 := fun h => hNT _ (sub_eq_zero.1 h)
        have hγ : 0 < ⟪w, N x⟫ := by
          have : ⟪w, N x⟫ = ‖w‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, show ⟪w, w⟫ =
              ⟪w, N x⟫ - (⟪T, N x⟫ / ‖T‖ ^ 2) * ⟪w, T⟫ by
                rw [hw, inner_sub_right, real_inner_smul_right], hwT, mul_zero, sub_zero]
          rw [this]
          positivity
        set M := ‖N x‖ + 1 with hM
        set η := min (‖T‖ / 2) (⟪w, N x⟫ / 2 * ‖T‖ / (4 * M * ‖w‖)) with hη
        have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have hMpos : 0 < M := by positivity
        have hη0 : 0 < η := lt_min (half_pos hT0) (by positivity)
        have hd : HasDerivAt q T x.2 := (hq x.2).hasDerivAt
        have h1 : ∀ᶠ y : ℝ × Z × ℝ in 𝓝 (0, x),
            ‖N y.2‖ < M ∧ ⟪w, N x⟫ / 2 < ⟪w, N y.2⟫ := by
          have hc1 : Continuous fun y : ℝ × Z × ℝ => ‖N y.2‖ := (hN.comp continuous_snd).norm
          have hc2 : Continuous fun y : ℝ × Z × ℝ => ⟪w, N y.2⟫ :=
            continuous_const.inner (hN.comp continuous_snd)
          have e1 : ∀ᶠ r in 𝓝 ‖N x‖, r < M := gt_mem_nhds (by rw [hM]; linarith)
          have e2 : ∀ᶠ r in 𝓝 ⟪w, N x⟫, ⟪w, N x⟫ / 2 < r := lt_mem_nhds (half_lt_self hγ)
          exact ((hc1.tendsto (0, x)).eventually e1).and ((hc2.tendsto (0, x)).eventually e2)
        have h2 : ∀ᶠ y : ℝ × Z × ℝ in 𝓝 (0, x),
            ‖q y.2.2 - q x.2 - (y.2.2 - x.2) • T‖ ≤ η * ‖y.2.2 - x.2‖ := by
          have e3 : ∀ᶠ r in 𝓝 x.2, ‖q r - q x.2 - (r - x.2) • T‖ ≤ η * ‖r - x.2‖ :=
            (hasDerivAt_iff_isLittleO.1 hd).def hη0
          have e4 : Tendsto (fun y : ℝ × Z × ℝ => y.2.2) (𝓝 (0, x)) (𝓝 x.2) :=
            (continuous_snd.comp continuous_snd).tendsto (0, x)
          exact e4.eventually e3
        filter_upwards [h1, h2] with y hy hR hε heq
        obtain ⟨hyM, hyw⟩ := hy
        set Δ := y.2.2 - x.2
        set R := q y.2.2 - q x.2 - Δ • T with hRdef
        have hR' : ‖R‖ ≤ η * |Δ| := by simpa [Real.norm_eq_abs] using hR
        have hN' : (-y.1) • N y.2 = Δ • T + R := by
          rw [hRdef, hxz, add_sub_cancel, neg_smul, ← heq]
          abel
        have hΔ : ‖T‖ * |Δ| ≤ 2 * (y.1 * M) := by
          have h3 : |Δ| * ‖T‖ ≤ y.1 * ‖N y.2‖ + η * |Δ| := by
            have := norm_sub_le ((-y.1) • N y.2) R
            rw [hN', add_sub_cancel_right, ← hN', norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_neg, abs_of_pos hε] at this
            linarith
          have h4 : η * |Δ| ≤ ‖T‖ / 2 * |Δ| :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
          have h5 := mul_le_mul_of_nonneg_left hyM.le hε.le
          linarith
        have h5 : y.1 * ⟪w, N y.2⟫ ≤ ‖w‖ * (η * |Δ|) := by
          have := congrArg (fun e => ⟪w, e⟫) hN'
          simp only [inner_add_right, real_inner_smul_right, hwT, mul_zero, zero_add] at this
          calc y.1 * ⟪w, N y.2⟫ = -⟪w, R⟫ := by linarith
            _ ≤ ‖w‖ * ‖R‖ := (neg_le_abs _).trans (abs_real_inner_le_norm w R)
            _ ≤ ‖w‖ * (η * |Δ|) := mul_le_mul_of_nonneg_left hR' hwpos.le
        have h6 : η * (4 * M * ‖w‖) ≤ ⟪w, N x⟫ / 2 * ‖T‖ :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        exact false_of_transverse_bounds hε hT0 hwpos hγ hη0 hyw h5 hΔ h6
      · have hc : Continuous fun y : ℝ × Z × ℝ => q y.2.2 + y.1 • N y.2 :=
          (hq.continuous.comp (continuous_snd.comp continuous_snd)).add
            (continuous_fst.smul (hN.comp continuous_snd))
        exact ((hc.continuousAt (x := (0, x))).eventually_ne (by simpa using hxz)).mono
          fun y hy _ => hy
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with ε hε hε0 ζ hζ t ht
  exact hε (ζ, t) ⟨hζ, ht⟩ hε0

namespace IsRingFrame

variable (h : IsRingFrame d u v)
include h

/-- The fields at double speed have the period of the curve. -/
theorem periodic_double : ∀ t, u (2 * (t + 2 * Real.pi)) = u (2 * t) ∧
    v (2 * (t + 2 * Real.pi)) = v (2 * t) ∧ d (2 * (t + 2 * Real.pi)) = d (2 * t) := fun t => by
  obtain ⟨σ, hσ, hs⟩ := h.exists_sign
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  rw [e, (hs _).1, (hs _).1, (hs _).2, (hs _).2, h.periodic, h.periodic, smul_smul, smul_smul,
    hσσ, one_smul, one_smul]
  exact ⟨rfl, rfl, rfl⟩

/-- The push-offs are smooth in the angle and the time. -/
theorem contDiff_ringPush_uncurry (ε : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => ringPush d u v ε q.1 q.2 := by
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * q.2 := _root_.contDiff_const.mul _root_.contDiff_snd
  exact (h.contDiff_curve.comp h2).add ((((Real.contDiff_cos.comp _root_.contDiff_fst).smul
    (h.contDiff_fst.comp h2)).add ((Real.contDiff_sin.comp _root_.contDiff_fst).smul
      (h.contDiff_snd.comp h2))).const_smul ε)

/-- A push-off is smooth. -/
theorem contDiff_ringPush (ε θ : ℝ) : ContDiff ℝ ∞ (ringPush d u v ε θ) :=
  (h.contDiff_ringPush_uncurry ε).comp (_root_.contDiff_const.prodMk contDiff_id)

/-- A push-off is closed. -/
theorem periodic_ringPush (ε θ : ℝ) : Function.Periodic (ringPush d u v ε θ) (2 * Real.pi) :=
  fun t => by
    obtain ⟨h1, h2, h3⟩ := h.periodic_double t
    simp only [ringPush, h1, h2, h3]

/-- The solid angle of the moving push-off is continuous in the angle and the point. -/
theorem continuousOn_solidAngleAt_ringPush (ε : ℝ) :
    ContinuousOn (fun q : ℝ × E3 => solidAngleAt (ringPush d u v ε q.1) q.2)
      {q | ∀ t, ringPush d u v ε q.1 t ≠ q.2} :=
  continuousOn_solidAngleAt_family (fun θ => (h.contDiff_ringPush ε θ).of_le ENat.LEInfty.out)
    (h.periodic_ringPush ε) (h.contDiff_ringPush_uncurry ε).continuous
    (continuous_deriv_snd (h.contDiff_ringPush_uncurry ε))

/-- **The increase over a sweep is continuous in the point, off the swept surface.** -/
theorem continuousOn_sweepIncrease {a b : ℝ} {X : Set E3}
    (hX : ∀ θ ∈ uIcc a b, ∀ z ∈ X, ∀ t, ringPush d u v ε θ t ≠ z) :
    ContinuousOn (sweepIncrease d u v ε a b) X :=
  AddCircle.continuousOn_liftIncrease ((h.continuousOn_solidAngleAt_ringPush ε).mono
    fun q hq => hX q.1 hq.1 q.2 hq.2)

/-- The increase over a sweep lifts the change of the solid angle. -/
theorem coe_sweepIncrease {a b : ℝ} {z : E3}
    (hz : ∀ θ ∈ uIcc a b, ∀ t, ringPush d u v ε θ t ≠ z) :
    (sweepIncrease d u v ε a b z : AddCircle (4 * Real.pi)) =
      solidAngleAt (ringPush d u v ε b) z - solidAngleAt (ringPush d u v ε a) z :=
  AddCircle.coe_liftIncrease ((h.continuousOn_solidAngleAt_ringPush ε).comp (f := fun θ => (θ, z))
    (continuous_id.prodMk continuous_const).continuousOn hz)

/-- A sweep is a change of one lift along the angles. -/
theorem exists_sweep_lift {z : E3} (hz : ∀ θ t, ringPush d u v ε θ t ≠ z) :
    ∃ Θ : ℝ → ℝ, (∀ a b, sweepIncrease d u v ε a b z = Θ b - Θ a) ∧
      ∀ a, Θ (a + 2 * Real.pi) - Θ a = sweepIncrease d u v ε 0 (2 * Real.pi) z := by
  have hc : Continuous fun θ => solidAngleAt (ringPush d u v ε θ) z :=
    ContinuousOn.comp_continuous (g := fun q : ℝ × E3 => solidAngleAt (ringPush d u v ε q.1) q.2)
      (f := fun θ : ℝ => (θ, z)) (h.continuousOn_solidAngleAt_ringPush ε)
      (continuous_id.prodMk continuous_const) fun θ => hz θ
  obtain ⟨Θ, hΘc, hΘ⟩ : ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ θ, (g θ : AddCircle (4 * Real.pi)) = solidAngleAt (ringPush d u v ε θ) z := by
    obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (solidAngleAt (ringPush d u v ε 0) z)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (4 * Real.pi)
      ).existsUnique_continuousMap_lifts ⟨_, hc⟩ (a₀ := 0) (e₀ := e) he
    exact ⟨F, F.continuous, congrFun hF⟩
  have hd : ∀ a b, sweepIncrease d u v ε a b z = Θ b - Θ a := fun a b =>
    AddCircle.liftIncrease_eq (c := 0) hΘc.continuousOn fun t _ => by rw [hΘ, add_zero]
  refine ⟨Θ, hd, fun a => ?_⟩
  rw [← hd]
  have hper : Function.Periodic (fun θ => solidAngleAt (ringPush d u v ε θ) z) (2 * Real.pi) :=
    fun θ => by
      have : ringPush d u v ε (θ + 2 * Real.pi) = ringPush d u v ε θ :=
        funext fun t => by simp [ringPush]
      simp only [this]
  have := AddCircle.liftIncrease_periodic hc hper a 0
  rwa [zero_add] at this

/-- The push-offs of small width stay off a compact set disjoint from the curve, and the increase
round it vanishes there. -/
theorem eventually_sweepIncrease_eq_zero {X : Set E3} (hX : IsCompact X)
    (hdisj : Disjoint X (range d)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ X, (∀ θ t, ringPush d u v ε θ t ≠ z) ∧
      sweepIncrease d u v ε 0 (2 * Real.pi) z = 0 := by
  have hG : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => ringPush d u v y.1.1 y.1.2 y.2 := by
    have h2 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => 2 * y.2 :=
      _root_.contDiff_const.mul _root_.contDiff_snd
    exact (h.contDiff_curve.comp h2).add
      ((_root_.contDiff_fst.comp _root_.contDiff_fst).smul
        (((Real.contDiff_cos.comp (_root_.contDiff_snd.comp _root_.contDiff_fst)).smul
          (h.contDiff_fst.comp h2)).add ((Real.contDiff_sin.comp (_root_.contDiff_snd.comp
            _root_.contDiff_fst)).smul (h.contDiff_snd.comp h2))))
  have hev := (hX.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun r x => ringPush d u v r x.2.1 x.2.2 ≠ x.1) fun x hx => by
      have hc : Continuous fun y : ℝ × E3 × ℝ × ℝ =>
          ringPush d u v y.1 y.2.2.1 y.2.2.2 - y.2.1 :=
        (hG.continuous.comp ((continuous_fst.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))).sub
          (continuous_fst.comp continuous_snd)
      refine ((hc.continuousAt (x := ((0 : ℝ), x))).eventually_ne ?_).mono
        fun y hy => sub_ne_zero.1 hy
      simp only [ringPush, zero_smul, add_zero, ne_eq, sub_eq_zero]
      exact fun he => disjoint_left.1 hdisj hx.1 ⟨_, he⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε z hz
  have hne : ∀ r ∈ Icc 0 ε, ∀ θ t, ringPush d u v r θ t ≠ z := fun r hr θ t he => by
    have hpθ : Function.Periodic (fun θ => ringPush d u v r θ t) (2 * Real.pi) := fun θ => by
      simp [ringPush]
    obtain ⟨θ', hθ', eθ⟩ := hpθ.exists_mem_Ico₀ Real.two_pi_pos θ
    obtain ⟨t', ht', et⟩ := (h.periodic_ringPush r θ').exists_mem_Ico₀ Real.two_pi_pos t
    refine hball (y := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hr.2.trans_lt hε.2)
      (z, θ', t') ⟨hz, Ico_subset_Icc_self hθ', Ico_subset_Icc_self ht'⟩ ?_
    exact et.symm.trans (eθ.symm.trans he)
  refine ⟨hne ε ⟨hε.1.le, le_rfl⟩, ?_⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * ε ∈ Icc 0 ε := fun s hs =>
    ⟨mul_nonneg (by linarith [hs.2]) hε.1.le, mul_le_of_le_one_left hε.1.le (by linarith [hs.1])⟩
  have hfam := continuousOn_solidAngleAt_family
    (Γ := fun y : ℝ × ℝ => ringPush d u v y.1 y.2)
    (fun y => (h.contDiff_ringPush y.1 y.2).of_le ENat.LEInfty.out)
    (fun y => h.periodic_ringPush y.1 y.2) hG.continuous (continuous_deriv_snd hG)
  have key := AddCircle.liftIncrease_eq_of_homotopy (a := 0) (b := 2 * Real.pi)
    (H := fun s θ => solidAngleAt (ringPush d u v ((1 - s) * ε) θ) z)
    (hfam.comp (f := fun y : ℝ × ℝ => ((((1 - y.1) * ε), y.2), z)) (by fun_prop)
      fun y hy t => hne _ (hmem _ hy.1) y.2 t)
    fun s _ => by
      have : ringPush d u v ((1 - s) * ε) 0 = ringPush d u v ((1 - s) * ε) (2 * Real.pi) :=
        funext fun t => by simp [ringPush]
      simp only [this]
  simp only [sub_zero, one_mul, sub_self, zero_mul] at key
  rw [sweepIncrease, key, AddCircle.liftIncrease_eq (c := 0)
    (θ := fun _ => Classical.choose (QuotientAddGroup.mk_surjective
      (solidAngleAt (ringPush d u v 0 0) z))) continuousOn_const fun θ _ => ?_, sub_self]
  rw [add_zero]
  refine (Classical.choose_spec (QuotientAddGroup.mk_surjective
    (solidAngleAt (ringPush d u v 0 0) z))).trans ?_
  congr 1
  funext t
  simp [ringPush]

end IsRingFrame

/-- A small ellipse round an embedded curve in a plane across it has linking integral `± 4π` with
it. -/
theorem eventually_abs_linkingIntegral_ellipse {d : ℝ → E3} (hd : ContDiff ℝ ∞ d)
    (hp : Function.Periodic d (2 * Real.pi))
    (hinj : ∀ s t, d s = d t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) {a b : E3}
    (hab : ∀ x y z : ℝ, x • deriv d 0 + y • a + z • b = 0 → x = 0 ∧ y = 0 ∧ z = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |linkingIntegral d (fun θ => d 0 + ε • (Real.cos θ • a + Real.sin θ • b))| = 4 * Real.pi := by
  set T := deriv d 0 with hT
  have hT0 : T ≠ 0 := fun h0 => one_ne_zero (hab 1 0 0 (by simp [h0])).1
  -- an orthonormal pair across the curve, triangular in the given one
  set a₁ := a - (⟪T, a⟫ / ‖T‖ ^ 2) • T with ha₁
  have ha₁T : ⟪a₁, T⟫ = 0 := by
    rw [ha₁, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm T a]
    field_simp [norm_ne_zero_iff.2 hT0]
    ring
  have ha₁0 : a₁ ≠ 0 := fun h0 => one_ne_zero (hab (-(⟪T, a⟫ / ‖T‖ ^ 2)) 1 0 (by
    rw [← h0, ha₁, zero_smul, one_smul, neg_smul]; abel)).2.1
  set e₁ := ‖a₁‖⁻¹ • a₁ with he₁
  have he₁1 : ⟪e₁, e₁⟫ = 1 := by
    rw [he₁, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 ha₁0]
  have he₁T : ⟪e₁, T⟫ = 0 := by rw [he₁, real_inner_smul_left, ha₁T, mul_zero]
  set b₁ := b - (⟪T, b⟫ / ‖T‖ ^ 2) • T - ⟪e₁, b⟫ • e₁ with hb₁
  have hb₁T : ⟪b₁, T⟫ = 0 := by
    rw [hb₁, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, he₁T,
      real_inner_self_eq_norm_sq, real_inner_comm T b]
    field_simp [norm_ne_zero_iff.2 hT0]
    ring
  have hb₁e : ⟪e₁, b₁⟫ = 0 := by
    rw [hb₁, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      he₁1, he₁T]
    ring
  have hb₁0 : b₁ ≠ 0 := fun h0 => by
    refine one_ne_zero (hab (-(⟪T, b⟫ / ‖T‖ ^ 2) + ⟪e₁, b⟫ * ‖a₁‖⁻¹ * (⟪T, a⟫ / ‖T‖ ^ 2))
      (-(⟪e₁, b⟫ * ‖a₁‖⁻¹)) 1 ?_).2.2
    rw [← h0, hb₁]
    conv_rhs => arg 2; arg 2; rw [he₁, ha₁]
    module
  set e₂ := ‖b₁‖⁻¹ • b₁ with he₂
  have he₂1 : ⟪e₂, e₂⟫ = 1 := by
    rw [he₂, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hb₁0]
  have he₂T : ⟪e₂, T⟫ = 0 := by rw [he₂, real_inner_smul_left, hb₁T, mul_zero]
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by rw [he₂, real_inner_smul_right, hb₁e, mul_zero]
  -- the deformation stays across the curve
  set A : ℝ → E3 := fun s => (1 - s) • a + s • e₁ with hA
  set Bv : ℝ → E3 := fun s => (1 - s) • b + s • e₂ with hBv
  have hdir : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ c : ℝ,
      Real.cos θ • A s + Real.sin θ • Bv s ≠ c • T := by
    intro s hs θ c hc
    have ea : a = ‖a₁‖ • e₁ + (⟪T, a⟫ / ‖T‖ ^ 2) • T := by
      rw [he₁, smul_inv_smul₀ (norm_ne_zero_iff.2 ha₁0), ha₁, sub_add_cancel]
    have eb : b = ‖b₁‖ • e₂ + (⟪T, b⟫ / ‖T‖ ^ 2) • T + ⟪e₁, b⟫ • e₁ := by
      rw [he₂, smul_inv_smul₀ (norm_ne_zero_iff.2 hb₁0), hb₁]
      abel
    have h0 : ⟪e₁, a⟫ = ‖a₁‖ := by
      refine (congrArg (fun x => ⟪e₁, x⟫) ea).trans ?_
      simp only [inner_add_right, real_inner_smul_right, he₁1, he₁T, mul_one, mul_zero, add_zero]
    have h1 : ⟪e₂, a⟫ = 0 := by
      refine (congrArg (fun x => ⟪e₂, x⟫) ea).trans ?_
      simp only [inner_add_right, real_inner_smul_right, real_inner_comm e₁ e₂, he₁₂, he₂T,
        mul_zero, add_zero]
    have h2 : ⟪e₂, b⟫ = ‖b₁‖ := by
      refine (congrArg (fun x => ⟪e₂, x⟫) eb).trans ?_
      simp only [inner_add_right, real_inner_smul_right, real_inner_comm e₁ e₂, he₁₂, he₂T, he₂1,
        mul_one, mul_zero, add_zero]
    have h3 := congrArg (fun x => ⟪e₂, x⟫) hc
    simp only [hA, hBv, inner_add_right, real_inner_smul_right, h1, h2, he₂1, he₂T,
      real_inner_comm e₁ e₂, he₁₂, mul_zero, zero_add, mul_one] at h3
    have hs0 : Real.sin θ = 0 := (mul_eq_zero.1 h3).resolve_right (by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · norm_num
      · nlinarith [mul_pos (sub_pos.2 hlt) (norm_pos_iff.2 hb₁0), hs.1])
    have h4 := congrArg (fun x => ⟪e₁, x⟫) hc
    simp only [hA, hBv, inner_add_right, real_inner_smul_right, h0, he₁1, he₁T, hs0, zero_mul,
      add_zero, mul_zero, mul_one] at h4
    have hc0 : Real.cos θ = 0 := (mul_eq_zero.1 h4).resolve_right (by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · norm_num
      · nlinarith [mul_pos (sub_pos.2 hlt) (norm_pos_iff.2 ha₁0), hs.1])
    simpa [hs0, hc0] using Real.sin_sq_add_cos_sq θ
  have hN : Continuous fun y : (ℝ × ℝ) × ℝ =>
      -(Real.cos y.1.2 • A y.1.1 + Real.sin y.1.2 • Bv y.1.1) := by fun_prop
  have hmiss := eventually_add_smul_ne
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) (hd.differentiable (by simp)) hN
    (z := d 0) fun ζ hζ t _ hz => by
      obtain ⟨k, hk⟩ := hinj t 0 hz
      have hder : deriv d t = T := by
        have he : (fun r => d (r + k * (2 * Real.pi))) = d := funext fun r => hp.int_mul k r
        have := congrFun (congrArg deriv he) 0
        rw [deriv_comp_add_const, zero_add, show (k : ℝ) * (2 * Real.pi) = t by linarith] at this
        exact this
      refine ⟨hder ▸ hT0, fun c hc => hdir _ hζ.1 ζ.2 (-c) ?_⟩
      rw [hder] at hc
      rw [neg_smul, ← hc, neg_neg]
  -- the circle
  have hsign : tripleProduct T e₁ (-e₂) = -tripleProduct T e₁ e₂ := by
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  have htp : tripleProduct T e₁ e₂ ≠ 0 := by
    intro h0
    have hsq : tripleProduct T e₁ e₂ ^ 2 = ⟪T, T⟫ * ⟪e₁, e₁⟫ * ⟪e₂, e₂⟫ +
        2 * ⟪T, e₁⟫ * ⟪e₁, e₂⟫ * ⟪T, e₂⟫ - ⟪T, T⟫ * ⟪e₁, e₂⟫ ^ 2 - ⟪e₁, e₁⟫ * ⟪T, e₂⟫ ^ 2 -
          ⟪e₂, e₂⟫ * ⟪T, e₁⟫ ^ 2 := by
      simp [tripleProduct, Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three,
        RCLike.inner_apply, -inner_self_eq_norm_sq_to_K]
      ring
    rw [h0, he₁1, he₂1, he₁₂, real_inner_comm e₁ T, he₁T, real_inner_comm e₂ T, he₂T,
      real_inner_self_eq_norm_sq] at hsq
    nlinarith [pow_pos (norm_pos_iff.2 hT0) 2]
  have hd2 : ContDiff ℝ 2 d := hd.of_le ENat.LEInfty.out
  have hnz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ s θ, d s ≠ d 0 + ε • (Real.cos θ • e₁ + Real.sin θ • e₂)) →
      |linkingIntegral d (fun θ => d 0 + ε • (Real.cos θ • e₁ + Real.sin θ • e₂))| =
        4 * Real.pi := by
    rcases lt_or_gt_of_ne htp with hneg | hpos
    · obtain ⟨ε₀, hε₀, hcirc⟩ := exists_pos_linkingIntegral_circle hd2 hp hinj (t₀ := 0) he₁1
        (b := -e₂) (by rw [inner_neg_neg]; exact he₂1) (by rw [inner_neg_right, he₁₂, neg_zero])
        he₁T (by rw [inner_neg_left, he₂T, neg_zero]) (by rw [hsign]; linarith)
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε hne
      have hc1 : ContDiff ℝ 1 fun θ => d 0 + ε • (Real.cos θ • e₁ + Real.sin θ • e₂) := by
        fun_prop
      have h2 := linkingIntegral_comp_int_mul_right (hd2.of_le one_le_two) hc1
        (fun θ => by simp) hne (-1)
      have e : (fun t => d 0 + ε • (Real.cos ((-1 : ℤ) * t) • e₁ +
          Real.sin ((-1 : ℤ) * t) • e₂)) =
          fun θ => d 0 + ε • (Real.cos θ • e₁ + Real.sin θ • -e₂) := funext fun t => by
        simp
      rw [e, hcirc ε hε.1 hε.2] at h2
      rw [abs_of_nonpos (by push_cast at h2; linarith [Real.pi_pos])]
      push_cast at h2
      linarith
    · obtain ⟨ε₀, hε₀, hcirc⟩ := exists_pos_linkingIntegral_circle hd2 hp hinj (t₀ := 0) he₁1
        he₂1 he₁₂ he₁T he₂T hpos
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε _
      rw [hcirc ε hε.1 hε.2]
      exact abs_of_pos (by positivity)
  filter_upwards [hnz, hmiss] with ε hε₁ hm
  have hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r θ,
      d r ≠ d 0 + ε • (Real.cos θ • A s + Real.sin θ • Bv s) := by
    intro s hs r θ he
    obtain ⟨r', hr', er⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos r
    have hper : Function.Periodic (fun θ => Real.cos θ • A s + Real.sin θ • Bv s) (2 * Real.pi) :=
      fun θ => by simp
    obtain ⟨θ', hθ', eθ⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
    refine hm (s, θ') ⟨hs, Ico_subset_Icc_self hθ'⟩ r' (Ico_subset_Icc_self hr') ?_
    simp only [← er, smul_neg, he, eθ, add_neg_cancel_right]
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => d)
    (g₂ := fun s θ => d 0 + ε • (Real.cos θ • A s + Real.sin θ • Bv s))
    (hd2.comp _root_.contDiff_snd) (by simp only [hA, hBv]; fun_prop) (fun _ => hp)
    (fun s θ => by simp) (u := 0) (u' := 1)
    fun s hs r θ => hsep s (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs) r θ
  simp only [hA, hBv, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at key
  rw [key]
  refine hε₁ fun r θ => ?_
  simpa [hA, hBv] using hsep 1 (right_mem_Icc.2 zero_le_one) r θ

/-- A deformation of a family of closed curves that miss a point does not change the increase of
their solid angle at the point. -/
theorem liftIncrease_solidAngleAt_eq_of_family {G : (ℝ × ℝ) × ℝ → E3} (hG : ContDiff ℝ ∞ G)
    (hGp : ∀ y, Function.Periodic (fun t => G (y, t)) (2 * Real.pi)) {z : E3}
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ t, G ((s, θ), t) ≠ z)
    (hends : ∀ s t, G ((s, (0 : ℝ)), t) = G ((s, 2 * Real.pi), t)) :
    AddCircle.liftIncrease (fun θ => solidAngleAt (fun t => G (((0 : ℝ), θ), t)) z)
        0 (2 * Real.pi) =
      AddCircle.liftIncrease (fun θ => solidAngleAt (fun t => G (((1 : ℝ), θ), t)) z)
        0 (2 * Real.pi) := by
  refine AddCircle.liftIncrease_eq_of_homotopy
    (H := fun s θ => solidAngleAt (fun t => G ((s, θ), t)) z)
    (ContinuousOn.comp (g := fun x : (ℝ × ℝ) × E3 => solidAngleAt (fun t => G (x.1, t)) x.2)
      (f := fun y : ℝ × ℝ => (y, z))
      (continuousOn_solidAngleAt_family (Γ := fun y t => G (y, t))
        (fun y => (hG.comp (contDiff_const.prodMk contDiff_id)).of_le ENat.LEInfty.out)
        hGp hG.continuous (continuous_deriv_snd hG))
      (continuous_id.prodMk continuous_const).continuousOn fun y hy t => hne _ hy.1 y.2 t)
    fun s _ => ?_
  simp only [hends s]

/-- The direction turned by `s ρ`, with `ρ` half a turn at the second passage if `κ = π`. -/
def turnedDir (u v : ℝ → E3) (κ s θ t : ℝ) : E3 :=
  Real.cos (θ + s * (κ * (1 - Real.cos t) / 2)) • u (2 * t) +
    Real.sin (θ + s * (κ * (1 - Real.cos t) / 2)) • v (2 * t)

/-- The direction `cos θ a + sin θ b`. -/
def planeDir (a b : E3) (θ : ℝ) : E3 :=
  Real.cos θ • a + Real.sin θ • b

/-- The passage between a family at the time one and a fixed direction is smooth. -/
theorem contDiff_blend {G : (ℝ × ℝ) × ℝ → E3} (hG : ContDiff ℝ ∞ G) {N : ℝ → E3}
    (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ =>
      (1 - y.1.1) • G ((1, y.1.2), y.2) + y.1.1 • N y.1.2 := by
  have h1 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => y.1.1 := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => y.1.2 := contDiff_snd.comp contDiff_fst
  exact ((contDiff_const.sub h1).smul (hG.comp ((contDiff_const.prodMk h2).prodMk
    contDiff_snd))).add (h1.smul (hN.comp h2))

namespace IsRingFrame

variable (h : IsRingFrame d u v)
include h

/-- The turned direction is smooth. -/
theorem contDiff_turnedDir (κ : ℝ) :
    ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => turnedDir u v κ y.1.1 y.1.2 y.2 := by
  have h2 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => 2 * y.2 :=
    _root_.contDiff_const.mul _root_.contDiff_snd
  have hang : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ =>
      y.1.2 + y.1.1 * (κ * (1 - Real.cos y.2) / 2) :=
    (_root_.contDiff_snd.comp _root_.contDiff_fst).add
      ((_root_.contDiff_fst.comp _root_.contDiff_fst).mul ((_root_.contDiff_const.mul
        (_root_.contDiff_const.sub (Real.contDiff_cos.comp _root_.contDiff_snd))).div_const _))
  exact ((Real.contDiff_cos.comp hang).smul (h.contDiff_fst.comp h2)).add
    ((Real.contDiff_sin.comp hang).smul (h.contDiff_snd.comp h2))

/-- The turned direction has both periods. -/
theorem periodic_turnedDir (κ s : ℝ) :
    (∀ θ, Function.Periodic (turnedDir u v κ s θ) (2 * Real.pi)) ∧
      ∀ t, Function.Periodic (fun θ => turnedDir u v κ s θ t) (2 * Real.pi) := by
  refine ⟨fun θ t => ?_, fun t θ => ?_⟩
  · obtain ⟨e1, e2, -⟩ := h.periodic_double t
    simp only [turnedDir, e1, e2, Real.cos_add_two_pi]
  · have e : θ + 2 * Real.pi + s * (κ * (1 - Real.cos t) / 2) =
        θ + s * (κ * (1 - Real.cos t) / 2) + 2 * Real.pi := by ring
    simp only [turnedDir, e, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At the passages through the base point the velocity is that at the base point, and for a
suitable `κ` the turned direction is across it and ends as the direction at the base point. -/
theorem exists_turn : ∃ κ : ℝ, ∀ t ∈ Icc 0 (2 * Real.pi), d (2 * t) = d 0 →
    deriv (fun r => d (2 * r)) t = (2 : ℝ) • deriv d 0 ∧
      (∀ s θ, ∃ α, turnedDir u v κ s θ t = planeDir (u 0) (v 0) α) ∧
      ∀ θ, turnedDir u v κ 1 θ t = planeDir (u 0) (v 0) θ := by
  obtain ⟨σ, hσ, hs⟩ := h.exists_sign
  set κ : ℝ := if σ = 1 then 0 else Real.pi with hκ
  refine ⟨κ, fun t ht hz => ?_⟩
  obtain ⟨k, hk⟩ := h.injective (2 * t) 0 hz
  have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by
    have h0 : (0 : ℝ) ≤ k := by nlinarith [ht.1, Real.pi_pos]
    have h1 : (k : ℝ) ≤ 2 := by nlinarith [ht.2, Real.pi_pos]
    have : (0 : ℤ) ≤ k := by exact_mod_cast h0
    have : k ≤ (2 : ℤ) := by exact_mod_cast h1
    omega
  constructor
  · have e : deriv (fun r => d (2 * r)) t = (2 : ℝ) • deriv d (2 * t) :=
      ((h.contDiff_curve.differentiable (by simp) (2 * t)).hasDerivAt.scomp t
        (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))).deriv
    rw [e]
    congr 1
    have he : (fun r => d (r + k * (2 * Real.pi))) = d :=
      funext fun r => h.periodic.int_mul k r
    have := congrFun (congrArg deriv he) 0
    rw [deriv_comp_add_const, zero_add, show (k : ℝ) * (2 * Real.pi) = 2 * t by linarith] at this
    exact this
  have hu : u (2 * Real.pi) = σ • u 0 ∧ v (2 * Real.pi) = σ • v 0 := by simpa using hs 0
  rcases hk2 with rfl | rfl | rfl
  · obtain rfl : t = 0 := by push_cast at hk; linarith
    exact ⟨fun s θ => ⟨θ, by simp [turnedDir, planeDir]⟩, fun θ => by simp [turnedDir, planeDir]⟩
  · obtain rfl : t = Real.pi := by push_cast at hk; linarith
    rcases hσ with rfl | rfl
    · refine ⟨fun s θ => ⟨θ, ?_⟩, fun θ => ?_⟩ <;> simp [turnedDir, planeDir, hκ, hu.1, hu.2]
    · have e : (-1 : ℝ) ≠ 1 := by norm_num
      have e2 : Real.pi * (1 + 1) / 2 = Real.pi := by ring
      refine ⟨fun s θ => ⟨θ + s * Real.pi + Real.pi, ?_⟩, fun θ => ?_⟩ <;>
        simp [turnedDir, planeDir, hκ, e, e2, hu.1, hu.2, Real.cos_add_pi, Real.sin_add_pi]
  · obtain rfl : t = 2 * Real.pi := by push_cast at hk; linarith
    obtain ⟨e1, e2, -⟩ := h.periodic_double 0
    simp only [zero_add, mul_zero] at e1 e2
    exact ⟨fun s θ => ⟨θ, by simp [turnedDir, planeDir, e1, e2]⟩,
      fun θ => by simp [turnedDir, planeDir, e1, e2]⟩

/-- The push-offs of small width miss the curve's base point, and the increase round it does not
vanish there. -/
theorem eventually_sweepIncrease_ne_zero :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ θ t, ringPush d u v ε θ t ≠ d 0) ∧
      sweepIncrease d u v ε 0 (2 * Real.pi) (d 0) ≠ 0 := by
  obtain ⟨κ, hpass⟩ := h.exists_turn
  set q : ℝ → E3 := fun t => d (2 * t) with hq
  set M := turnedDir u v κ with hM
  set N := planeDir (u 0) (v 0) with hN
  have hqd : ContDiff ℝ ∞ q := h.contDiff_curve.comp (_root_.contDiff_const.mul contDiff_id)
  have hqp : Function.Periodic q (2 * Real.pi) := fun t => (h.periodic_double t).2.2
  have hMd : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => M y.1.1 y.1.2 y.2 := h.contDiff_turnedDir κ
  have hNd : ContDiff ℝ ∞ N :=
    (Real.contDiff_cos.smul _root_.contDiff_const).add
      (Real.contDiff_sin.smul _root_.contDiff_const)
  have hNp : Function.Periodic N (2 * Real.pi) := fun θ => by simp [hN, planeDir]
  have hMN : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ =>
      (1 - y.1.1) • M 1 y.1.2 y.2 + y.1.1 • N y.1.2 :=
    contDiff_blend (G := fun y : (ℝ × ℝ) × ℝ => M y.1.1 y.1.2 y.2) hMd hNd
  have hNT : ∀ θ a, N θ ≠ a • deriv d 0 := fun θ a he => by
    obtain ⟨-, hc, hsn⟩ := h.indep 0 (-a) (Real.cos θ) (Real.sin θ) (by
      rw [neg_smul, ← he, add_assoc, hN, planeDir, neg_add_cancel])
    simpa [hc, hsn] using Real.sin_sq_add_cos_sq θ
  have hT0 : (2 : ℝ) • deriv d 0 ≠ 0 :=
    smul_ne_zero two_ne_zero fun h0 => one_ne_zero (h.indep 0 1 0 0 (by simp [h0])).1
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hA := eventually_add_smul_ne hI (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
    (hqd.differentiable (by simp)) hMd.continuous (z := d 0) fun ζ _ t ht hz => by
      obtain ⟨hder, hα, -⟩ := hpass t ht hz
      refine ⟨hder ▸ hT0, fun a he => ?_⟩
      obtain ⟨α, hα'⟩ := hα ζ.1 ζ.2
      dsimp only at he hα'
      rw [hder, hα', smul_smul] at he
      exact hNT _ _ he
  have hB := eventually_add_smul_ne hI (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
    (hqd.differentiable (by simp)) hMN.continuous (z := d 0) fun ζ _ t ht hz => by
      obtain ⟨hder, -, hone⟩ := hpass t ht hz
      refine ⟨hder ▸ hT0, fun a he => hNT ζ.2 (a * 2) ?_⟩
      dsimp only at he
      rw [hder, hone, ← add_smul, sub_add_cancel, one_smul, smul_smul] at he
      exact he
  have hab : ∀ x y z : ℝ, x • deriv d 0 + y • -u 0 + z • -v 0 = 0 → x = 0 ∧ y = 0 ∧ z = 0 :=
    fun x y z he => by simpa using h.indep 0 x (-y) (-z) (by simpa using he)
  filter_upwards [hA, hB, eventually_abs_linkingIntegral_ellipse h.contDiff_curve h.periodic
    h.injective hab] with ε hA hB hell
  -- both deformations miss the point at all times
  have extend : ∀ {G : ℝ → ℝ → ℝ → E3},
      (∀ s θ, Function.Periodic (G s θ) (2 * Real.pi)) →
      (∀ s t, Function.Periodic (fun θ => G s θ t) (2 * Real.pi)) →
      (∀ ζ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi), ∀ t ∈ Icc 0 (2 * Real.pi),
        G ζ.1 ζ.2 t ≠ d 0) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ t, G s θ t ≠ d 0 := by
    intro G hG1 hG2 hG s hs' θ t he
    obtain ⟨θ', hθ', eθ⟩ := (hG2 s t).exists_mem_Ico₀ Real.two_pi_pos θ
    obtain ⟨t', ht', et⟩ := (hG1 s θ').exists_mem_Ico₀ Real.two_pi_pos t
    exact hG (s, θ') ⟨hs', Ico_subset_Icc_self hθ'⟩ t' (Ico_subset_Icc_self ht')
      (et.symm.trans (eθ.symm.trans he))
  have hAp : ∀ s θ, Function.Periodic (fun t => q t + ε • M s θ t) (2 * Real.pi) := fun s θ t => by
    simp only [hqp t, (h.periodic_turnedDir κ s).1 θ t, hM]
  have hBp : ∀ s θ : ℝ, Function.Periodic (fun t => q t + ε • ((1 - s) • M 1 θ t + s • N θ))
      (2 * Real.pi) := fun s θ t => by
    simp only [hqp t, (h.periodic_turnedDir κ 1).1 θ t, hM]
  have hAθ : ∀ s t, Function.Periodic (fun θ => q t + ε • M s θ t) (2 * Real.pi) := fun s t =>
    ((h.periodic_turnedDir κ s).2 t).comp fun e => q t + ε • e
  have hMθ : ∀ t θ, M 1 (θ + 2 * Real.pi) t = M 1 θ t := fun t => (h.periodic_turnedDir κ 1).2 t
  have hBθ : ∀ s t : ℝ, Function.Periodic (fun θ => q t + ε • ((1 - s) • M 1 θ t + s • N θ))
      (2 * Real.pi) := fun s t θ => by
    simp only [hMθ t θ, hNp θ]
  have hA' := extend (G := fun s θ t => q t + ε • M s θ t) hAp hAθ hA
  have hB' := extend (G := fun s θ t => q t + ε • ((1 - s) • M 1 θ t + s • N θ)) hBp hBθ hB
  have hring : ∀ θ, ringPush d u v ε θ = fun t => q t + ε • M 0 θ t := fun θ => funext fun t => by
    simp [ringPush, hq, hM, turnedDir]
  refine ⟨fun θ t => by rw [hring]; exact hA' 0 (left_mem_Icc.2 zero_le_one) θ t, ?_⟩
  have hqG : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => q y.2 := hqd.comp _root_.contDiff_snd
  have k1 := liftIncrease_solidAngleAt_eq_of_family
    (G := fun y => q y.2 + ε • M y.1.1 y.1.2 y.2) (hqG.add (hMd.const_smul ε))
    (fun y => hAp y.1 y.2) hA' fun s t => (hAθ s t).eq.symm
  have k2 := liftIncrease_solidAngleAt_eq_of_family
    (G := fun y => q y.2 + ε • ((1 - y.1.1) • M 1 y.1.2 y.2 + y.1.1 • N y.1.2))
    (hqG.add (hMN.const_smul ε)) (fun y => hBp y.1 y.2) hB' fun s t => (hBθ s t).eq.symm
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at k2
  rw [sweepIncrease, AddCircle.liftIncrease_congr fun θ _ => by rw [hring], k1, k2]
  -- translating the curve
  set μ : ℝ → E3 := fun θ => d 0 + ε • (Real.cos θ • -u 0 + Real.sin θ • -v 0) with hμdef
  have hμN : ∀ θ, μ θ = d 0 - ε • N θ := fun θ => by
    simp only [hμdef, hN, planeDir, smul_neg, smul_add]
    abel
  have hμ : ∀ t θ, q t ≠ μ θ := fun t θ he => by
    refine hB' 1 (right_mem_Icc.2 zero_le_one) θ t ?_
    simp [he, hμN]
  rw [AddCircle.liftIncrease_congr (Ψ := fun θ => solidAngleAt q (μ θ)) fun θ _ => by
    simp only [solidAngleAt_add_const, hμN]]
  have hμd : ContDiff ℝ 1 μ := by rw [hμdef]; fun_prop
  have hd1 : ContDiff ℝ 1 d := h.contDiff_curve.of_le ENat.LEInfty.out
  have hq1 : ContDiff ℝ 1 q := hqd.of_le ENat.LEInfty.out
  have hdne : ∀ r θ, d r ≠ μ θ := fun r θ he =>
    hμ (r / 2) θ (by simpa [hq, mul_div_cancel₀] using he)
  rw [liftIncrease_solidAngleAt hq1 hqp hμd hμ, linkingIntegral_symm hq1 hμd hμ]
  have h2' := linkingIntegral_comp_int_mul_right hμd hd1 h.periodic (fun θ r => (hdne r θ).symm) 2
  have e : (fun t => d ((2 : ℤ) * t)) = q := funext fun t => by simp [hq]
  rw [e, ← linkingIntegral_symm hd1 hμd hdne] at h2'
  rw [h2']
  refine mul_ne_zero (by norm_num) fun h0 => ?_
  rw [h0, abs_zero] at hell
  linarith [Real.pi_pos]

end IsRingFrame

end Knot.GordonLitherland

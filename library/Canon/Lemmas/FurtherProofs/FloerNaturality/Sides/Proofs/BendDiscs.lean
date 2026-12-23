/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.Bridge.Sutured.Moves.BendModel
import Mathlib.Analysis.Complex.Tietze

/-!
# Discs in a bent manifold

A disc in one half of a bent manifold whose boundary lies in the ball of the bend is replaced by a
disc in the ball.  On the boundary of the ball either half is a disc, star-shaped in the
stereographic coordinate, so the part of the disc outside the ball is replaced by an extension of
its boundary values.

## Main results

* `FurtherProofs.FloerNaturality.exists_disc_of_isBendIn`: the disc in the ball.
-/

noncomputable section

open Set Function Filter Topology Metric Canon BirthModel Sutured.Moves
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

/-- **A star-shaped set extends maps**: the set where a function is not positive, when the function
is negative at the origin and increases along the rays. -/
theorem tietzeExtension_of_strictMonoOn {F : ℂ → ℝ} (hF : Continuous F) (h0 : F 0 < 0)
    (hm : ∀ w ≠ 0, StrictMonoOn (fun t : ℝ => F (t • w)) (Icc 0 1)) :
    TietzeExtension.{0} {w // F w ≤ 0} := by
  have hex : ∀ w, ∃ t ∈ Icc (0 : ℝ) 1, F (t • w) ≤ 0 ∧ (F w ≤ 0 → t = 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (s < t → F (s • w) < 0) ∧ (t < s → 0 < F (s • w)) := by
    intro w
    by_cases hw : F w ≤ 0
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hw, fun _ => rfl, fun s hs =>
        ⟨fun hs1 => ?_, fun h => absurd h hs.2.not_gt⟩⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · simpa using h0
      · have := hm w hw0 hs ⟨zero_le_one, le_rfl⟩ hs1
        simp only [one_smul] at this
        linarith
    · have hc : ContinuousOn (fun t : ℝ => F (t • w)) (Icc 0 1) := by fun_prop
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one hc
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using h0.le, by simpa using (not_le.1 hw).le⟩)
      have hw0 : w ≠ 0 := fun h => hw (h ▸ h0.le)
      refine ⟨t, ht, ht0.le, fun h => absurd h hw, fun s hs => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact (hm w hw0 hs ht h).trans_eq ht0
      · exact ht0.symm.trans_lt (hm w hw0 ht hs h)
  choose τ hτ hle h1 hτs using hex
  have hcont : Continuous τ := by
    refine continuous_iff_continuousAt.2 fun w => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases lt_or_ge a 0 with ha0 | ha0
      · exact .of_forall fun v => ha0.trans_le (hτ v).1
      · obtain ⟨s, has, hs⟩ := exists_between ha
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans has.le, hs.le.trans (hτ w).2⟩
        have hev := (show Continuous fun v => F (s • v) by fun_prop).continuousAt.eventually
          (eventually_lt_nhds ((hτs w s hs').1 hs))
        filter_upwards [hev] with v hv
        exact has.trans_le (not_lt.1 fun h => ((hτs v s hs').2 h).not_gt hv)
    · rcases lt_or_ge 1 b with hb1 | hb1
      · exact .of_forall fun v => (hτ v).2.trans_lt hb1
      · obtain ⟨s, hs, hsb⟩ := exists_between hb
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨(hτ w).1.trans hs.le, hsb.le.trans hb1⟩
        have hev := (show Continuous fun v => F (s • v) by fun_prop).continuousAt.eventually
          (eventually_gt_nhds ((hτs w s hs').2 hs))
        filter_upwards [hev] with v hv
        exact (not_lt.1 fun h => ((hτs v s hs').1 h).not_gt hv).trans_lt hsb
  exact .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨fun w => ⟨τ w • w, hle w⟩, (hcont.smul continuous_id).subtype_mk _⟩
    (ContinuousMap.ext fun w => Subtype.ext (by simp [h1 _ w.2]))

/-- The point of the sphere of radius `128` over a point of the plane. -/
def spherePoint (w : ℂ) : Space :=
  !₂[128 * (w.re ^ 2 + w.im ^ 2 - 1) / (1 + (w.re ^ 2 + w.im ^ 2)),
    256 * w.re / (1 + (w.re ^ 2 + w.im ^ 2)), 256 * w.im / (1 + (w.re ^ 2 + w.im ^ 2))]

/-- The denominators are positive. -/
theorem one_add_re_sq_pos (w : ℂ) : 0 < 1 + (w.re ^ 2 + w.im ^ 2) := by positivity

/-- The point depends continuously on the point of the plane. -/
theorem continuous_spherePoint : Continuous spherePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : Continuous fun w : ℂ => 1 + (w.re ^ 2 + w.im ^ 2) := by fun_prop
  fin_cases i
  all_goals exact Continuous.div (by fun_prop) h fun w => (one_add_re_sq_pos w).ne'

/-- The points are in the sphere. -/
theorem norm_spherePoint (w : ℂ) : ‖spherePoint w‖ = 128 := by
  have h := (one_add_re_sq_pos w).ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [spherePoint, Real.norm_eq_abs, sq_abs]
  simp
  field_simp
  ring

/-- The function increases along the meridians. -/
theorem strictMonoOn_flat_spherePoint {w : ℂ} (hw : w ≠ 0) :
    StrictMonoOn (fun t : ℝ => flat 1 (-1) (spherePoint (t • w))) (Icc 0 1) := by
  intro t ht t' ht' h
  have hn : 0 < w.re ^ 2 + w.im ^ 2 := by
    by_contra! h0
    exact hw (Complex.ext (by simp; nlinarith [sq_nonneg w.re, sq_nonneg w.im])
      (by simp; nlinarith [sq_nonneg w.re, sq_nonneg w.im]))
  obtain ⟨n, hn'⟩ : ∃ n, n = w.re ^ 2 + w.im ^ 2 := ⟨_, rfl⟩
  rw [← hn'] at hn
  obtain ⟨κ, hκ⟩ : ∃ κ, κ * n = w.re ^ 2 - w.im ^ 2 := ⟨(w.re ^ 2 - w.im ^ 2) / n, by field_simp⟩
  have hκ1 : κ ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have hpos : ∀ s : ℝ, 0 < 1 + s ^ 2 * n := fun s => by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, ∀ s, x s = 128 * (s ^ 2 * n - 1) / (1 + s ^ 2 * n) :=
    ⟨_, fun _ => rfl⟩
  have hval : ∀ s : ℝ, flat 1 (-1) (spherePoint (s • w)) =
      x s ^ 3 / 3 + x s + κ * (128 ^ 2 - x s ^ 2) := fun s => by
    have h1 : (s • w).re ^ 2 + (s • w).im ^ 2 = s ^ 2 * n := by
      rw [hn', Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : κ * (128 ^ 2 - x s ^ 2) = (256 * s * w.re / (1 + s ^ 2 * n)) ^ 2 -
        (256 * s * w.im / (1 + s ^ 2 * n)) ^ 2 := by
      have := (hpos s).ne'
      rw [hx]
      field_simp
      linear_combination 256 ^ 2 * s ^ 2 * hκ
    rw [h2, hx]
    simp only [flat, spherePoint, h1]
    simp
    ring
  have hlt : x t < x t' := by
    rw [hx, hx, div_lt_div_iff₀ (hpos t) (hpos t')]
    have : t ^ 2 * n < t' ^ 2 * n :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h ht.1 two_ne_zero) hn
    nlinarith
  simp only [hval]
  have h2 := pow_pos (sub_pos.2 hlt) 2
  have h3 : 0 < ((x t + x t') / 2 - κ) ^ 2 + (1 - κ ^ 2) + (x t' - x t) ^ 2 / 12 := by
    nlinarith [sq_nonneg ((x t + x t') / 2 - κ)]
  nlinarith [mul_pos (sub_pos.2 hlt) h3]

/-- The square of the norm in coordinates. -/
theorem sum_sq_eq_of_norm_eq {p : Space} {r : ℝ} (hp : ‖p‖ = r) :
    p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = r ^ 2 := by
  rw [← hp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- On the sphere the two model functions agree. -/
theorem height_eq_flat_of_norm_eq {p : Space} (hp : ‖p‖ = 128) :
    height 1 (-1) 0 p = flat 1 (-1) p :=
  height_zero_eq_flat _ _ (by rw [hp]; norm_num)

/-- The lower half of the sphere does not contain the pole. -/
theorem sub_pos_of_height_nonpos {p : Space} (hp : ‖p‖ = 128) (h : height 1 (-1) 0 p ≤ 0) :
    0 < 128 - p 0 := by
  by_contra! h0
  have h1 := sum_sq_eq_of_norm_eq hp
  rw [height_eq_flat_of_norm_eq hp, flat] at h
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-- The stereographic coordinate. -/
def sphereCoord (p : Space) : ℂ := ⟨p 1 / (128 - p 0), p 2 / (128 - p 0)⟩

/-- The point over the coordinate. -/
theorem spherePoint_sphereCoord {p : Space} (hp : ‖p‖ = 128) (h : 0 < 128 - p 0) :
    spherePoint (sphereCoord p) = p := by
  have h2 := h.ne'
  have h3 : (p 1 / (128 - p 0)) ^ 2 + (p 2 / (128 - p 0)) ^ 2 = (128 + p 0) / (128 - p 0) := by
    field_simp
    linear_combination sum_sq_eq_of_norm_eq hp
  have h4 : 1 + (128 + p 0) / (128 - p 0) = 256 / (128 - p 0) := by
    field_simp
    ring
  simp only [spherePoint, sphereCoord, h3, h4]
  ext i
  fin_cases i <;> simp <;> field_simp
  ring

/-- **The lower half of the sphere** of the bend extends maps. -/
theorem tietzeExtension_lower :
    TietzeExtension.{0} {p : Space // ‖p‖ = 128 ∧ height 1 (-1) 0 p ≤ 0} := by
  have := tietzeExtension_of_strictMonoOn (F := fun w => flat 1 (-1) (spherePoint w))
    ((contDiff_flat _ _).continuous.comp continuous_spherePoint)
    (by simp [flat, spherePoint]; norm_num) fun w hw => strictMonoOn_flat_spherePoint hw
  have hι : Continuous fun p : {p : Space // ‖p‖ = 128 ∧ height 1 (-1) 0 p ≤ 0} =>
      sphereCoord p.1 := by
    have h : ∀ i, Continuous fun p : {p : Space // ‖p‖ = 128 ∧ height 1 (-1) 0 p ≤ 0} => p.1 i :=
      fun i => by fun_prop
    have h0 : ∀ p : {p : Space // ‖p‖ = 128 ∧ height 1 (-1) 0 p ≤ 0}, 128 - p.1 0 ≠ 0 :=
      fun p => (sub_pos_of_height_nonpos p.2.1 p.2.2).ne'
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((h 1).div (continuous_const.sub (h 0)) h0).prodMk
        ((h 2).div (continuous_const.sub (h 0)) h0))
  have hP : ∀ p : {p : Space // ‖p‖ = 128 ∧ height 1 (-1) 0 p ≤ 0},
      spherePoint (sphereCoord p.1) = p.1 := fun p =>
    spherePoint_sphereCoord p.2.1 (sub_pos_of_height_nonpos p.2.1 p.2.2)
  have h1 : ∀ p : {p : Space // ‖p‖ = 128 ∧ height 1 (-1) 0 p ≤ 0},
      flat 1 (-1) (spherePoint (sphereCoord p.1)) ≤ 0 := fun p => by
    rw [hP, ← height_eq_flat_of_norm_eq p.2.1]
    exact p.2.2
  have h2 : ∀ w : {w // flat 1 (-1) (spherePoint w) ≤ 0},
      ‖spherePoint w.1‖ = 128 ∧ height 1 (-1) 0 (spherePoint w.1) ≤ 0 := fun w =>
    ⟨norm_spherePoint _, (height_eq_flat_of_norm_eq (norm_spherePoint _)).trans_le w.2⟩
  exact .of_retract ⟨_, hι.subtype_mk h1⟩
    ⟨_, (continuous_spherePoint.comp continuous_subtype_val).subtype_mk h2⟩
    (ContinuousMap.ext fun p => Subtype.ext (hP p))

/-- **The upper half of the sphere** of the bend extends maps. -/
theorem tietzeExtension_upper :
    TietzeExtension.{0} {p : Space // ‖p‖ = 128 ∧ 0 ≤ height 1 (-1) 0 p} := by
  have := tietzeExtension_lower
  have h : ∀ p : Space, (‖p‖ = 128 ∧ 0 ≤ height 1 (-1) 0 p) ↔
      ‖birthSwap'.toHomeomorph p‖ = 128 ∧
        height 1 (-1) 0 (birthSwap'.toHomeomorph p) ≤ 0 := fun p => by
    rw [birthSwap'.coe_toHomeomorph, birthSwap'.norm_map, height_birthSwap', neg_nonpos]
  exact .of_homeo (Homeomorph.subtype (q := fun p => ‖p‖ = 128 ∧ height 1 (-1) 0 p ≤ 0)
    birthSwap'.toHomeomorph h)

/-- **A map is pushed into a closed set**: where it leaves the closed set, the values on the common
boundary are extended. -/
theorem exists_push {M : Type*} [TopologicalSpace M] {C C' E : Set M} [TietzeExtension.{0} E]
    (hC : IsClosed C) (hC' : IsClosed C') (hu : ∀ x, x ∉ C → x ∈ C') {S : Set ℂ} {D : ℂ → M}
    (hD : ContinuousOn D S) (hE : ∀ z ∈ S, D z ∈ C → D z ∈ C' → D z ∈ E) :
    ∃ D' : ℂ → M, ContinuousOn D' S ∧ (∀ z ∈ S, D z ∈ C → D' z = D z) ∧
      ∀ z ∈ S, D z ∉ C → D' z ∈ E := by
  classical
  have hc := hD.domRestrict
  have hs : IsClosed {x : S | D x ∈ C ∩ C'} := (hC.inter hC').preimage hc
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs (⟨fun x => ⟨D x, hE _ x.1.2 x.2.1 x.2.2⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩ : C({x : S | D x ∈ C ∩ C'}, E))
  refine ⟨fun z => if h : z ∈ S ∧ D z ∉ C then g ⟨z, h.1⟩ else D z, ?_, fun z _ hz => ?_,
    fun z hz hz' => ?_⟩
  · have he : S.domRestrict (fun z => if h : z ∈ S ∧ D z ∉ C then (g ⟨z, h.1⟩ : M) else D z) =
        fun x : S => if D x ∈ C then D x else g x := funext fun x => by
      by_cases h : D x ∈ C <;> simp [h]
    rw [continuousOn_iff_continuous_domRestrict, he]
    refine Continuous.if (fun x hx => ?_) hc (continuous_subtype_val.comp g.continuous)
    have h1 : D x ∈ C := (hC.preimage hc).frontier_subset hx
    have h2 : {x : S | D x ∈ C}ᶜ ⊆ {x : S | D x ∈ C'} := fun y hy => hu _ hy
    have h2 : D x ∈ C' := closure_minimal h2 (hC'.preimage hc)
      (frontier_subset_closure ((frontier_compl {x : S | D x ∈ C}).ge hx))
    exact (congrArg Subtype.val (ContinuousMap.congr_fun hg ⟨x, h1, h2⟩)).symm
  · simp [hz]
  · simp [hz, hz']

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
  {ψ : OpenPartialHomeomorph M Space} {U V : Set M}

/-- In the chart the closure of the bent half is where the model function is not positive. -/
theorem symm_mem_closure_iff (hψ : IsBendIn ψ U V) {p : Space} (hp : ‖p‖ = 128) :
    ψ.symm p ∈ closure V ↔ height 1 (-1) 0 p ≤ 0 := by
  have hpt : p ∈ ψ.target := hψ.closedBall_subset (mem_closedBall_zero_iff.2 hp.le)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! h0
    have h1 : ∀ᶠ x in 𝓝 (ψ.symm p), 0 < height 1 (-1) 0 (ψ x) :=
      ((contDiff_height _ _ _).continuous.continuousAt.comp
        (ψ.continuousAt (ψ.map_target hpt))).eventually
          (eventually_gt_nhds (by simpa [ψ.right_inv hpt] using h0))
    obtain ⟨x, ⟨hx, hxs⟩, hxV⟩ := mem_closure_iff_nhds.1 h _
      (h1.and (ψ.open_source.eventually_mem (ψ.map_target hpt)))
    exact (((hψ.mem_iff x hxs).2.1 hxV).trans hx).false
  · let q : ℝ → Space := fun s => p - s • EuclideanSpace.single 0 1
    have hq : Continuous q := by fun_prop
    have hq0 : q 0 = p := by simp [q]
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), 2048 < ‖q s‖ ^ 2 :=
      (show Continuous fun s => ‖q s‖ ^ 2 by fun_prop).continuousAt.eventually
        (eventually_gt_nhds (by simp only [hq0, hp]; norm_num))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ ψ.target :=
      hq.continuousAt.eventually (ψ.open_target.eventually_mem (by rwa [hq0]))
    have h3 : Tendsto (fun s => ψ.symm (q s)) (𝓝[>] 0) (𝓝 (ψ.symm p)) :=
      (((ψ.continuousAt_symm hpt).tendsto.comp (hq0 ▸ hq.tendsto 0))).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h3 ?_
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with s h1 h2 hs
    refine (hψ.mem_iff _ (ψ.map_target h2)).2.2 ?_
    rw [ψ.right_inv h2, height_zero_eq_flat _ _ h1.le]
    refine lt_of_lt_of_le ?_ ((height_eq_flat_of_norm_eq hp).symm.trans_le h)
    have hs0 : 0 < s := hs
    simp only [flat, q]
    simp
    nlinarith [sq_nonneg (2 * p 0 - s), sq_nonneg s]

omit [ChartedSpace Space M] in
/-- A disc in a set whose trace on the sphere of the chart extends maps is replaced by one in the
ball. -/
theorem exists_disc_of_iff [T2Space M] (hψ : closedBall 0 128 ⊆ ψ.target) {K : Set M}
    {P : Space → Prop} (hP : TietzeExtension.{0} {p : Space // ‖p‖ = 128 ∧ P p})
    (hK : ∀ p, ‖p‖ = 128 → (ψ.symm p ∈ K ↔ P p)) {D : ℂ → M} (hD : ContinuousOn D (closedBall 0 1))
    (hb : MapsTo D (sphere 0 1) (ψ.symm '' closedBall 0 128)) (hDK : MapsTo D (closedBall 0 1) K) :
    ∃ D' : ℂ → M, ContinuousOn D' (closedBall 0 1) ∧
      MapsTo D' (closedBall 0 1) (K ∩ ψ.symm '' closedBall 0 128) ∧ EqOn D' D (sphere 0 1) := by
  have hs : {p : Space | ‖p‖ = 128 ∧ P p} ⊆ ψ.symm.source := fun p hp =>
    hψ (mem_closedBall_zero_iff.2 hp.1.le)
  have : TietzeExtension.{0} {p : Space | ‖p‖ = 128 ∧ P p} := hP
  have := TietzeExtension.of_homeo.{0} (ψ.symm.homeomorphOfImageSubsetSource hs rfl).symm
  have hC : IsClosed (ψ.symm '' closedBall 0 128) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hψ)).isClosed
  have hC' : IsClosed (ψ.symm '' ball 0 128)ᶜ :=
    (ψ.symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hψ)).isClosed_compl
  have hE : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ ψ.symm '' closedBall 0 128 →
      D z ∈ (ψ.symm '' ball 0 128)ᶜ → D z ∈ ψ.symm '' {p : Space | ‖p‖ = 128 ∧ P p} := by
    rintro z hz ⟨p, hp, hpz⟩ h'
    have hp1 : ‖p‖ = 128 := le_antisymm (mem_closedBall_zero_iff.1 hp) (not_lt.1 fun h =>
      h' ⟨p, mem_ball_zero_iff.2 h, hpz⟩)
    exact ⟨p, ⟨hp1, (hK p hp1).1 (hpz ▸ hDK hz)⟩, hpz⟩
  obtain ⟨D', h1, h2, h3⟩ := exists_push hC hC'
    (fun x hx h => hx (image_mono ball_subset_closedBall h)) hD hE
  refine ⟨D', h1, fun z hz => ?_, fun z hz => h2 z (sphere_subset_closedBall hz) (hb hz)⟩
  by_cases h : D z ∈ ψ.symm '' closedBall 0 128
  · rw [h2 z hz h]
    exact ⟨hDK hz, h⟩
  · obtain ⟨p, hp, hpz⟩ := h3 z hz h
    rw [← hpz]
    exact ⟨(hK p hp.1).2 hp.2, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hp.1.le)⟩

/-- **A disc in one half of a bent manifold** whose boundary lies in the ball of the bend is
replaced by a disc in the ball. -/
theorem exists_disc_of_isBendIn [T2Space M] (hψ : IsBendIn ψ U V)
    {D : ℂ → M} (hD : ContinuousOn D (closedBall 0 1))
    (hb : MapsTo D (sphere 0 1) (ψ.symm '' closedBall 0 128)) :
    (MapsTo D (closedBall 0 1) (closure V) → ∃ D' : ℂ → M, ContinuousOn D' (closedBall 0 1) ∧
      MapsTo D' (closedBall 0 1) (closure V ∩ ψ.symm '' closedBall 0 128) ∧
        EqOn D' D (sphere 0 1)) ∧
    (MapsTo D (closedBall 0 1) Vᶜ → ∃ D' : ℂ → M, ContinuousOn D' (closedBall 0 1) ∧
      MapsTo D' (closedBall 0 1) (Vᶜ ∩ ψ.symm '' closedBall 0 128) ∧
        EqOn D' D (sphere 0 1)) :=
  ⟨exists_disc_of_iff hψ.closedBall_subset tietzeExtension_lower
    (fun _ => symm_mem_closure_iff hψ) hD hb,
  exists_disc_of_iff hψ.closedBall_subset tietzeExtension_upper (fun p hp => by
    have hpt : p ∈ ψ.target := hψ.closedBall_subset (mem_closedBall_zero_iff.2 hp.le)
    rw [mem_compl_iff, (hψ.mem_iff _ (ψ.map_target hpt)).2, ψ.right_inv hpt, not_lt]) hD hb⟩

end FurtherProofs.FloerNaturality

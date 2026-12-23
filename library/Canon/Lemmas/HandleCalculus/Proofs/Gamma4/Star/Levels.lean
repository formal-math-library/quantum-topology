/-
The levels from which a ball is star-like, along a path of balls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Open
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Levels from which balls are star-like

The levels from which a marked ball is star-like form an interval, and stay such levels for
nearby times along a path of balls. So they can be chosen to depend smoothly on time, with given
values at finitely many times. They go along with diffeomorphisms which are affine in the height.

## Main definitions and results

* `HandleCalculus.Gamma4.IsStarAt`: the ball is star-like from a given level.
* `HandleCalculus.Gamma4.IsStarAt.image`, `HandleCalculus.Gamma4.IsStarAt.of_between`
* `HandleCalculus.Gamma4.eventually_isStarAt`, `HandleCalculus.Gamma4.exists_levelPath`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm contDiff_sqNorm)

/-- The boundary meets the level `z₀` in one circle and all tangencies face away from it. -/
def IsStarAt (B : Set (ℂ × ℝ)) (z₀ : ℝ) : Prop :=
  IsConnected (frontier B ∩ Prod.snd ⁻¹' {z₀}) ∧
    ∀ x τ, IsTangency B x τ → 0 < (x.2 - z₀) * τ

variable {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Being star-like from a level, read in a marking. -/
theorem isStarAt_image_iff {z₀ : ℝ} :
    IsStarAt (φ '' unitBall) z₀ ↔
      IsConnected (frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {z₀}) ∧
        ∀ x, ballFun φ x = 0 → (∀ a : ℂ, fderiv ℝ (ballFun φ) x (a, 0) = 0) →
          0 < (x.2 - z₀) * fderiv ℝ (ballFun φ) x (0, 1) := by
  refine and_congr_right fun _ => ⟨fun h x hx hh => ?_, fun h x τ hx => ?_⟩
  · refine h x _ (isTangency_image_iff.2 ⟨hx, hh, mul_self_pos.2 fun h0 => ?_⟩)
    refine fderiv_ballFun_ne_zero φ hx (ContinuousLinearMap.ext fun v => ?_)
    rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hh, h0]
    simp
  · obtain ⟨h0, hh, hτ⟩ := isTangency_image_iff.1 hx
    have := h x h0 hh
    set D := fderiv ℝ (ballFun φ) x (0, 1)
    by_contra! hle
    nlinarith [mul_pos this hτ, mul_self_pos.2 (right_ne_zero_of_mul hτ.ne')]

/-- A level from which a ball is star-like is regular. -/
theorem IsStarAt.isRegularLevel {B : Set (ℂ × ℝ)} {z₀ : ℝ} (h : IsStarAt B z₀) :
    IsRegularLevel B z₀ := fun x τ hx hxz => by
  have := h.2 x τ hx
  simp [hxz] at this

/-- Diffeomorphisms which are affine and increasing in the height keep star-likeness. -/
theorem IsStarAt.image {Q : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {c k : ℝ} (hk : 0 < k)
    (hQ : ∀ p, (Q p).2 = c + k * p.2) {z₀ : ℝ} (h : IsStarAt (φ '' unitBall) z₀) :
    IsStarAt (φ.trans Q '' unitBall) (c + k * z₀) := by
  rw [isStarAt_image_iff] at h ⊢
  have hFd : Differentiable ℝ (ballFun φ) := (contDiff_ballFun φ).differentiable (by simp)
  have hF'd : Differentiable ℝ (ballFun (φ.trans Q)) :=
    (contDiff_ballFun _).differentiable (by simp)
  have hQd : ∀ p, HasFDerivAt Q (fderiv ℝ Q p) p := fun p =>
    (Q.contDiff.differentiable (by simp) p).hasFDerivAt
  have hQi : Injective ⇑Q := Q.injective
  have hQs : Surjective ⇑Q := Q.surjective
  refine ⟨?_, fun y hy hh => ?_⟩
  · have e : frontier (φ.trans Q '' unitBall) ∩ Prod.snd ⁻¹' {c + k * z₀} =
        Q '' (frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {z₀}) := by
      rw [image_trans, image_inter hQi]
      have hf : frontier (Q '' (φ '' unitBall)) = Q '' frontier (φ '' unitBall) :=
        (Q.toHomeomorph.image_frontier _).symm
      rw [hf]
      ext y
      obtain ⟨p, rfl⟩ := hQs y
      simp [hQ, hQi.eq_iff, mul_right_inj' hk.ne']
    rw [e]
    exact h.1.image Q Q.continuous.continuousOn
  · obtain ⟨p, rfl⟩ := hQs y
    have e : ballFun φ = fun q => ballFun (φ.trans Q) (Q q) := funext fun q => by
      simp only [ballFun]
      rw [show (φ.trans Q).symm (Q q) = φ.symm q from (φ.trans Q).injective
        (((φ.trans Q).apply_symm_apply _).trans (congrArg Q (φ.apply_symm_apply q)).symm)]
    have hd : fderiv ℝ (ballFun φ) p =
        (fderiv ℝ (ballFun (φ.trans Q)) (Q p)).comp (fderiv ℝ Q p) := by
      conv_lhs => rw [e]
      exact ((hF'd (Q p)).hasFDerivAt.comp p (hQd p)).fderiv
    have hsnd : ∀ v, (fderiv ℝ Q p v).2 = k * v.2 := by
      intro v
      have h1 : HasFDerivAt (fun q => (Q q).2)
          ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ Q p)) p :=
        (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp p (hQd p)
      have h2 : HasFDerivAt (fun q => (Q q).2) (k • ContinuousLinearMap.snd ℝ ℂ ℝ) p := by
        simp only [hQ]
        exact (((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt).const_mul k).const_add c
      simpa using congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L v) (h1.unique h2)
    have hv : ∀ v, fderiv ℝ (ballFun φ) p v =
        k * v.2 * fderiv ℝ (ballFun (φ.trans Q)) (Q p) (0, 1) := fun v => by
      rw [hd, ContinuousLinearMap.comp_apply]
      rw [show fderiv ℝ Q p v =
        ((fderiv ℝ Q p v).1, 0) + (fderiv ℝ Q p v).2 • ((0 : ℂ), (1 : ℝ)) by simp]
      rw [map_add, map_smul, hh, hsnd]
      simp
    have h0 : ballFun φ p = 0 := by rw [e]; exact hy
    have hpos := h.2 p h0 fun a => by rw [hv]; simp
    rw [hv] at hpos
    simp only [mul_one] at hpos
    rw [hQ]
    linarith [show (c + k * p.2 - (c + k * z₀)) * fderiv ℝ (ballFun (φ.trans Q)) (Q p) (0, 1) =
      (p.2 - z₀) * (k * fderiv ℝ (ballFun (φ.trans Q)) (Q p) (0, 1)) by ring]

/-- The translation of space by a height. -/
def raise (c : ℝ) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv := Equiv.prodCongr (Equiv.refl ℂ) (Equiv.addRight c)
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff

/-- A raised point. -/
@[simp] theorem raise_apply (c : ℝ) (p : ℂ × ℝ) : raise c p = (p.1, p.2 + c) := rfl

/-- A point raised back. -/
@[simp] theorem raise_symm_apply (c : ℝ) (p : ℂ × ℝ) : (raise c).symm p = (p.1, p.2 + -c) := rfl

/-- A path of balls raised by a smooth amount. -/
theorem IsDiffeoPath.trans_raise (hΦ : IsDiffeoPath Φ) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsDiffeoPath fun t => (Φ t).trans (raise (c t)) :=
  hΦ.trans ⟨(contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add (hc.comp contDiff_fst)),
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add (hc.comp contDiff_fst).neg)⟩

/-- A ball which is star-like from two levels is star-like from those between them. -/
theorem IsStarAt.of_between {za zb z : ℝ} (ha : IsStarAt (φ '' unitBall) za)
    (hb : IsStarAt (φ '' unitBall) zb) (hz : z ∈ Icc za zb) :
    IsStarAt (φ '' unitBall) z := by
  rcases hz.1.lt_or_eq with hlt | rfl
  swap
  · exact ha
  have hno : ∀ x τ, IsTangency (φ '' unitBall) x τ → x.2 ∉ Icc za zb := fun x τ hx hm => by
    have h1 := ha.2 x τ hx
    have h2 := hb.2 x τ hx
    rcases mul_pos_iff.1 h1 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 hm.2) h.2.le]
    · linarith [hm.1, h.1]
  refine isStarAt_image_iff.2 ⟨?_, fun x hx hh => ?_⟩
  · let c : ℝ → ℝ := fun u => -(za + u * (z - za))
    have hc : ContDiff ℝ ∞ c := (contDiff_const.add (contDiff_id.mul contDiff_const)).neg
    obtain ⟨Θ, -, -, -, hlev, himg⟩ := exists_levels_diffeoPath
      ((IsDiffeoPath.const φ).trans_raise hc) (A := {(0 : ℝ)}) fun u hu a ha' x τ hx hxz => by
        rw [Finset.mem_singleton] at ha'
        subst ha'
        obtain ⟨h0, hh, hτ⟩ := isTangency_image_iff.1 hx
        have hd : ∀ v, fderiv ℝ (ballFun (φ.trans (raise (c u)))) x v =
            fderiv ℝ (ballFun φ) (x + (0, -c u)) v := fun v => by
          rw [show ballFun (φ.trans (raise (c u))) = fun p => ballFun φ (p + (0, -c u)) by
            funext p
            simp only [ballFun]
            rw [show (φ.trans (raise (c u))).symm p = φ.symm ((raise (c u)).symm p) from rfl,
              raise_symm_apply]
            congr 3
            ext <;> simp]
          rw [fderiv_comp_add_right]
        have hp : IsTangency (φ '' unitBall) (x + (0, -c u)) τ := by
          refine isTangency_image_iff.2 ⟨?_, fun a => by rw [← hd]; exact hh a,
            by rw [← hd]; exact hτ⟩
          rw [show ballFun φ (x + (0, -c u)) = ballFun (φ.trans (raise (c u))) x by
            simp only [ballFun]
            rw [show (φ.trans (raise (c u))).symm x = φ.symm ((raise (c u)).symm x) from rfl,
              raise_symm_apply]
            congr 3
            ext <;> simp]
          exact h0
        refine hno _ _ hp ?_
        simp only [Prod.snd_add, hxz, zero_add, c, neg_neg, mem_Icc]
        constructor <;> nlinarith [hu.1, hu.2, hz.2]
    have h0 := (himg 0 ⟨le_rfl, zero_le_one⟩).1
    have h1 := (himg 1 ⟨zero_le_one, le_rfl⟩).1
    have hri : ∀ v, Injective ⇑(raise v) := fun v => (raise v).injective
    have key : ∀ u, frontier (φ.trans (raise (c u)) '' unitBall) ∩ Prod.snd ⁻¹' {0} =
        raise (c u) '' (frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {-c u}) := fun u => by
      have hf : frontier (raise (c u) '' (φ '' unitBall)) =
          raise (c u) '' frontier (φ '' unitBall) :=
        ((raise (c u)).toHomeomorph.image_frontier _).symm
      rw [image_trans, image_inter (hri (c u)), hf]
      ext y
      obtain ⟨p, rfl⟩ : ∃ p, raise (c u) p = y := (raise (c u)).surjective y
      rw [mem_inter_iff, mem_inter_iff, (hri (c u)).mem_set_image, (hri (c u)).mem_set_image,
        mem_preimage, mem_preimage, mem_singleton_iff, mem_singleton_iff, raise_apply]
      constructor <;> rintro ⟨hp, hp2⟩ <;> exact ⟨hp, by linarith⟩
    have hplane : ∀ p, (Θ 1 ((Θ 0).symm p)).2 = 0 ↔ p.2 = 0 := fun p => by
      rw [(hlev 1 _ 0 (Finset.mem_singleton_self 0)).1,
        ← (hlev 0 _ 0 (Finset.mem_singleton_self 0)).1, Diffeomorph.apply_symm_apply]
    have e : frontier (φ.trans (raise (c 1)) '' unitBall) ∩ Prod.snd ⁻¹' {0} =
        (fun p => Θ 1 ((Θ 0).symm p)) ''
          (frontier (φ.trans (raise (c 0)) '' unitBall) ∩ Prod.snd ⁻¹' {0}) := by
      rw [← h0, ← h1]
      ext y
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hy⟩
        refine ⟨Θ 0 q, ⟨mem_image_of_mem _ hq, ?_⟩, by simp⟩
        have := hplane (Θ 0 q)
        rw [Diffeomorph.symm_apply_apply] at this
        exact this.1 hy
      · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hy⟩, rfl⟩
        refine ⟨by simp only [Diffeomorph.symm_apply_apply]; exact mem_image_of_mem _ hq, ?_⟩
        exact (hplane _).2 hy
    have hcon : IsConnected (frontier (φ.trans (raise (c 1)) '' unitBall) ∩
        Prod.snd ⁻¹' {0}) := by
      rw [e, key 0]
      refine IsConnected.image (IsConnected.image ?_ _ (raise _).continuous.continuousOn) _
        ((Θ 1).continuous.comp (Θ 0).symm.continuous).continuousOn
      simpa [c] using ha.1
    rw [key 1] at hcon
    have := hcon.image (raise (c 1)).symm (raise (c 1)).symm.continuous.continuousOn
    rw [← image_comp] at this
    simpa [c, Function.comp_def, add_assoc, add_comm, add_left_comm, sub_eq_add_neg] using this
  · have h1 := (isStarAt_image_iff.1 ha).2 x hx hh
    have h2 := (isStarAt_image_iff.1 hb).2 x hx hh
    set D := fderiv ℝ (ballFun φ) x (0, 1)
    rcases mul_pos_iff.1 h1 with ⟨-, hD⟩ | ⟨-, hD⟩ <;> nlinarith [hz.1, hz.2]

/-- **A level from which a ball is star-like is one for nearby times.** -/
theorem eventually_isStarAt (hΦ : IsDiffeoPath Φ) {t₀ z₀ : ℝ}
    (h : IsStarAt (Φ t₀ '' unitBall) z₀) : ∀ᶠ t in 𝓝 t₀, IsStarAt (Φ t '' unitBall) z₀ := by
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ ({z₀} : Finset ℝ), IsRegularLevel (Φ t '' unitBall) a :=
    (Finset.eventually_all _).2 fun a ha =>
      eventually_isRegularLevel hΦ (Finset.mem_singleton.1 ha ▸ h.isRegularLevel)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨T, -, -, hT⟩ := exists_transport hΦ hδ hball
  have hsign : ∀ᶠ t in 𝓝 t₀, ∀ x, ballFun (Φ t) x = 0 →
      (∀ a : ℂ, fderiv ℝ (ballFun (Φ t)) x (a, 0) = 0) →
        0 < (x.2 - z₀) * fderiv ℝ (ballFun (Φ t)) x (0, 1) := by
    obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))
    have hcont : Continuous fun q : ℝ × (ℂ × ℝ) =>
        (q.2.2 - z₀) * fderiv ℝ (ballFun (Φ q.1)) q.2 (0, 1) :=
      (((continuous_snd.comp continuous_snd).sub continuous_const)).mul
        (hΦ.continuous_fderiv_ballFun (0, 1))
    have hclose : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ballFun (Φ t) x = 0 →
        (fderiv ℝ (ballFun (Φ t)) x (1, 0) = 0 ∧
          fderiv ℝ (ballFun (Φ t)) x (Complex.I, 0) = 0) →
          0 < (x.2 - z₀) * fderiv ℝ (ballFun (Φ t)) x (0, 1) := by
      refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
      by_cases hx : ballFun (Φ t₀) x = 0 ∧ fderiv ℝ (ballFun (Φ t₀)) x (1, 0) = 0 ∧
          fderiv ℝ (ballFun (Φ t₀)) x (Complex.I, 0) = 0
      · have hh : ∀ a : ℂ, fderiv ℝ (ballFun (Φ t₀)) x (a, 0) = 0 := fun a => by
          rw [show ((a, 0) : ℂ × ℝ) = a.re • ((1 : ℂ), (0 : ℝ)) + a.im • (Complex.I, (0 : ℝ)) by
            simp, map_add, map_smul, map_smul, hx.2.1, hx.2.2]
          simp
        exact ((hcont.tendsto (t₀, x)).eventually_const_lt
          ((isStarAt_image_iff.1 h).2 x hx.1 hh)).mono fun q hq _ _ => hq
      · rcases not_and_or.1 hx with hx | hx
        · exact (hΦ.contDiff_ballFun.continuous.continuousAt.eventually_ne
            (x := (t₀, x)) hx).mono fun q hq h0 _ => absurd h0 hq
        · rcases not_and_or.1 hx with hx | hx
          · exact ((hΦ.continuous_fderiv_ballFun _).continuousAt.eventually_ne
              (x := (t₀, x)) hx).mono fun q hq _ h0 => absurd h0.1 hq
          · exact ((hΦ.continuous_fderiv_ballFun _).continuousAt.eventually_ne
              (x := (t₀, x)) hx).mono fun q hq _ h0 => absurd h0.2 hq
    filter_upwards [hclose, Metric.closedBall_mem_nhds t₀ one_pos] with t ht hti x hx hh
    rw [Real.closedBall_eq_Icc] at hti
    exact ht x (hKmem t hti x hx.le) hx ⟨hh 1, hh Complex.I⟩
  filter_upwards [hsign, Metric.closedBall_mem_nhds t₀ (half_pos hδ)] with t ht hti
  refine isStarAt_image_iff.2 ⟨?_, ht⟩
  obtain ⟨hlev, himg⟩ := hT t hti
  have e : frontier (Φ t '' unitBall) ∩ Prod.snd ⁻¹' {z₀} =
      (T t).symm '' (frontier (Φ t₀ '' unitBall) ∩ Prod.snd ⁻¹' {z₀}) := by
    rw [← himg]
    ext y
    constructor
    · rintro ⟨hy, hyz⟩
      exact ⟨T t y, ⟨mem_image_of_mem _ hy, (hlev y z₀ (Finset.mem_singleton_self _)).2 hyz⟩,
        (T t).symm_apply_apply y⟩
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hqz⟩, rfl⟩
      rw [Diffeomorph.symm_apply_apply]
      exact ⟨hq, (hlev q z₀ (Finset.mem_singleton_self _)).1 hqz⟩
  rw [e]
  exact h.1.image _ (T t).symm.continuous.continuousOn

/-- **Levels chosen smoothly along a path of star-like balls**, with given values at given
times. -/
theorem exists_levelPath (hΦ : IsDiffeoPath Φ)
    (hst : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, IsStarAt (Φ t '' unitBall) z)
    {z0 z1 : ℝ} (h0 : IsStarAt (Φ 0 '' unitBall) z0) (h1 : IsStarAt (Φ 1 '' unitBall) z1) :
    ∃ z : ℝ → ℝ, ContDiff ℝ ∞ z ∧ z 0 = z0 ∧ z 1 = z1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsStarAt (Φ t '' unitBall) (z t) := by
  let S : ℝ → Set ℝ := fun t => {z | t ∈ Icc (0 : ℝ) 1 → IsStarAt (Φ t '' unitBall) z}
  have hconv : ∀ t, Convex ℝ (S t) := fun t => Real.convex_iff_isPreconnected.2
    (isPreconnected_iff_ordConnected.2
      ⟨fun a ha b hb z hz ht => (ha ht).of_between (hb ht) hz⟩)
  have hloc : ∀ t, ∃ c : ℝ, ∀ᶠ u in 𝓝 t, c ∈ S u := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := hst t ht
      exact ⟨c, (eventually_isStarAt hΦ hc).mono fun u hu _ => hu⟩
    · exact ⟨0, Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds ht)
        fun u hu h => absurd h hu⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (I := 𝓘(ℝ, ℝ)) (n := ⊤)
    hconv hloc
  obtain ⟨ε, hε, hε0⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_isStarAt hΦ h0).and (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨ε', hε', hε1⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_isStarAt hΦ h1).and (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  let b : ℝ → ℝ := fun t => Real.smoothTransition (1 - t / ε)
  let b' : ℝ → ℝ := fun t => Real.smoothTransition (1 - (1 - t) / ε')
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const ε))
  have hb' : ContDiff ℝ ∞ b' := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.sub contDiff_id).div_const ε'))
  have hsm : ContDiff ℝ ∞ fun t => g t + b t * (z0 - g t) + b' t * (z1 - g t) :=
    (g.contMDiff.contDiff.add (hb.mul (contDiff_const.sub g.contMDiff.contDiff))).add
      (hb'.mul (contDiff_const.sub g.contMDiff.contDiff))
  have hoff : ∀ t, 1 / 2 ≤ t → b t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : ε ≤ 1 / 2 := by
      by_contra! h
      have := (hε0 (1 / 2) (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg] <;> linarith)).2
      linarith
    rw [sub_nonpos, le_div_iff₀ hε]; linarith)
  have hoff' : ∀ t, t ≤ 1 / 2 → b' t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : ε' ≤ 1 / 2 := by
      by_contra! h
      have := (hε1 (1 / 2) (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos] <;> linarith)).2
      linarith
    rw [sub_nonpos, le_div_iff₀ hε']; linarith)
  refine ⟨_, hsm, ?_, ?_, fun t ht => ?_⟩
  · simp [hoff' 0 (by norm_num), b, Real.smoothTransition.one]
  · simp [hoff 1 (by norm_num), b', Real.smoothTransition.one]
  · have mix : ∀ {w : ℝ} (s : ℝ), 0 ≤ s → s ≤ 1 → IsStarAt (Φ t '' unitBall) w →
        IsStarAt (Φ t '' unitBall) (g t + s * (w - g t)) := fun {w} s hs hs' hw => by
      have := (hconv t) (hg t) (fun _ => hw) (sub_nonneg.2 hs') hs (by ring) ht
      convert this using 1
      simp only [smul_eq_mul]
      ring
    rcases le_total t (1 / 2) with h | h
    · simp only [hoff' t h, zero_mul, add_zero]
      by_cases hbz : b t = 0
      · simpa [hbz] using hg t ht
      refine mix _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hε0 t ?_).1
      by_contra hout
      refine hbz (Real.smoothTransition.zero_of_nonpos ?_)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, not_lt] at hout
      rw [sub_nonpos, le_div_iff₀ hε]; linarith
    · simp only [hoff t h, zero_mul, add_zero]
      by_cases hbz : b' t = 0
      · simpa [hbz] using hg t ht
      refine mix _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hε1 t ?_).1
      by_contra hout
      refine hbz (Real.smoothTransition.zero_of_nonpos ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2),
        not_lt] at hout
      rw [sub_nonpos, le_div_iff₀ hε']; linarith

end HandleCalculus.Gamma4

end

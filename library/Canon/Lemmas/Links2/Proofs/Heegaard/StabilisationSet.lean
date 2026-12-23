import Canon.Bridge.Proofs.Heegaard.Stable.TubeBend
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Outside

/-!
# Stabilisations of Heegaard splittings

`Manifold3.IsStabilisation` adds a round tube with smoothed corners to the first piece of a
splitting. `Canon.IsStabilisationSet U V` describes the side `V` of a stabilised splitting without
fixing its shape, by a chart, two curves with discs and the picture of a birth of two critical
points. The two notions differ in two ways.

* The handles have different shapes, so the two notions never hold for the same pair of sets and
  can only be compared up to ambient isotopy.
* The picture of the birth in `Canon.IsStabilisationSet` may be drawn in a chart that is only
  continuous. `Bridge.Stable.IsBend` asks for the same picture in a smooth chart.

With a smooth chart the two notions agree up to ambient isotopy, for every smooth Heegaard splitting
of a closed connected oriented three-manifold.

## Main results

* `Published2.Links.Heegaard.exists_isStabilisation_iff`: a set is isotopic to a stabilisation
  exactly if it is isotopic to a stabilisation set with a birth in a smooth chart.
* `Published2.Links.Heegaard.exists_isStabilisationSet`: every stabilisation gives such a set.
* `Published2.Links.Heegaard.not_isStabilisation`: the two notions never hold for the same sets.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Heegaard

open Canon Canon.BirthModel Bridge.Stable Bridge.HeegaardStable Manifold3

/-- If two functions vanish at `p` and have the same negative side, then the second does not
decrease in a direction in which the first one increases. -/
private theorem nonneg_of_pos {u L : Space → ℝ} {A B : Space →L[ℝ] ℝ} {p w : Space}
    (hu : HasFDerivAt u A p) (hL : HasFDerivAt L B p) (hu0 : u p = 0) (hL0 : L p = 0)
    (h : ∀ᶠ q in 𝓝 p, L q < 0 → u q < 0) (hw : 0 < A w) : 0 ≤ B w := by
  by_contra! hB
  have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hu' := hu.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hL' := hL.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have key : ∀ {f : ℝ → ℝ} {a : ℝ}, HasDerivAt f a 0 → f 0 = 0 → 0 < a →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
    intro f a hf hf0 ha
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (eventually_gt_nhds ha)
    filter_upwards [nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne') h1, self_mem_nhdsWithin]
      with t ht (ht0 : 0 < t)
    rw [slope_def_field, hf0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).1 ht
  have h1 := key hu' (by simp [hu0]) hw
  have h2 := key hL'.neg (by simp [hL0]) (neg_pos.2 hB)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), L (p + t • w) < 0 → u (p + t • w) < 0 :=
    ((hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using h))
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and h3)).exists
  exact (ht3 (by simpa using ht2)).not_gt ht1

variable {M : ClosedOrientedManifold 3}

/-- A function with regular zero level whose negative side is given in a chart by another such
function can be changed, without moving the negative side, so that it equals the other function on
a given ball of the chart. -/
private theorem exists_eq_in_chart {u : M.carrier → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hreg : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    {e : OpenPartialHomeomorph M.carrier Space} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    (het : e.target = univ) {L : Space → ℝ} (hL : ContDiff ℝ ∞ L)
    (hLreg : ∀ p, L p = 0 → fderiv ℝ L p ≠ 0) (hsame : ∀ x ∈ e.source, u x < 0 ↔ L (e x) < 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ v : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧
      (∀ x, v x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x ≠ 0) ∧ (∀ x, v x < 0 ↔ u x < 0) ∧
      ∀ x ∈ e.source, ‖e x‖ ≤ R → v x = L (e x) := by
  classical
  have hside : Chartwise.IsCompactSide u :=
    ⟨hu, hreg, (isClosed_le continuous_const hu.continuous).isCompact⟩
  have hzero : ∀ x ∈ e.source, (u x = 0 ↔ L (e x) = 0) := fun x hx => by
    have h1 := mem_closure_iff_nonpos he hL hLreg (U := {x | u x < 0}) hsame hx
    have h2 : x ∈ closure {x | u x < 0} ↔ u x ≤ 0 :=
      ⟨fun h => closure_lt_subset_le hu.continuous continuous_const h, fun h =>
        h.lt_or_eq.elim (fun h => subset_closure h) fun h => hside.zero_mem_closure_neg h⟩
    have h3 := h2.symm.trans h1
    have h4 := hsame x hx
    constructor <;> intro h <;> apply le_antisymm
    · exact h3.1 h.le
    · exact not_lt.1 fun h' => (h4.2 h').ne h
    · exact h3.2 h.le
    · exact not_lt.1 fun h' => (h4.1 h').ne h
  let b : ContDiffBump (0 : Space) := ⟨R, R + 1, hR, by linarith⟩
  have hb0 : ∀ p ∉ closedBall (0 : Space) (R + 1), b p = 0 := fun p hp =>
    b.zero_of_le_dist (not_le.1 hp).le
  have hext : ∀ {X : Space → ℝ}, ContDiff ℝ ∞ X →
      (∀ p ∉ closedBall (0 : Space) (R + 1), X p = 0) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (e.source.indicator fun x => X (e x)) := fun {X} hX hX0 =>
    (contMDiff_indicator_chart he (X := fun q => X q.2) (hX.comp contDiff_snd).contDiffOn
      (isCompact_closedBall 0 (R + 1)) (het ▸ subset_univ _) fun _ p _ hp => hX0 p hp).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  set v : M.carrier → ℝ := fun x => (1 - e.source.indicator (fun x => b (e x)) x) * u x +
    e.source.indicator (fun x => b (e x) * L (e x)) x with hv
  have hvs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v :=
    ((contMDiff_const.sub (hext b.contDiff hb0)).mul hu).add
      (hext (b.contDiff.mul hL) fun p hp => by rw [hb0 p hp, zero_mul])
  have hin : ∀ x ∈ e.source, v x = (1 - b (e x)) * u x + b (e x) * L (e x) := fun x hx => by
    simp only [hv, indicator_of_mem hx]
  have hout : ∀ x ∉ e.source, v x = u x := fun x hx => by
    simp only [hv, indicator_of_notMem hx, sub_zero, one_mul, add_zero]
  have hsign : ∀ x, v x < 0 ↔ u x < 0 := fun x => by
    by_cases hx : x ∈ e.source
    · rw [hin x hx]
      have h1 := b.nonneg (x := e x)
      have h2 := b.le_one (x := e x)
      have h3 := hsame x hx
      have h4 := hzero x hx
      rcases lt_trichotomy (u x) 0 with h | h | h
      · refine iff_of_true (lt_of_le_of_lt ?_ (max_lt h (h3.1 h))) h
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left (u x) (L (e x))) (sub_nonneg.2 h2),
          mul_le_mul_of_nonneg_left (le_max_right (u x) (L (e x))) h1]
      · simp [h, h4.1 h]
      · have h5 : 0 < L (e x) := lt_of_le_of_ne (not_lt.1 fun h' => (h3.2 h').not_gt h)
          fun h' => h.ne' (h4.2 h'.symm)
        refine iff_of_false (not_lt.2 (add_nonneg ?_ ?_)) h.not_gt
        exacts [mul_nonneg (sub_nonneg.2 h2) h.le, mul_nonneg h1 h5.le]
    · rw [hout x hx]
  refine ⟨v, hvs, fun x hx => ?_, hsign, fun x hx hxR => ?_⟩
  · by_cases hxe : x ∈ e.source
    · have hxt := e.map_source hxe
      have hu0 : u x = 0 := by
        by_contra hne
        have hu1 : 0 < u x := lt_of_le_of_ne (not_lt.1 fun h => ((hsign x).2 h).ne hx) (Ne.symm hne)
        have hL1 : 0 < L (e x) := lt_of_le_of_ne
          (not_lt.1 fun h' => ((hsame x hxe).2 h').not_gt hu1)
          fun h' => hne ((hzero x hxe).2 h'.symm)
        rw [hin x hxe] at hx
        have h1 := b.nonneg (x := e x)
        have h2 := b.le_one (x := e x)
        nlinarith [mul_le_mul_of_nonneg_left (min_le_left (u x) (L (e x))) (sub_nonneg.2 h2),
          mul_le_mul_of_nonneg_left (min_le_right (u x) (L (e x))) h1, lt_min hu1 hL1]
      have hL0 := (hzero x hxe).1 hu0
      have hes : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm (e x) :=
        (contMDiffAt_symm_of_mem_maximalAtlas he hxt).mdifferentiableAt (by simp)
      have hee : MDifferentiableAt (𝓡 3) (𝓡 3) e x :=
        (contMDiffAt_of_mem_maximalAtlas he hxe).mdifferentiableAt (by simp)
      -- the function in the chart
      have hU : DifferentiableAt ℝ (fun p => u (e.symm p)) (e x) := by
        refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (e x) ?_ hes)
        exact hu.mdifferentiableAt (by simp)
      set A := fderiv ℝ (fun p => u (e.symm p)) (e x)
      set B := fderiv ℝ L (e x)
      have hA : A ≠ 0 := fun h0 => by
        have h1 := hU.hasFDerivAt.hasMFDerivAt.comp x hee.hasMFDerivAt
        have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) u x _ := h1.congr_of_eventuallyEq (by
          filter_upwards [e.open_source.mem_nhds hxe] with y hy
          simp [e.left_inv hy])
        refine hreg x hu0 (h2.mfderiv.trans (ContinuousLinearMap.ext fun w => ?_))
        exact DFunLike.congr_fun h0 (mfderiv (𝓡 3) (𝓡 3) e x w)
      have hvd : HasFDerivAt (fun p => v (e.symm p)) ((1 - b (e x)) • A + b (e x) • B) (e x) := by
        have hbd : HasFDerivAt b (fderiv ℝ b (e x)) (e x) :=
          ((b.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
        have h1 := ((hbd.const_sub 1).mul hU.hasFDerivAt).add
          (hbd.mul (hL.differentiable (by simp) _).hasFDerivAt)
        refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        · rw [e.left_inv hxe, hu0, hL0]
          simp [A, B]
        · have hp : p ∈ e.target := het ▸ mem_univ p
          show v (e.symm p) = (1 - b p) * u (e.symm p) + b p * L p
          rw [hin _ (e.map_target hp), e.right_inv hp]
      intro h0
      have h1 : (1 - b (e x)) • A + b (e x) • B = 0 := by
        have h2 := (hvs.mdifferentiableAt (x := e.symm (e x)) (by simp)).hasMFDerivAt.comp (e x)
          hes.hasMFDerivAt
        have h3 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v (e.symm (e x)) = 0 := by
          rw [e.left_inv hxe]
          exact h0
        exact (hvd.unique h2.hasFDerivAt).trans (ContinuousLinearMap.ext fun w =>
          DFunLike.congr_fun h3 (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w))
      rcases (b.le_one (x := e x)).lt_or_eq with hb | hb
      · obtain ⟨w, hw⟩ : ∃ w, 0 < A w := by
          obtain ⟨w, hw⟩ : ∃ w, A w ≠ 0 := by
            by_contra! h
            exact hA (ContinuousLinearMap.ext h)
          rcases hw.lt_or_gt with h | h
          · exact ⟨-w, by simpa using h⟩
          · exact ⟨w, h⟩
        have hB := nonneg_of_pos hU.hasFDerivAt (hL.differentiable (by simp) _).hasFDerivAt
          (by rw [e.left_inv hxe, hu0]) hL0 (Eventually.of_forall fun q hq => by
            have hqt : q ∈ e.target := het ▸ mem_univ q
            exact (hsame _ (e.map_target hqt)).2 (by rwa [e.right_inv hqt])) hw
        have h3 := DFunLike.congr_fun h1 w
        have h4 : (1 - b (e x)) * A w + b (e x) * B w = 0 := h3
        nlinarith [mul_pos (sub_pos.2 hb) hw, mul_nonneg (b.nonneg (x := e x)) hB]
      · rw [hb, sub_self, zero_smul, zero_add, one_smul] at h1
        exact hLreg _ hL0 h1
    · have hK : IsClosed (e.symm '' closedBall (0 : Space) (R + 1)) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (e.continuousOn_symm.mono (het ▸ subset_univ _))).isClosed
      have hxK : x ∉ e.symm '' closedBall (0 : Space) (R + 1) := by
        rintro ⟨p, -, rfl⟩
        exact hxe (e.map_target (het ▸ mem_univ p))
      have hev : v =ᶠ[𝓝 x] u := by
        filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
        by_cases hye : y ∈ e.source
        · rw [hin y hye, hb0 _ fun h => hy ⟨e y, h, e.left_inv hye⟩]
          ring
        · exact hout y hye
      rw [hev.mfderiv_eq]
      exact hreg x (hout x hxe ▸ hx)
  · rw [hin x hx, b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hxR)]
    ring

/-- A bend of the negative side of a function with regular zero level, in a chart onto the whole
space, is a stabilisation of this side. -/
private theorem isStabilisationSet_of_chart {u : M.carrier → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hreg : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    {e : OpenPartialHomeomorph M.carrier Space} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    (het : e.target = univ) {U V : Set M.carrier} (hU : {x | u x < 0} = U)
    (hin : ∀ x ∈ e.source, (x ∈ U ↔ flat 1 (-1) (e x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (e x) < 0))
    (hout : ∀ x ∉ e.source, (x ∈ V ↔ x ∈ U)) : IsStabilisationSet U V := by
  classical
  have hUx : ∀ x, x ∈ U ↔ u x < 0 := fun x => hU ▸ Iff.rfl
  obtain ⟨v, hv, hvreg, hvu, hve⟩ := exists_eq_in_chart hu hreg he het (contDiff_flat 1 (-1))
    (fun p _ => fderiv_flat_ne_zero p) (fun x hx => (hUx x).symm.trans (hin x hx).1)
    (R := 200) (by norm_num)
  -- the chart over a ball
  set χ := e.restrOpen (e.source ∩ e ⁻¹' ball 0 200) (e.isOpen_inter_preimage isOpen_ball)
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier := χ.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
  have hχs : ∀ x ∈ χ.source, x ∈ e.source ∧ ‖e x‖ < 200 := fun x hx =>
    ⟨hx.1, mem_ball_zero_iff.1 hx.2.2⟩
  have hχball : closedBall 0 128 ⊆ χ.target := fun y hy => by
    have hy₀ : y ∈ e.target := het ▸ mem_univ y
    refine ⟨hy₀, e.map_target hy₀, ?_⟩
    rw [mem_preimage, e.right_inv hy₀]
    exact closedBall_subset_ball (by norm_num) hy
  have h46 : closedBall (0 : Space) 46 ⊆ χ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hχball
  -- the birth
  set D : M.carrier → ℝ := χ.source.indicator fun x =>
    height 1 (-1) 0 (χ x) - flat 1 (-1) (χ x)
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D :=
    (contMDiff_indicator_chart hχ (X := fun q => height 1 (-1) 0 q.2 - flat 1 (-1) q.2)
      (((contDiff_height 1 (-1) 0).sub (contDiff_flat 1 (-1))).comp contDiff_snd).contDiffOn
      (isCompact_closedBall _ _) h46 fun _ z _ hz => by
        rw [mem_closedBall_zero_iff, not_le] at hz
        simp [height_zero_eq_flat 1 (-1) (show 2048 ≤ ‖z‖ ^ 2 by nlinarith)]).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hbirth : IsBirth v (fun x => v x + D x) 1 (-1) 1 0 χ :=
    { sq := by norm_num
      sq' := by norm_num
      scale_pos := one_pos
      mem_atlas := hχ
      closedBall_subset := hχball
      eq_flat := fun x hx => by
        rw [hve x (hχs x hx).1 (hχs x hx).2.le, one_mul, add_zero]
        rfl
      eq_height := fun x hx => by
        rw [hve x (hχs x hx).1 (hχs x hx).2.le, one_mul, add_zero]
        simp only [D, indicator_of_mem hx]
        exact add_sub_cancel _ _
      eq_outside := fun x hx => by simp [D, indicator_of_notMem hx] }
  have hstab := hbirth.isStabilisationSet (h := v) (k := fun x => v x + D x) (by norm_num)
    (fun x _ => (sub_zero _).symm) (hv.add hD) (fun x => by ring) (fun x hx hcrit => ?_)
  · have hvU : {x | v x < 0} = U := ext fun x => (hvu x).trans (hUx x).symm
    have hkV : {x | v x + D x < 0} = V := by
      ext x
      rw [mem_ofPred_eq]
      by_cases hx : x ∈ χ.source
      · rw [hbirth.eq_height x hx, one_mul, add_zero]
        exact (hin x (hχs x hx).1).2.symm
      · simp only [D, indicator_of_notMem hx, add_zero]
        rw [hvu, ← hUx]
        refine (mem_iff_of_notMem_core hin hout fun hxs => ?_).symm
        by_contra! hlt
        exact hx ⟨hxs, hxs, mem_ball_zero_iff.2 (by linarith)⟩
    rwa [hvU, hkV] at hstab
  · by_cases hxs : x ∈ χ.source
    · have hxt := χ.map_source hxs
      have h0 : height 1 (-1) 0 (χ x) = 0 := by
        have := hbirth.eq_height x hxs
        simp only [one_mul, add_zero] at this
        exact this.symm.trans hx
      have hes : MDifferentiableAt (𝓡 3) (𝓡 3) χ.symm (χ x) :=
        (contMDiffAt_symm_of_mem_maximalAtlas hχ hxt).mdifferentiableAt (by simp)
      have h2 := ((hv.add hD).mdifferentiableAt (x := χ.symm (χ x)) (by simp)).hasMFDerivAt.comp
        (χ x) hes.hasMFDerivAt
      have h3 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (v + D) (χ.symm (χ x)) = 0 := by
        rw [χ.left_inv hxs]
        exact hcrit.2
      have h4 : HasFDerivAt (fun p => v (χ.symm p) + D (χ.symm p))
          (fderiv ℝ (height 1 (-1) 0) (χ x)) (χ x) :=
        (((contDiff_height 1 (-1) 0).differentiable (by simp)) _).hasFDerivAt.congr_of_eventuallyEq
          (by
            filter_upwards [χ.open_target.mem_nhds hxt] with p hp
            have := hbirth.eq_height _ (χ.map_target hp)
            rwa [χ.right_inv hp, one_mul, add_zero] at this)
      exact fderiv_height_ne_zero h0 ((h4.unique h2.hasFDerivAt).trans
        (ContinuousLinearMap.ext fun w =>
          DFunLike.congr_fun h3 (mfderiv (𝓡 3) (𝓡 3) χ.symm (χ x) w)))
    · have hK : IsClosed (χ.symm '' closedBall (0 : Space) 46) :=
        ((isCompact_closedBall _ _).image_of_continuousOn (χ.continuousOn_symm.mono h46)).isClosed
      have hxK : x ∉ χ.symm '' closedBall (0 : Space) 46 := by
        rintro ⟨p, hp, rfl⟩
        exact hxs (χ.map_target (h46 hp))
      have hev : (fun x => v x + D x) =ᶠ[𝓝 x] v := by
        filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
        exact hbirth.eq_of_notMem fun h => hy ⟨χ y, ball_subset_closedBall h.2, χ.left_inv h.1⟩
      exact hvreg x (hev.eq_of_nhds ▸ hx) (hev.mfderiv_eq.symm.trans hcrit.2)

/-- **Stabilisations are stabilisation sets up to isotopy.** Let `(H₁, H₂)` be a smooth Heegaard
splitting of a closed connected oriented three-manifold and `(K₁, K₂)` one of its stabilisations in
the sense of `Manifold3.IsStabilisation`. Then there is a set `V` which stabilises the interior of
`H₁` in the sense of `Canon.IsStabilisationSet`, with a birth in a smooth chart, and an ambient
isotopy carries the closure of `V` to `K₁`. -/
theorem exists_isStabilisationSet [ConnectedSpace M.carrier] {g : ℕ} {H₁ H₂ K₁ K₂ : Set M.carrier}
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (hs : IsStabilisation H₁ H₂ K₁ K₂) :
    ∃ V, IsStabilisationSet (interior H₁) V ∧ IsBend (interior H₁) V ∧
      Skein.AmbientIsotopic (𝓡 3) (closure V) K₁ := by
  obtain ⟨φ, μ, hμ, hanti, hμ0, hμz, hφ, hinj, hφ₁, hφ₂, hK₁, hK₂⟩ := hs
  obtain ⟨N, hNg, hcl, hcompl⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting h
  obtain ⟨f, -, ⟨X, u, hsplit, hlow⟩, -⟩ := N.middle.exists_isMorseFunction_isSplittingSet
  set U := N.middle.lowSide
  have hint : interior H₁ = U := by rw [← hcl]; exact (isFlatSide_lowSide N).interior_closure
  obtain ⟨e₀, he₀, he₀t, he₀s, he₀φ⟩ := exists_chart_of_isLocalDiffeomorph hφ hinj
  set e := e₀.transHomeomorph modelCoord.symm
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff he₀ _ contDiff_modelCoord_symm
      contDiff_modelCoord
  have het : e.target = univ := by simp [e, he₀t]
  have hes : e.source = range φ := by simp [e, he₀s]
  have hsymm : ∀ p, e.symm p = φ (modelCoord p) := fun p => by simp [e, he₀φ]
  have hleft : ∀ x ∈ e.source, φ (modelCoord (e x)) = x := fun x hx => by
    rw [← hsymm, e.left_inv hx]
  have hU : ∀ x ∈ e.source, (x ∈ U ↔ flat 1 (-1) (e x) < 0) := fun x hx => by
    have h2 := Set.ext_iff.1 hφ₂ (modelCoord (e x))
    rw [mem_preimage, ← hcompl, mem_compl_iff, hleft x hx, mem_ofPred_eq,
      (modelCoord_apply (e x)).2.2] at h2
    rw [← not_iff_not, h2, not_lt]
    exact mul_nonneg_iff_of_pos_left scale_pos
  set V : Set M.carrier :=
    {x | (x ∈ e.source ∧ height 1 (-1) 0 (e x) < 0) ∨ (x ∉ e.source ∧ x ∈ U)}
  have hin : ∀ x ∈ e.source, (x ∈ U ↔ flat 1 (-1) (e x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (e x) < 0) := fun x hx => ⟨hU x hx, by simp [V, hx]⟩
  have hout : ∀ x ∉ e.source, (x ∈ V ↔ x ∈ U) := fun x hx => by simp [V, hx]
  have hset : IsStabilisationSet U V := isStabilisationSet_of_chart hsplit.cut.contMDiff
    (fun x hx h0 => (hsplit.cut.pos x hx).ne' (congrArg (fun L => L (X x)) h0)) he het hlow hin hout
  obtain ⟨F, ψ, χ, -, hF, hψ, hχ, hψ0, hχψ, hψχ, hψf, hsign⟩ :=
    exists_isotopy_height_stabilisationModel ⟨hμ, hanti, hμ0, hμz⟩
  obtain ⟨k, hkiso, hk, -, hk'⟩ := exists_chartIsotopy he (r := 60) (het ▸ subset_univ _) hψ hχ hψ0
    hχψ hψχ hψf
  have hcore : IsClosed (e.symm '' closedBall (0 : Space) 128) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (het ▸ subset_univ _))).isClosed
  have hsame : ∀ x ∉ e.source, (x ∈ closure V ↔ x ∈ closure U) := fun x hx => by
    have hxc : x ∉ e.symm '' closedBall (0 : Space) 128 := by
      rintro ⟨p, -, rfl⟩
      exact hx (e.map_target (het ▸ mem_univ p))
    have hagree : ∀ y ∉ e.symm '' closedBall (0 : Space) 128, (y ∈ V ↔ y ∈ U) := fun y hy =>
      mem_iff_of_notMem_core hin hout fun hys => by
        by_contra! hlt
        exact hy ⟨e y, mem_closedBall_zero_iff.2 (by linarith), e.left_inv hys⟩
    simp only [mem_closure_iff_frequently]
    exact frequently_congr ((hcore.isOpen_compl.eventually_mem hxc).mono hagree)
  have hchart : ∀ x ∈ e.source, (x ∈ closure V ↔ height 1 (-1) 0 (e x) ≤ 0) := fun x hx =>
    mem_closure_iff_nonpos he (contDiff_height 1 (-1) 0) (fun p hp => fderiv_height_ne_zero hp)
      (fun y hy => (hin y hy).2) hx
  have hmem : ∀ x, k x ∈ K₁ ↔ x ∈ closure V := fun x => by
    by_cases hx : x ∈ e.source
    · rw [hk x hx, hsymm, hK₁, hchart x hx]
      have hsgn := hsign (e x)
      have hle : F (modelCoord (ψ 1 (e x))) ≤ 0 ↔ height 1 (-1) 0 (e x) ≤ 0 := by
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
        exact or_congr hsgn.1 hsgn.2
      rw [← hle, hF, mem_union, hinj.mem_set_image, ← mem_preimage, hφ₁]
      exact ⟨fun h => h.elim (fun h => .inl h) id, .inr⟩
    · rw [hk' x hx, hK₁, hsame x hx, hcl, mem_union,
        or_iff_left fun hxi => hx (hes ▸ image_subset_range _ _ hxi)]
  have himage : k '' closure V = K₁ := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hmem x).2 hx, fun hy =>
      ⟨k.symm y, (hmem _).1 (by rwa [k.apply_symm_apply]), k.apply_symm_apply y⟩⟩
  exact ⟨V, hint ▸ hset, hint ▸ ⟨e, he, het ▸ subset_univ _, hin, hout⟩,
    himage ▸ hkiso (closure V)⟩

/-- **The two notions agree up to isotopy.** A set is isotopic to the first piece of a stabilisation
of a smooth Heegaard splitting `(H₁, H₂)` exactly if it is isotopic to the closure of a set which
stabilises the interior of `H₁` in the sense of `Canon.IsStabilisationSet` and which comes from it
by a birth in a smooth chart. -/
theorem exists_isStabilisation_iff [ConnectedSpace M.carrier] {g : ℕ} {H₁ H₂ : Set M.carrier}
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (K : Set M.carrier) :
    (∃ K₁ K₂, IsStabilisation H₁ H₂ K₁ K₂ ∧ Skein.AmbientIsotopic (𝓡 3) K₁ K) ↔
      ∃ V, IsStabilisationSet (interior H₁) V ∧ IsBend (interior H₁) V ∧
        Skein.AmbientIsotopic (𝓡 3) (closure V) K := by
  constructor
  · rintro ⟨K₁, K₂, hs, hK⟩
    obtain ⟨V, hV, hb, hVK⟩ := exists_isStabilisationSet h hs
    exact ⟨V, hV, hb, hVK.trans hK⟩
  · rintro ⟨V, -, hb, hVK⟩
    obtain ⟨N, -, rfl, rfl⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting h
    rw [(isFlatSide_lowSide N).interior_closure] at hb
    obtain ⟨k, K₁, K₂, hk, hs, rfl, -⟩ :=
      exists_isStabilisation_of_isBend (isFlatSide_lowSide N) hb
    exact ⟨_, K₂, hs, (hk _).symm.trans hVK⟩

/-- **Stabilisation sets have another shape.** A set that stabilises `U` in the sense of
`Canon.IsStabilisationSet` misses a part of `U`, while the first piece of a stabilisation in the
sense of `Manifold3.IsStabilisation` contains the old one. So the two notions never hold for the
same pair of sets, and they can only be compared up to isotopy. -/
theorem not_isStabilisation {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [T2Space P] {U V : Set P}
    (h : IsStabilisationSet U V) (H₂ K₂ : Set P) :
    ¬ IsStabilisation (closure U) H₂ (closure V) K₂ := by
  rintro ⟨φ, χ, -, -, -, -, -, -, -, -, hK, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ψ, s, s', -, -, -, hball, hin, -⟩ := h
  have hn : ‖axisPoint (-1)‖ ^ 2 = 1 := by
    simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have ht : axisPoint (-1) ∈ ψ.target :=
    hball (mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (axisPoint (-1))]))
  have hx := ψ.map_target ht
  have hflat : flat s s' (axisPoint (-1)) < 0 := by
    simp [flat, axisPoint]
    norm_num
  have hheight : 0 < height s s' 0 (axisPoint (-1)) := by
    simp only [height, coeff, cutoff_eq_one (show ‖axisPoint (-1)‖ ^ 2 ≤ 1024 by rw [hn]; norm_num)]
    simp [axisPoint]
    norm_num
  have hxV : ψ.symm (axisPoint (-1)) ∈ closure V :=
    hK.symm.subset (Or.inl (subset_closure ((hin _ hx).1.2 (by rwa [ψ.right_inv ht]))))
  refine (mem_closure_iff_frequently.1 hxV) ?_
  have hc : ContinuousAt (fun y => height s s' 0 (ψ y)) (ψ.symm (axisPoint (-1))) :=
    (contDiff_height s s' 0).continuous.continuousAt.comp (ψ.continuousAt hx)
  have hpos : 0 < height s s' 0 (ψ (ψ.symm (axisPoint (-1)))) := by rwa [ψ.right_inv ht]
  filter_upwards [ψ.open_source.mem_nhds hx, hc.eventually (eventually_gt_nhds hpos)]
    with y hy hy0 hyV
  exact ((hin y hy).2.1 hyV).not_gt hy0

end Published2.Links.Heegaard

/-
The two ends of a neck are stretched onto the neck without its middle disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckLines

/-!
# The neck without its middle disc

Before a handle is attached its neck is cut into two ends.  Each end is stretched along the lines
`neckLine` until it meets the middle disc and the wall of the neck.  In the coordinates `neckCoord`
only the third one, the height, changes: it is multiplied by a factor which is zero on the boundary
of the end near the disc and one deep in the end and far from the disc.

## Main definitions

* `squeezeFactor`, `squeezeHeight`: the factor, and the changed height.
* `halfSqueeze`: the stretching of the upper end.

## Main results

* `image_halfSqueeze`: the upper end is stretched onto the open half of the neck.
* `exists_neckSqueeze`: both ends are stretched onto the neck without its middle disc, by a local
  diffeomorphism which keeps the lines and which meets the disc regularly.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {p q : EuclideanSpace ℝ (Fin 3)} {s : ℝ}

/-- The factor by which the height is changed. -/
def squeezeFactor (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - Real.smoothTransition (5 - 8 * q 2) * (1 - Real.smoothTransition (-neckCut q / s))

/-- The height after the change. -/
def squeezeHeight (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := neckHeight q * squeezeFactor s q

/-- The factor is smooth. -/
theorem contDiff_squeezeFactor : ContDiff ℝ ∞ (squeezeFactor s) := by
  have h := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have := contDiff_neckCut
  unfold squeezeFactor
  fun_prop

/-- The changed height is smooth. -/
theorem contDiff_squeezeHeight : ContDiff ℝ ∞ (squeezeHeight s) :=
  contDiff_neckHeight.mul contDiff_squeezeFactor

/-- The factor lies between zero and one. -/
theorem squeezeFactor_mem_Icc : squeezeFactor s q ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg (5 - 8 * q 2)
  have h2 := Real.smoothTransition.le_one (5 - 8 * q 2)
  have h3 := Real.smoothTransition.nonneg (-neckCut q / s)
  have h4 := Real.smoothTransition.le_one (-neckCut q / s)
  constructor <;> rw [squeezeFactor] <;> nlinarith

/-- Inside the end of the neck the factor is positive. -/
theorem squeezeFactor_pos (hs : 0 < s) (hq : neckCut q < 0) : 0 < squeezeFactor s q := by
  have h1 := Real.smoothTransition.nonneg (5 - 8 * q 2)
  have h2 := Real.smoothTransition.le_one (5 - 8 * q 2)
  have h3 := Real.smoothTransition.pos_of_pos (div_pos (neg_pos.2 hq) hs)
  have h4 := Real.smoothTransition.le_one (-neckCut q / s)
  rw [squeezeFactor]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4)]

/-- Deep in the end, and far from the disc, the height is not changed. -/
theorem squeezeHeight_eq (hs : 0 < s) (hq : neckCut q ≤ -s ∨ 5 / 8 ≤ q 2) :
    squeezeHeight s q = neckHeight q := by
  have h : squeezeFactor s q = 1 := by
    rcases hq with hq | hq
    · rw [squeezeFactor, Real.smoothTransition.one_of_one_le ((one_le_div hs).2 (by linarith)),
        sub_self, mul_zero, sub_zero]
    · rw [squeezeFactor, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]
  rw [squeezeHeight, h, mul_one]

/-- On the boundary of the end the changed height is zero. -/
theorem squeezeHeight_eq_zero (h0 : 0 < q 2) (hq : neckCut q = 0) : squeezeHeight s q = 0 := by
  rcases le_or_gt (1 / 2) (q 2) with h | h
  · rw [squeezeHeight, neckHeight, ← neckCut_eq_neck (by rwa [abs_of_pos h0]), hq, mul_zero,
      neg_zero, zero_mul]
  · rw [squeezeHeight, squeezeFactor, Real.smoothTransition.one_of_one_le (by linarith), hq,
      neg_zero, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl]
    ring

/-- On the half of the neck the height is not negative. -/
theorem neckHeight_nonneg (h0 : 0 ≤ q 2) (hq : neck q ≤ 0) : 0 ≤ neckHeight q := by
  rw [neckHeight]
  nlinarith

/-- The changed height lies between zero and the height. -/
theorem squeezeHeight_mem_Icc (h0 : 0 ≤ q 2) (hq : neck q ≤ 0) :
    squeezeHeight s q ∈ Icc 0 (neckHeight q) := by
  obtain ⟨h1, h2⟩ := squeezeFactor_mem_Icc (s := s) (q := q)
  have h3 := neckHeight_nonneg h0 hq
  exact ⟨mul_nonneg h3 h1, mul_le_of_le_one_right h3 h2⟩

/-- The changed height increases along the lines. -/
theorem fderiv_squeezeHeight_pos (hs : 0 < s) (h0 : 0 < q 2) (h1 : q 2 ≤ 1) (hq : neckCut q < 0) :
    0 < fderiv ℝ (squeezeHeight s) q (neckLine 1 q) := by
  have hn := (neck_le_neckCut q).trans_lt hq
  have hV := neckLine_two_pos h0.le h1 hn
  have hu := neckHeight_nonneg h0.le hn.le
  have h := hasFDerivAt_coord q 2
  have hS := Real.smoothTransition.monotone
  have ha := (h.const_mul 8).const_sub 5
  have hb : HasFDerivAt (fun q => -neckCut q / s) (s⁻¹ • -fderiv ℝ neckCut q) q := by
    simp only [div_eq_mul_inv]
    exact (contDiff_neckCut.differentiable (by simp) q).hasFDerivAt.neg.mul_const s⁻¹
  have hz : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => Real.smoothTransition (5 - 8 * q 2)) q
      (neckLine 1 q) ≤ 0 := by
    rw [fderiv_smoothTransition_comp ha.differentiableAt, ha.fderiv]
    exact mul_nonpos_of_nonneg_of_nonpos hS.deriv_nonneg (by simpa using hV.le)
  have hμ : 0 ≤ fderiv ℝ (fun q => Real.smoothTransition (-neckCut q / s)) q (neckLine 1 q) := by
    rw [fderiv_smoothTransition_comp hb.differentiableAt, hb.fderiv]
    refine mul_nonneg hS.deriv_nonneg ?_
    have := fderiv_neckCut_neckLine_neg h0 h1 hV
    have : 0 ≤ s⁻¹ * -fderiv ℝ neckCut q (neckLine 1 q) := by
      have h := neg_pos.2 this
      positivity
    simpa using this
  have hd {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : DifferentiableAt ℝ g q) :
      DifferentiableAt ℝ (fun q => Real.smoothTransition (g q)) q :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp q hg
  have hm := ((hd ha.differentiableAt).hasFDerivAt.mul
    ((hd hb.differentiableAt).hasFDerivAt.const_sub 1)).const_sub 1
  have hh : fderiv ℝ (squeezeHeight s) q (neckLine 1 q) = _ := congrArg (fun L => L (neckLine 1 q))
    ((contDiff_neckHeight.differentiable (by simp) q).hasFDerivAt.mul hm).fderiv
  rw [hh]
  have h2 := squeezeFactor_pos hs hq
  have h3 := fderiv_neckHeight_neckLine_pos h0.le h1 hV hn
  have h4 := Real.smoothTransition.nonneg (5 - 8 * q 2)
  have h5 := sub_nonneg.2 (Real.smoothTransition.le_one (-neckCut q / s))
  rw [squeezeFactor] at h2
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg, Pi.add_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul]
  refine add_pos_of_nonneg_of_pos (mul_nonneg hu ?_) (mul_pos h2 h3)
  linarith [mul_nonneg h4 hμ, mul_nonneg h5 (neg_nonneg.2 hz)]

/-- On one line the factor is monotone. -/
theorem squeezeFactor_le (hs : 0 < s) (hp : p ∈ halfNeck) (h2 : p 2 ≤ q 2)
    (h : q 0 ^ 2 + q 1 ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2) : squeezeFactor s p ≤ squeezeFactor s q := by
  have h1 := pow_le_pow_left₀ hp.1 h2 2
  have hc : neckCut q ≤ neckCut p := by
    have h3 := Real.smoothTransition.monotone (by linarith : 2 - 8 * q 2 ^ 2 ≤ 2 - 8 * p 2 ^ 2)
    rw [neckCut, neckCut, neck, neck]
    linarith
  have h3 := Real.smoothTransition.monotone (by linarith : 5 - 8 * q 2 ≤ 5 - 8 * p 2)
  have h4 := Real.smoothTransition.monotone (div_le_div_of_nonneg_right (neg_le_neg hc) hs.le)
  have h5 := Real.smoothTransition.nonneg (5 - 8 * q 2)
  have h6 := Real.smoothTransition.le_one (-neckCut p / s)
  rw [squeezeFactor, squeezeFactor]
  nlinarith

/-- On the ends of the neck the coordinates are injective with the new height. -/
theorem injOn_neckCoord_squeezeHeight (hs : 0 < s) :
    InjOn (neckCoord (squeezeHeight s)) {q | 0 < q 2 ∧ q 2 ≤ 1 ∧ neckCut q < 0} := by
  have key {p q : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 2 ∧ p 2 ≤ 1 ∧ neckCut p < 0)
      (hq : 0 < q 2 ∧ q 2 ≤ 1 ∧ neckCut q < 0)
      (h : neckCoord (squeezeHeight s) p = neckCoord (squeezeHeight s) q)
      (hle : neckHeight p ≤ neckHeight q) : p = q := by
    have hp' : p ∈ halfNeck := ⟨hp.1.le, hp.2.1, ((neck_le_neckCut p).trans_lt hp.2.2).le⟩
    have hq' : q ∈ halfNeck := ⟨hq.1.le, hq.2.1, ((neck_le_neckCut q).trans_lt hq.2.2).le⟩
    have hi (i : Fin 3) := congrFun (congrArg WithLp.ofLp h) i
    have h0 : p 0 * neckFactor p = q 0 * neckFactor q := hi 0
    have h1 : p 1 * neckFactor p = q 1 * neckFactor q := hi 1
    have h2 : neckHeight p * squeezeFactor s p = neckHeight q * squeezeFactor s q := hi 2
    obtain ⟨h3, h4⟩ := le_and_le_of_neckHeight_le hq' hp' h0 h1 hle
    have h5 := squeezeFactor_le hs hp' h3 h4
    have h6 := squeezeFactor_pos hs hp.2.2
    have h7 := neckHeight_nonneg hq'.1 hq'.2.2
    have h8 : neckHeight p = neckHeight q := hle.antisymm (by
      by_contra! h8
      nlinarith [mul_pos (sub_pos.2 h8) h6, mul_nonneg h7 (sub_nonneg.2 h5)])
    refine injOn_neckCoord hp' hq' ?_
    ext i
    fin_cases i
    exacts [h0, h1, h8]
  intro p hp q hq h
  rcases le_total (neckHeight p) (neckHeight q) with hle | hle
  · exact key hp hq h hle
  · exact (key hq hp h.symm hle).symm

/-- The upper end of the neck is stretched along the lines to the disc and to the wall. -/
def halfSqueeze (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if q 2 < 5 / 8 then
    Function.invFunOn (neckCoord neckHeight) halfNeck (neckCoord (squeezeHeight s) q)
  else q

/-- Far from the disc nothing moves. -/
theorem halfSqueeze_of_le (hq : 5 / 8 ≤ q 2) : halfSqueeze s q = q := if_neg hq.not_gt

/-- The stretched end in the coordinates of the neck. -/
theorem neckCoord_halfSqueeze (hs : 0 < s) (h0 : 0 < q 2) (h1 : q 2 < 1) (hq : neckCut q ≤ 0) :
    halfSqueeze s q ∈ halfNeck ∧
      neckCoord neckHeight (halfSqueeze s q) = neckCoord (squeezeHeight s) q := by
  have hq' : q ∈ halfNeck := ⟨h0.le, h1.le, (neck_le_neckCut q).trans hq⟩
  rcases lt_or_ge (q 2) (5 / 8) with h | h
  · have h2 : ∃ p ∈ halfNeck, neckCoord neckHeight p = neckCoord (squeezeHeight s) q :=
      exists_neckHeight_eq hq' h1 (squeezeHeight_mem_Icc h0.le hq'.2.2)
    rw [halfSqueeze, if_pos h]
    exact ⟨Function.invFunOn_mem h2, Function.invFunOn_eq h2⟩
  · rw [halfSqueeze_of_le h]
    refine ⟨hq', ?_⟩
    ext i
    fin_cases i
    exacts [rfl, rfl, (squeezeHeight_eq hs (.inr h)).symm]

/-- The image is determined by its coordinates. -/
theorem halfSqueeze_eq (hs : 0 < s) (h0 : 0 < q 2) (h1 : q 2 < 1) (hq : neckCut q ≤ 0)
    (hp : p ∈ halfNeck) (h : neckCoord neckHeight p = neckCoord (squeezeHeight s) q) :
    halfSqueeze s q = p :=
  injOn_neckCoord (neckCoord_halfSqueeze hs h0 h1 hq).1 hp
    ((neckCoord_halfSqueeze hs h0 h1 hq).2.trans h.symm)

/-- Deep in the end nothing moves. -/
theorem halfSqueeze_eq_self (hs : 0 < s) (h0 : 0 < q 2) (hq : neckCut q ≤ -s) :
    halfSqueeze s q = q := by
  rcases lt_or_ge (q 2) (5 / 8) with h | h
  · refine halfSqueeze_eq hs h0 (by linarith) (by linarith)
      ⟨h0.le, by linarith, (neck_le_neckCut q).trans (by linarith)⟩ ?_
    ext i
    fin_cases i
    exacts [rfl, rfl, (squeezeHeight_eq hs (.inl hq)).symm]
  · exact halfSqueeze_of_le h

/-- The coordinates with the changed height are smooth. -/
theorem contDiffAt_neckCoord_squeezeHeight :
    ContDiffAt ℝ ∞ (neckCoord (squeezeHeight s)) q :=
  contDiffAt_neckCoord contDiff_squeezeHeight.contDiffAt

/-- The stretching is continuous up to the boundary of the end. -/
theorem continuousWithinAt_halfSqueeze (hs : 0 < s) (h0 : 0 < q 2) (hq : neckCut q ≤ 0) :
    ContinuousWithinAt (halfSqueeze s) {q | neckCut q ≤ 0} q := by
  have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := by fun_prop
  rcases lt_or_ge (5 / 8) (q 2) with h1 | h1
  · have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 q, 5 / 8 < p 2 :=
      (isOpen_lt continuous_const (h 2)).mem_nhds h1
    exact (continuousAt_id.congr (h2.mono fun p hp =>
      (halfSqueeze_of_le hp.le).symm)).continuousWithinAt
  · have h2 : ∀ᶠ p in 𝓝[{q | neckCut q ≤ 0}] q, 0 < p 2 ∧ p 2 < 1 ∧ neckCut p ≤ 0 :=
      inter_mem (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const (h 2)).mem_nhds h0))
        (inter_mem (mem_nhdsWithin_of_mem_nhds ((isOpen_lt (h 2) continuous_const).mem_nhds
          (show q 2 < 1 by linarith))) self_mem_nhdsWithin)
    refine isCompact_halfNeck.tendsto_nhds_of_unique_mapClusterPt
      (h2.mono fun p hp => (neckCoord_halfSqueeze hs hp.1 hp.2.1 hp.2.2).1) fun p hp hc => ?_
    refine (halfSqueeze_eq hs h0 (by linarith) hq hp (eq_of_nhds_neBot (ClusterPt.mono
      (hc.continuousAt_comp contDiffAt_neckCoord_neckHeight.continuousAt) ?_))).symm
    exact (contDiffAt_neckCoord_squeezeHeight.continuousAt.continuousWithinAt.tendsto).congr'
      (h2.mono fun p hp => (neckCoord_halfSqueeze hs hp.1 hp.2.1 hp.2.2).2.symm)

/-- The image of a point of the end lies in the open half of the neck. -/
theorem neck_halfSqueeze_neg (hs : 0 < s) (h0 : 0 < q 2) (hq : neckCut q < 0) :
    0 < halfSqueeze s q 2 ∧ neck (halfSqueeze s q) < 0 := by
  have hn := (neck_le_neckCut q).trans_lt hq
  rcases lt_or_ge (q 2) (5 / 8) with h | h
  · obtain ⟨h1, h2⟩ := neckCoord_halfSqueeze hs h0 (by linarith) hq.le
    have h3 : neckHeight (halfSqueeze s q) = neckHeight q * squeezeFactor s q :=
      congrFun (congrArg WithLp.ofLp h2) 2
    have h4 : 0 < neckHeight (halfSqueeze s q) := by
      rw [h3, neckHeight]
      exact mul_pos (by nlinarith) (squeezeFactor_pos hs hq)
    rw [neckHeight, ← mul_neg] at h4
    exact ⟨pos_of_mul_pos_left h4 (neg_nonneg.2 h1.2.2), neg_pos.1 (pos_of_mul_pos_right h4 h1.1)⟩
  · rw [halfSqueeze_of_le h]
    exact ⟨h0, hn⟩

/-- Inside the end the stretching is a local diffeomorphism which keeps the lines. -/
theorem contDiffAt_halfSqueeze (hs : 0 < s) (h0 : 0 < q 2) (hq : neckCut q < 0) :
    ContDiffAt ℝ ∞ (halfSqueeze s) q ∧ Function.Bijective (fderiv ℝ (halfSqueeze s) q) ∧
      (q 2 < 1 → ∃ c : ℝ, 0 < c ∧
        fderiv ℝ (halfSqueeze s) q (neckLine 1 q) = c • neckLine 1 (halfSqueeze s q)) := by
  have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := by fun_prop
  rcases lt_or_ge (q 2) 1 with h1 | h1
  · have h2 : ∀ᶠ p in 𝓝 q, 0 < p 2 ∧ p 2 < 1 ∧ neckCut p < 0 :=
      inter_mem ((isOpen_lt continuous_const (h 2)).mem_nhds h0) (inter_mem
        ((isOpen_lt (h 2) continuous_const).mem_nhds h1)
        ((isOpen_lt contDiff_neckCut.continuous continuous_const).mem_nhds hq))
    have hc : ContinuousAt (halfSqueeze s) q :=
      (continuousWithinAt_halfSqueeze hs h0 hq.le).continuousAt (h2.mono fun p hp => hp.2.2.le)
    obtain ⟨hp, hN⟩ := neckCoord_halfSqueeze hs h0 h1 hq.le
    obtain ⟨hp0, hpn⟩ := neck_halfSqueeze_neg hs h0 hq
    obtain ⟨g, hg, hgN, -⟩ := exists_localInverse contDiffAt_neckCoord_neckHeight
      (bijective_fderiv_neckCoord_neckHeight hp0.le hp.2.1 hpn)
    have hJ : halfSqueeze s =ᶠ[𝓝 q] g ∘ neckCoord (squeezeHeight s) := by
      filter_upwards [hc.eventually hgN, h2] with p hp hp'
      rw [Function.comp_apply, ← (neckCoord_halfSqueeze hs hp'.1 hp'.2.1 hp'.2.2.le).2, hp]
    have hd : ContDiffAt ℝ ∞ (halfSqueeze s) q :=
      ((hN ▸ hg).comp q contDiffAt_neckCoord_squeezeHeight).congr_of_eventuallyEq hJ
    have hfd (w : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (neckCoord neckHeight) (halfSqueeze s q)
        (fderiv ℝ (halfSqueeze s) q w) = fderiv ℝ (neckCoord (squeezeHeight s)) q w := by
      have h3 : neckCoord neckHeight ∘ halfSqueeze s =ᶠ[𝓝 q] neckCoord (squeezeHeight s) :=
        h2.mono fun p hp => (neckCoord_halfSqueeze hs hp.1 hp.2.1 hp.2.2.le).2
      rw [← h3.fderiv_eq, fderiv_comp q (contDiffAt_neckCoord_neckHeight.differentiableAt (by simp))
        (hd.differentiableAt (by simp))]
      rfl
    have hn := (neck_le_neckCut q).trans_lt hq
    have hV := neckLine_two_pos h0.le h1.le hn
    have hVp := neckLine_two_pos hp0.le hp.2.1 hpn
    have hq' := fderiv_squeezeHeight_pos hs h0 h1.le hq
    have hdh := (contDiff_squeezeHeight (s := s)).differentiable (by simp) q
    have hdn := contDiff_neckHeight.differentiable (by simp) (halfSqueeze s q)
    have hb := bijective_fderiv_neckCoord hdh (neckFactor_pos ⟨h0.le, h1.le, hn.le⟩).ne' hV.ne'
      hq'.ne'
    have hi : Function.Injective (fderiv ℝ (halfSqueeze s) q :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := fun v w hvw => hb.1 (by
      rw [← hfd, ← hfd]
      exact congrArg _ hvw)
    refine ⟨hd, ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩, fun _ => ?_⟩
    set w := fderiv ℝ (halfSqueeze s) q (neckLine 1 q)
    have h3 := (hfd (neckLine 1 q)).trans (fderiv_neckCoord_neckLine hdh)
    have h4 := smul_eq_smul_neckLine hdn (neckFactor_pos hp).ne' (w := w) (by rw [h3]; rfl)
      (by rw [h3]; rfl)
    have h5 : w = (w 2 / neckLine 1 (halfSqueeze s q) 2) • neckLine 1 (halfSqueeze s q) := by
      rw [div_eq_inv_mul, mul_smul, ← h4, inv_smul_smul₀ hVp.ne']
    refine ⟨_, ?_, h5⟩
    have h6 : fderiv ℝ neckHeight (halfSqueeze s q) w =
        fderiv ℝ (squeezeHeight s) q (neckLine 1 q) :=
      congrFun (congrArg WithLp.ofLp ((fderiv_neckCoord hdn w).symm.trans h3)) 2
    rw [h5, map_smul, smul_eq_mul] at h6
    exact pos_of_mul_pos_left (h6 ▸ hq') (fderiv_neckHeight_neckLine_pos hp0.le hp.2.1 hVp hpn).le
  · have h3 : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 q, 5 / 8 < p 2 :=
      (isOpen_lt continuous_const (h 2)).mem_nhds (show 5 / 8 < q 2 by linarith)
    have h2 : halfSqueeze s =ᶠ[𝓝 q] id := h3.mono fun p hp => halfSqueeze_of_le hp.le
    refine ⟨contDiffAt_id.congr_of_eventuallyEq h2, ?_, fun h => absurd h h1.not_gt⟩
    rw [h2.fderiv_eq, fderiv_id]
    exact Function.bijective_id

/-- Points do not move up. -/
theorem halfSqueeze_two_le (hs : 0 < s) (h0 : 0 < q 2) (h1 : q 2 < 1) (hq : neckCut q ≤ 0) :
    halfSqueeze s q 2 ≤ q 2 := by
  obtain ⟨h2, h3⟩ := neckCoord_halfSqueeze hs h0 h1 hq
  have hi (i : Fin 3) := congrFun (congrArg WithLp.ofLp h3) i
  have hn := (neck_le_neckCut q).trans hq
  exact (le_and_le_of_neckHeight_le ⟨h0.le, h1.le, hn⟩ h2 (hi 0) (hi 1)
    ((hi 2).trans_le (squeezeHeight_mem_Icc h0.le hn).2)).1

/-- The stretching is injective inside the end. -/
theorem injOn_halfSqueeze (hs : 0 < s) : InjOn (halfSqueeze s) {q | 0 < q 2 ∧ neckCut q < 0} := by
  have key {p q : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 2 ∧ neckCut p < 0)
      (hq : 1 ≤ q 2) (h : halfSqueeze s p = halfSqueeze s q) : p = q := by
    rw [halfSqueeze_of_le (by linarith : 5 / 8 ≤ q 2)] at h
    rcases lt_or_ge (p 2) 1 with h1 | h1
    · exact absurd (halfSqueeze_two_le hs hp.1 h1 hp.2.le) (by rw [h]; linarith)
    · rwa [halfSqueeze_of_le (by linarith : 5 / 8 ≤ p 2)] at h
  intro p hp q hq h
  rcases le_or_gt 1 (q 2) with hq1 | hq1
  · exact key hp hq1 h
  rcases le_or_gt 1 (p 2) with hp1 | hp1
  · exact (key hq hp1 h.symm).symm
  refine injOn_neckCoord_squeezeHeight hs ⟨hp.1, hp1.le, hp.2⟩ ⟨hq.1, hq1.le, hq.2⟩ ?_
  rw [← (neckCoord_halfSqueeze hs hp.1 hp1 hp.2.le).2, h,
    (neckCoord_halfSqueeze hs hq.1 hq1 hq.2.le).2]

/-- **The end is stretched onto the open half of the neck.** -/
theorem image_halfSqueeze (hs : 0 < s) :
    halfSqueeze s '' {q | 0 < q 2 ∧ neckCut q < 0} = {q | 0 < q 2 ∧ neck q < 0} := by
  have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := by fun_prop
  refine Subset.antisymm (image_subset_iff.2 fun q hq => neck_halfSqueeze_neg hs hq.1 hq.2) ?_
  have hD : IsOpen {q | 0 < q 2 ∧ neckCut q < 0} := (isOpen_lt continuous_const (h 2)).inter
    (isOpen_lt contDiff_neckCut.continuous continuous_const)
  have hfar {q : EuclideanSpace ℝ (Fin 3)} (hq : 5 / 8 ≤ q 2) (hn : neck q < 0) :
      q ∈ halfSqueeze s '' {q | 0 < q 2 ∧ neckCut q < 0} := by
    have h1 : 0 < q 2 := by linarith
    refine ⟨q, ⟨h1, ?_⟩, halfSqueeze_of_le hq⟩
    rwa [neckCut_eq_neck (by rw [abs_of_pos h1]; linarith)]
  refine IsPreconnected.subset_of_closure_inter_subset ?_ ?_ ?_ ?_
  · have hstar : StarConvex ℝ (EuclideanSpace.single 2 1) {q | 0 < q 2 ∧ neck q < 0} := by
      rintro q ⟨hq, hn⟩ a b ha hb hab
      have h1 : (a • EuclideanSpace.single 2 1 + b • q : EuclideanSpace ℝ (Fin 3)) 0 = b * q 0 := by
        simp
      have h2 : (a • EuclideanSpace.single 2 1 + b • q : EuclideanSpace ℝ (Fin 3)) 1 = b * q 1 := by
        simp
      have h3 : (a • EuclideanSpace.single 2 1 + b • q : EuclideanSpace ℝ (Fin 3)) 2 =
          a + b * q 2 := by simp
      rw [neck] at hn
      refine ⟨?_, ?_⟩
      · rw [h3]
        rcases ha.eq_or_lt with rfl | ha
        · simpa [(zero_add b).symm.trans hab] using hq
        · positivity
      · rw [neck, h1, h2, h3]
        rcases ha.eq_or_lt with rfl | ha
        · obtain rfl : b = 1 := by linarith
          simpa using hn
        · have h4 : b ^ 2 ≤ 1 := pow_le_one₀ hb (by linarith)
          nlinarith [mul_nonneg (mul_nonneg ha.le hb) hq.le, pow_pos ha 2,
            mul_nonneg (sq_nonneg b) (neg_pos.2 hn).le]
    exact (hstar.isPathConnected (by simp [neck])).isConnected.isPreconnected
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, -⟩ := contDiffAt_halfSqueeze hs hq.1 hq.2
    rw [← (h1.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 h2.2)]
    exact image_mem_map (hD.mem_nhds hq)
  · exact ⟨EuclideanSpace.single 2 1, by simp [neck], hfar (by simp; norm_num) (by simp [neck])⟩
  · set C : Set (EuclideanSpace ℝ (Fin 3)) := {q | 0 ≤ q 2 ∧ q 2 ≤ 5 / 8 ∧ neckCut q ≤ 0}
    have hC : IsCompact C := isCompact_halfNeck.of_isClosed_subset
      ((isClosed_le continuous_const (h 2)).inter ((isClosed_le (h 2) continuous_const).inter
        (isClosed_le contDiff_neckCut.continuous continuous_const)))
      fun q hq => ⟨hq.1, by linarith [hq.2.1], (neck_le_neckCut q).trans hq.2.2⟩
    have hC0 {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C) : 0 < q 2 :=
      lt_of_le_of_ne hq.1 fun h => (neckCut_pos h.symm).not_ge hq.2.2
    have hJC : IsCompact (halfSqueeze s '' C) := hC.image_of_continuousOn fun q hq =>
      (continuousWithinAt_halfSqueeze hs (hC0 hq) hq.2.2).mono fun p hp => hp.2.2
    have hcl : closure (halfSqueeze s '' {q | 0 < q 2 ∧ neckCut q < 0}) ⊆
        halfSqueeze s '' C ∪ {x | 5 / 8 ≤ x 2} := by
      refine closure_minimal (image_subset_iff.2 fun q hq => ?_)
        (hJC.isClosed.union (isClosed_le continuous_const (h 2)))
      rcases le_total (q 2) (5 / 8) with h1 | h1
      · exact .inl ⟨q, ⟨hq.1.le, h1, hq.2.le⟩, rfl⟩
      · exact .inr (by rwa [mem_ofPred_eq, halfSqueeze_of_le h1])
    rintro x ⟨hx, hx0, hxn⟩
    rcases hcl hx with ⟨q, hq, rfl⟩ | hx
    · refine ⟨q, ⟨hC0 hq, lt_of_le_of_ne hq.2.2 fun h1 => ?_⟩, rfl⟩
      have h2 := (neckCoord_halfSqueeze hs (hC0 hq) (by linarith [hq.2.1]) hq.2.2).2
      have h3 : neckHeight (halfSqueeze s q) = squeezeHeight s q :=
        congrFun (congrArg WithLp.ofLp h2) 2
      rw [squeezeHeight_eq_zero (hC0 hq) h1, neckHeight, neg_eq_zero, mul_eq_zero] at h3
      exact h3.elim hx0.ne' hxn.ne
    · exact hfar hx hxn

/-- Where the end of the neck meets the disc. -/
theorem exists_halfSqueeze_eq (hs : 0 < s) (h0 : 0 < q 2) (hq : neckCut q = 0)
    (hn : neck (halfSqueeze s q) < 0) : halfSqueeze s q 2 = 0 ∧
      ∃ J' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ 1 J' q ∧
        (∀ᶠ q' in 𝓝 q, neckCut q' = 0 → halfSqueeze s q' = J' q') ∧
        ∀ w, fderiv ℝ neckCut q w = 0 → fderiv ℝ J' q w 2 = 0 ∧ (fderiv ℝ J' q w = 0 → w = 0) := by
  have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := by fun_prop
  have h1 : q 2 < 5 / 8 := by
    by_contra! h1
    rw [halfSqueeze_of_le h1, ← neckCut_eq_neck (by rw [abs_of_pos h0]; linarith), hq] at hn
    exact hn.false
  have hqn : q ∈ halfNeck := ⟨h0.le, by linarith, (neck_le_neckCut q).trans hq.le⟩
  obtain ⟨hp, hN⟩ := neckCoord_halfSqueeze hs h0 (by linarith) hq.le
  set p := halfSqueeze s q with hpq
  have hp2 : p 2 = 0 := by
    have h2 : neckHeight p = squeezeHeight s q := congrFun (congrArg WithLp.ofLp hN) 2
    rw [squeezeHeight_eq_zero h0 hq, neckHeight, neg_eq_zero, mul_eq_zero] at h2
    exact h2.resolve_right hn.ne
  obtain ⟨g, hg, hgN, hNg⟩ := exists_localInverse contDiffAt_neckCoord_neckHeight
    (bijective_fderiv_neckCoord_neckHeight hp.1 hp.2.1 hn)
  have hΨ {q' : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < q' 2) (hq : neckCut q' = 0) :
      neckCoord (squeezeHeight s) q' = neckCoord (fun _ => 0) q' := by
    rw [neckCoord, neckCoord, squeezeHeight_eq_zero h0 hq]
  rw [hΨ h0 hq] at hN
  have hΨc : ContDiffAt ℝ ∞ (neckCoord fun _ => 0) q := contDiffAt_neckCoord contDiffAt_const
  have hJ : ContDiffAt ℝ ∞ (g ∘ neckCoord fun _ => 0) q := (hN ▸ hg).comp q hΨc
  have hJq : (g ∘ neckCoord fun _ => 0) q = p := by
    rw [Function.comp_apply, ← hN]
    exact hgN.self_of_nhds
  refine ⟨hp2, g ∘ neckCoord fun _ => 0, hJ.of_le (by simp), ?_, fun w hw => ?_⟩
  · have h2 := (continuousWithinAt_halfSqueeze hs h0 hq.le).eventually hgN
    filter_upwards [eventually_nhdsWithin_iff.1 h2, (isOpen_lt continuous_const (h 2)).mem_nhds h0,
      (isOpen_lt (h 2) continuous_const).mem_nhds h1] with x hx hx0 hx1 hxq
    have hx1 : x 2 < 5 / 8 := hx1
    rw [Function.comp_apply, ← hΨ hx0 hxq, ← (neckCoord_halfSqueeze hs hx0 (by linarith) hxq.le).2,
      hx hxq.le]
  · set v := fderiv ℝ (g ∘ neckCoord fun _ => 0) q w
    have hfd : fderiv ℝ (neckCoord neckHeight) p v = fderiv ℝ (neckCoord fun _ => 0) q w := by
      have h3 : neckCoord neckHeight ∘ (g ∘ neckCoord fun _ => 0) =ᶠ[𝓝 q] neckCoord fun _ => 0 := by
        rw [hN] at hNg
        exact hΨc.continuousAt.eventually hNg
      rw [← h3.fderiv_eq, fderiv_comp q (contDiffAt_neckCoord_neckHeight.differentiableAt (by simp))
        (hJ.differentiableAt (by simp)), hJq]
      rfl
    have hi (i : Fin 3) := congrFun (congrArg WithLp.ofLp hfd) i
    have hd0 : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) q :=
      differentiableAt_const 0
    refine ⟨?_, fun hv => ?_⟩
    · have h3 := hi 2
      rw [fderiv_neckCoord (contDiff_neckHeight.differentiable (by simp) p),
        fderiv_neckCoord hd0] at h3
      have h4 : fderiv ℝ neckHeight p v =
        fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) q w := h3
      rw [fderiv_neckHeight, hp2, zero_mul, sub_zero, fderiv_fun_const, neg_eq_iff_eq_neg] at h4
      simpa [hn.ne] using h4
    · have hV : 0 < neckLine 1 q 2 := by
        have h3 := hqn.2.2
        rw [neck] at h3
        rw [neckLine_two]
        nlinarith
      rw [hv, map_zero] at hfd
      have h3 := smul_eq_smul_neckLine hd0 (neckFactor_pos hqn).ne' (w := w) (by rw [← hfd]; rfl)
        (by rw [← hfd]; rfl)
      have h4 := congrArg (fderiv ℝ neckCut q) h3
      rw [map_smul, map_smul, hw, smul_zero, eq_comm, smul_eq_zero] at h4
      rw [h4.resolve_right (fderiv_neckCut_neckLine_neg h0 hqn.2.1 hV).ne, zero_smul,
        smul_eq_zero] at h3
      exact h3.resolve_left hV.ne'

/-- **The two ends of the neck are stretched onto the neck without its middle disc.** -/
theorem exists_neckSqueeze {s : ℝ} (hs : 0 < s) :
    ∃ J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn J {q | neckCut q ≤ 0} ∧
      (∀ q, neckCut q < 0 → ContDiffAt ℝ ∞ J q ∧ Function.Bijective (fderiv ℝ J q)) ∧
      InjOn J {q | neckCut q < 0} ∧
      J '' {q | neckCut q < 0} = {q | neck q < 0 ∧ q 2 ≠ 0} ∧
      (∀ q, neckCut q = 0 → neck (J q) = 0 ∨ neck (J q) < 0 ∧ J q 2 = 0) ∧
      (∀ q, neckCut q ≤ -s ∨ 5 / 8 ≤ |q 2| → J q = q) ∧
      ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ q, 0 < ε * q 2 →
        (neckCut q < 0 → 0 < ε * J q 2 ∧ (|q 2| ≤ 3 / 4 →
          ∃ c : ℝ, 0 < c ∧ fderiv ℝ J q (neckLine ε q) = c • neckLine ε (J q))) ∧
        (neckCut q = 0 → neck (J q) < 0 →
          ∃ J' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ 1 J' q ∧
            (∀ᶠ q' in 𝓝 q, neckCut q' = 0 → J q' = J' q') ∧
            ∀ w, fderiv ℝ neckCut q w = 0 →
              fderiv ℝ J' q w 2 = 0 ∧ (fderiv ℝ J' q w = 0 → w = 0)) := by
  set J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    if 0 < q 2 then halfSqueeze s q else neckMirror (-1) (halfSqueeze s (neckMirror (-1) q))
  have h2 {ε : ℝ} (q : EuclideanSpace ℝ (Fin 3)) : neckMirror ε q 2 = ε * q 2 := rfl
  have h1 (q : EuclideanSpace ℝ (Fin 3)) : neckMirror 1 q = q := by
    ext i
    fin_cases i <;> simp [neckMirror, scaleMap_apply]
  have hJ {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < ε * q 2) :
      J q = neckMirror ε (halfSqueeze s (neckMirror ε q)) := by
    rcases hε with rfl | rfl
    · rw [h1, h1]
      exact if_pos (by simpa using hq)
    · exact if_neg (by linarith)
  have hJ' {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < ε * q 2) :
      J =ᶠ[𝓝 q] neckMirror ε ∘ halfSqueeze s ∘ neckMirror ε := by
    have h3 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => ε * q 2 := by fun_prop
    have h4 : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 q, 0 < ε * p 2 :=
      (isOpen_lt continuous_const h3).mem_nhds hq
    exact h4.mono fun p hp => hJ hε hp
  have hsign {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 ≠ 0) :
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * q 2 := by
    rcases hq.lt_or_gt with hq | hq
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hsign' {q : EuclideanSpace ℝ (Fin 3)} (hq : neckCut q ≤ 0) :
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * q 2 := hsign fun h => (neckCut_pos h).not_ge hq
  have hM {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Function.Bijective (neckMirror ε) :=
    (show Function.Involutive (neckMirror ε) from neckMirror_neckMirror hε).bijective
  have hfd {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < ε * q 2)
      (hd : DifferentiableAt ℝ (halfSqueeze s) (neckMirror ε q)) (w : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ J q w =
        neckMirror ε (fderiv ℝ (halfSqueeze s) (neckMirror ε q) (neckMirror ε w)) := by
    rw [(hJ' hε hq).fderiv_eq, fderiv_comp q (neckMirror ε).differentiableAt
      (hd.comp q (neckMirror ε).differentiableAt), fderiv_comp q hd (neckMirror ε).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hpos {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < ε * q 2)
      (hq : neckCut q < 0) : 0 < ε * J q 2 ∧ neck (J q) < 0 := by
    obtain ⟨h3, h4⟩ := neck_halfSqueeze_neg (q := neckMirror ε q) hs h0
      ((neckCut_neckMirror hε q).trans_lt hq)
    rw [hJ hε h0, neck_neckMirror hε, ← h2, neckMirror_neckMirror hε]
    exact ⟨h3, h4⟩
  refine ⟨J, fun q hq => ?_, fun q hq => ?_, fun p hp q hq hpq => ?_, ?_, fun q hq => ?_,
    fun q hq => ?_, fun ε hε q h0 => ⟨fun hq => ⟨(hpos hε h0 hq).1, fun hq2 => ?_⟩,
      fun hq hn => ?_⟩⟩
  · obtain ⟨ε, hε, h0⟩ := hsign' hq
    refine ((neckMirror ε).continuous.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_halfSqueeze hs h0 ((neckCut_neckMirror hε q).trans_le hq)).comp
        (neckMirror ε).continuous.continuousWithinAt fun p hp =>
          (neckCut_neckMirror hε p).trans_le hp)).congr_of_eventuallyEq
            ((hJ' hε h0).filter_mono nhdsWithin_le_nhds) (hJ hε h0)
  · obtain ⟨ε, hε, h0⟩ := hsign' hq.le
    obtain ⟨h3, h4, -⟩ := contDiffAt_halfSqueeze (q := neckMirror ε q) hs h0
      ((neckCut_neckMirror hε q).trans_lt hq)
    refine ⟨((neckMirror ε).contDiff.contDiffAt.comp q (h3.comp q
      (neckMirror ε).contDiff.contDiffAt)).congr_of_eventuallyEq (hJ' hε h0), ?_⟩
    rw [funext (hfd hε h0 (h3.differentiableAt (by simp)))]
    exact (hM hε).comp (h4.comp (hM hε))
  · obtain ⟨ε, hε, h0⟩ := hsign' hp.le
    obtain ⟨ε', hε', h0'⟩ := hsign' hq.le
    have h3 := (hpos hε h0 hp).1
    have h4 := (hpos hε' h0' hq).1
    obtain rfl : ε = ε' := by
      rw [hpq] at h3
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> linarith
    rw [hJ hε h0, hJ hε h0'] at hpq
    exact (hM hε).1 (injOn_halfSqueeze hs ⟨h0, (neckCut_neckMirror hε p).trans_lt hp⟩
      ⟨h0', (neckCut_neckMirror hε q).trans_lt hq⟩ ((hM hε).1 hpq))
  · refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) fun x ⟨hx, hx2⟩ => ?_
    · obtain ⟨ε, hε, h0⟩ := hsign' hq.le
      obtain ⟨h3, h4⟩ := hpos hε h0 hq
      exact ⟨h4, fun h => by simp [h] at h3⟩
    · obtain ⟨ε, hε, h0⟩ := hsign hx2
      obtain ⟨y, ⟨hy0, hy⟩, hyx⟩ := (image_halfSqueeze hs).ge
        (show neckMirror ε x ∈ _ from ⟨h0, (neck_neckMirror hε x).trans_lt hx⟩)
      refine ⟨neckMirror ε y, (neckCut_neckMirror hε y).trans_lt hy, ?_⟩
      rw [hJ hε (by rwa [← h2, neckMirror_neckMirror hε]), neckMirror_neckMirror hε, hyx,
        neckMirror_neckMirror hε]
  · obtain ⟨ε, hε, h0⟩ := hsign' hq.le
    have hq' : neckCut (neckMirror ε q) = 0 := (neckCut_neckMirror hε q).trans hq
    have hn : neck (halfSqueeze s (neckMirror ε q)) ≤ 0 := by
      rcases lt_or_ge (neckMirror ε q 2) 1 with h3 | h3
      · exact (neckCoord_halfSqueeze hs h0 h3 hq'.le).1.2.2
      · rw [halfSqueeze_of_le (by linarith)]
        exact (neck_le_neckCut _).trans hq'.le
    rw [hJ hε h0, neck_neckMirror hε]
    refine hn.eq_or_lt.imp_right fun hn => ⟨hn, ?_⟩
    rw [h2, (exists_halfSqueeze_eq hs h0 hq' hn).1, mul_zero]
  · have h3 : q 2 ≠ 0 := fun h3 => by
      rcases hq with hq | hq
      · linarith [neckCut_pos h3]
      · rw [h3, abs_zero] at hq
        norm_num at hq
    obtain ⟨ε, hε, h0⟩ := hsign h3
    have h4 : halfSqueeze s (neckMirror ε q) = neckMirror ε q := by
      rcases hq with hq | hq
      · exact halfSqueeze_eq_self hs h0 ((neckCut_neckMirror hε q).trans_le hq)
      · refine halfSqueeze_of_le (hq.trans_eq ?_)
        rw [h2, ← abs_of_pos h0, abs_mul]
        rcases hε with rfl | rfl <;> simp
    rw [hJ hε h0, h4, neckMirror_neckMirror hε]
  · obtain ⟨h3, -, h4⟩ := contDiffAt_halfSqueeze (q := neckMirror ε q) hs h0
      ((neckCut_neckMirror hε q).trans_lt hq)
    obtain ⟨c, hc, h5⟩ := h4 (by
      rw [h2]
      rcases hε with rfl | rfl <;> linarith [abs_le.1 hq2])
    refine ⟨c, hc, ?_⟩
    have h6 := neckLine_neckMirror hε (neckMirror ε (halfSqueeze s (neckMirror ε q)))
    rw [neckMirror_neckMirror hε] at h6
    rw [hfd hε h0 (h3.differentiableAt (by simp)), ← neckLine_neckMirror hε, h5, map_smul, hJ hε h0,
      h6, neckMirror_neckMirror hε]
  · obtain ⟨-, J', h3, h4, h5⟩ := exists_halfSqueeze_eq (q := neckMirror ε q) hs h0
      ((neckCut_neckMirror hε q).trans hq) (by rwa [hJ hε h0, neck_neckMirror hε] at hn)
    refine ⟨neckMirror ε ∘ J' ∘ neckMirror ε, (neckMirror ε).contDiff.contDiffAt.comp q (h3.comp q
      (neckMirror ε).contDiff.contDiffAt), ?_, fun w hw => ?_⟩
    · filter_upwards [hJ' hε h0, (neckMirror ε).continuous.continuousAt.eventually h4]
        with p hp hp' hpq
      rw [hp, Function.comp_apply, Function.comp_apply, hp' ((neckCut_neckMirror hε p).trans hpq)]
      rfl
    · have hJd := h3.differentiableAt one_ne_zero
      have h6 : fderiv ℝ neckCut (neckMirror ε q) (neckMirror ε w) = 0 := by
        have h7 : neckCut ∘ neckMirror ε = neckCut := funext fun p => neckCut_neckMirror hε p
        have h8 := fderiv_comp q (contDiff_neckCut.differentiable (by simp) (neckMirror ε q))
          (neckMirror ε).differentiableAt
        rw [h7, ContinuousLinearMap.fderiv] at h8
        rw [h8] at hw
        exact hw
      have h7 : fderiv ℝ (neckMirror ε ∘ J' ∘ neckMirror ε) q w =
          neckMirror ε (fderiv ℝ J' (neckMirror ε q) (neckMirror ε w)) := by
        rw [fderiv_comp q (neckMirror ε).differentiableAt
          (hJd.comp q (neckMirror ε).differentiableAt), fderiv_comp q hJd
            (neckMirror ε).differentiableAt, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
        rfl
      obtain ⟨h8, h9⟩ := h5 _ h6
      rw [h7, h2, h8, mul_zero]
      exact ⟨rfl, fun h => (hM hε).1 ((h9 ((hM hε).1 (h.trans (map_zero _).symm))).trans
        (map_zero _).symm)⟩

end FurtherProofs.KuperbergFramed

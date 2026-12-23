/-
A chart at the rim of the end of a neck, in which the lines of the neck are vertical.
-/
import Canon.Lemmas.Knot.SumPrinciple.BoxChart
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckLines

/-!
# The chart at the end of a neck

Before a handle is attached its neck is cut into two ends.  Around the boundary of an end, as far as
it lies near the middle disc, there is a chart in which the boundary is flat and the lines
`neckLine` of the neck are vertical.  It is the inverse, on a round ball, of the coordinates
`neckCoord neckCut`, which are regular and injective in the region `neckRim`.

## Main definitions

* `neckRim`: the region around the boundary of the upper end.

## Main results

* `injOn_neckCoord_neckCut`: the coordinates are injective in this region.
* `exists_mem_neckRim`: the boundary of the end runs through a large disc of lines.
* `exists_neckChart`: the chart, at both ends and with the orientation of the space.
-/

open Set Filter Metric
open scoped ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {p q : EuclideanSpace ℝ (Fin 3)}

/-- A region around the boundary of the upper end of the neck. -/
def neckRim : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 7 / 20 < q 2 ∧ q 2 < 3 / 4 ∧ q 0 ^ 2 + q 1 ^ 2 < 8 / 5}

/-- The region is open. -/
theorem isOpen_neckRim : IsOpen neckRim := by
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
  have h : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
  exact (isOpen_lt continuous_const h2).inter ((isOpen_lt h2 continuous_const).inter
    (isOpen_lt h continuous_const))

/-- In the region the lines run upwards. -/
theorem neckLine_two_pos_of_mem (hq : q ∈ neckRim) : 0 < neckLine 1 q 2 := by
  obtain ⟨h0, h1, h2⟩ := hq
  rw [neckLine_two]
  nlinarith

/-- In the region the factor is positive. -/
theorem neckFactor_pos_of_mem (hq : q ∈ neckRim) : 0 < neckFactor q := by
  have := neckLine_two_pos_of_mem hq
  rw [neckFactor_eq]
  positivity

/-- In the region the coordinates are injective with the equation of the ends. -/
theorem injOn_neckCoord_neckCut : InjOn (neckCoord neckCut) neckRim := by
  have key {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ neckRim) (hq : q ∈ neckRim)
      (h : neckCoord neckCut p = neckCoord neckCut q) : q 2 ≤ p 2 := by
    have hi (i : Fin 3) := congrFun (congrArg WithLp.ofLp h) i
    have h0 : p 0 * neckFactor p = q 0 * neckFactor q := hi 0
    have h1 : p 1 * neckFactor p = q 1 * neckFactor q := hi 1
    have h2 : neckCut p = neckCut q := hi 2
    by_contra! hlt
    have h3 : p 2 ^ 2 < q 2 ^ 2 := pow_lt_pow_left₀ hlt (by linarith [hp.1]) two_ne_zero
    have h4 := Real.smoothTransition.monotone
      (by linarith : 2 - 8 * q 2 ^ 2 ≤ 2 - 8 * p 2 ^ 2)
    rw [neckCut, neckCut, neck, neck] at h2
    have h5 : (p 0 ^ 2 + p 1 ^ 2) * neckFactor p ^ 2 = (q 0 ^ 2 + q 1 ^ 2) * neckFactor q ^ 2 := by
      rw [add_mul, add_mul, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, h0, h1]
    have h6 := neckFactor_pos_of_mem hp
    have h7 := hp.2.2
    have h8 := hq.2.2
    have h9 : neckFactor p ≤ 3 - 3 * q 2 ^ 2 + 12 * q 2 - (p 0 ^ 2 + p 1 ^ 2) := by
      rw [neckFactor]
      nlinarith [hp.1, hq.2.1]
    have h10 : 32 / 5 < 3 - 3 * q 2 ^ 2 + 12 * q 2 := by nlinarith [hq.1, hq.2.1]
    have h11 : neckFactor q = 3 - 3 * q 2 ^ 2 + 12 * q 2 - (q 0 ^ 2 + q 1 ^ 2) := by
      rw [neckFactor]
      ring
    have h12 : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
    have h13 : p 0 ^ 2 + p 1 ^ 2 < q 0 ^ 2 + q 1 ^ 2 := by linarith
    rw [h11] at h5
    set a := p 0 ^ 2 + p 1 ^ 2
    set b := q 0 ^ 2 + q 1 ^ 2
    set k := 3 - 3 * q 2 ^ 2 + 12 * q 2
    have h14 : a * neckFactor p ^ 2 ≤ a * (k - a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h6.le h9 2) h12
    have h15 : 0 < (b - a) * (k * (k - 2 * (a + b)) + (a ^ 2 + a * b + b ^ 2)) := by
      refine mul_pos (sub_pos.2 h13) (add_pos_of_pos_of_nonneg (mul_pos (by linarith)
        (by linarith)) ?_)
      have : 0 ≤ b := h12.trans h13.le
      positivity
    linarith
  intro p hp q hq h
  have h2 := (key hq hp h.symm).antisymm (key hp hq h)
  have hi (i : Fin 3) := congrFun (congrArg WithLp.ofLp h) i
  have h0 : p 0 * neckFactor p = q 0 * neckFactor q := hi 0
  have h1 : p 1 * neckFactor p = q 1 * neckFactor q := hi 1
  have h3 : neckCut p = neckCut q := hi 2
  have h4 : neckFactor p = neckFactor q := by
    rw [neckCut, neckCut, neck, neck, h2] at h3
    rw [neckFactor, neckFactor, h2]
    linarith
  have h5 := (neckFactor_pos_of_mem hq).ne'
  rw [h4] at h0 h1
  ext i
  fin_cases i
  exacts [mul_right_cancel₀ h5 h0, mul_right_cancel₀ h5 h1, h2]

/-- An injective smooth map with bijective derivatives is open and has a smooth inverse. -/
theorem isOpen_image_and_contDiffAt_invFunOn
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hi : InjOn f U)
    (hf : ∀ q ∈ U, ContDiffAt ℝ ∞ f q ∧ Function.Bijective (fderiv ℝ f q)) :
    IsOpen (f '' U) ∧ ∀ y ∈ f '' U, ContDiffAt ℝ ∞ (Function.invFunOn f U) y := by
  have key : ∀ y ∈ f '' U, ∃ g, ContDiffAt ℝ ∞ g y ∧ ∀ᶠ y' in 𝓝 y, g y' ∈ U ∧ f (g y') = y' := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨g, hg, hgf, hfg⟩ := exists_localInverse (hf q hq).1 (hf q hq).2
    have h : g (f q) = q := hgf.self_of_nhds
    exact ⟨g, hg, (hg.continuousAt.eventually_mem (h.symm ▸ hU.mem_nhds hq)).and hfg⟩
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨g, -, h⟩ := key y hy
    exact mem_of_superset h fun y' hy' => ⟨g y', hy'⟩
  · obtain ⟨g, hg, h⟩ := key y hy
    refine hg.congr_of_eventuallyEq (h.mono fun y' hy' => ?_)
    exact hi (Function.invFunOn_mem ⟨g y', hy'⟩) hy'.1
      ((Function.invFunOn_eq ⟨g y', hy'⟩).trans hy'.2.symm)

/-- The boundary of the upper end of the neck meets many lines. -/
theorem exists_mem_neckRim {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 441 / 4) :
    ∃ q ∈ neckRim, neckCoord neckCut q = !₂[x, y, 0] := by
  set r : ℝ → ℝ := fun w => 1 + w ^ 2 - 3 / 2 * Real.smoothTransition (2 - 8 * w ^ 2) with hr
  have hrc : Continuous r := by
    have := Real.smoothTransition.continuous
    fun_prop
  obtain ⟨w₀, hw₀, h0⟩ : (0 : ℝ) ∈ r '' Icc (7 / 20) (1 / 2) := by
    refine intermediate_value_Icc (by norm_num) hrc.continuousOn ⟨?_, ?_⟩
    · simp only [hr]
      rw [Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    · simp only [hr]
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num
  have hw₀' : 7 / 20 < w₀ := by
    refine lt_of_le_of_ne hw₀.1 fun hw => ?_
    simp only [hr, ← hw] at h0
    rw [Real.smoothTransition.one_of_one_le (by norm_num)] at h0
    norm_num at h0
  obtain ⟨w, hw, h1⟩ : x ^ 2 + y ^ 2 ∈
      (fun w => r w * (3 - r w - 3 * w ^ 2 + 12 * w) ^ 2) '' Icc w₀ (3 / 4) := by
    refine intermediate_value_Icc (by linarith [hw₀.2]) (by fun_prop) ⟨?_, ?_⟩
    · simp only [h0, zero_mul]
      positivity
    · simp only [hr]
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num
      linarith
  have hw1 : w < 3 / 4 := by
    refine lt_of_le_of_ne hw.2 fun hw => ?_
    simp only [hr, hw] at h1
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)] at h1
    norm_num at h1
    linarith
  have h2 : 0 ≤ r w := by
    have h3 := pow_le_pow_left₀ (by linarith) hw.1 2
    have h4 := Real.smoothTransition.monotone (by linarith : 2 - 8 * w ^ 2 ≤ 2 - 8 * w₀ ^ 2)
    simp only [hr] at h0 ⊢
    linarith
  have h3 : r w ≤ 1 + w ^ 2 := by
    have := Real.smoothTransition.nonneg (2 - 8 * w ^ 2)
    simp only [hr]
    linarith
  have hw0 := hw₀'.trans_le hw.1
  have h4 : 0 < 3 - r w - 3 * w ^ 2 + 12 * w := by nlinarith
  set f := 3 - r w - 3 * w ^ 2 + 12 * w with hf
  have h1 : r w * f ^ 2 = x ^ 2 + y ^ 2 := h1
  have h5 : (x / f) ^ 2 + (y / f) ^ 2 = r w := by
    field_simp
    linarith
  have h6 : neckFactor !₂[x / f, y / f, w] = f := by
    change 3 - (x / f) ^ 2 - (y / f) ^ 2 - 3 * w ^ 2 + 12 * w = f
    linarith
  have h7 : neckCut !₂[x / f, y / f, w] = 0 := by
    change (x / f) ^ 2 + (y / f) ^ 2 - 1 - w ^ 2 +
      3 / 2 * Real.smoothTransition (2 - 8 * w ^ 2) = 0
    rw [h5]
    ring
  refine ⟨!₂[x / f, y / f, w], ⟨hw0, hw1, ?_⟩, ?_⟩
  · change (x / f) ^ 2 + (y / f) ^ 2 < 8 / 5
    nlinarith
  · rw [neckCoord, h6, h7]
    ext i
    fin_cases i
    exacts [div_mul_cancel₀ x h4.ne', div_mul_cancel₀ y h4.ne', rfl]

/-- **The chart at the upper end of the neck**, up to its orientation. -/
theorem exists_upperChart :
    ∃ κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ κ ∧ Function.Injective κ ∧ (∀ v, (fderiv ℝ κ v).det ≠ 0) ∧
      (∀ v, SignType.sign (neckCut (κ v)) = SignType.sign (v 2)) ∧ κ 0 0 = 0 ∧ κ 0 1 = 0 ∧
      (∀ v, κ v ∈ neckRim) ∧
      (∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
        fderiv ℝ κ v (EuclideanSpace.single 2 1) = -c • neckLine 1 (κ v)) ∧
      ∀ q, neckCut q = 0 → 0 < q 2 → q 2 ≤ 5 / 8 → q ∈ κ '' ball 0 1 := by
  have hn (q : EuclideanSpace ℝ (Fin 3)) := contDiff_neckCut.differentiable (by simp) q
  have hneg {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ neckRim) :
      fderiv ℝ neckCut q (neckLine 1 q) < 0 := fderiv_neckCut_neckLine_neg (by linarith [hq.1])
    (by linarith [hq.2.1]) (neckLine_two_pos_of_mem hq)
  have hT (q : EuclideanSpace ℝ (Fin 3)) : ContDiffAt ℝ ∞ (neckCoord neckCut) q :=
    contDiffAt_neckCoord contDiff_neckCut.contDiffAt
  obtain ⟨hopen, hinv⟩ := isOpen_image_and_contDiffAt_invFunOn isOpen_neckRim
    injOn_neckCoord_neckCut fun q hq => ⟨hT q, bijective_fderiv_neckCoord (hn q)
      (neckFactor_pos_of_mem hq).ne' (neckLine_two_pos_of_mem hq).ne' (hneg hq).ne⟩
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
  have hnorm (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hK : IsCompact (closedBall 0 (21 / 2) ∩ {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq h2 continuous_const)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hopen fun v ⟨hv, hv2⟩ => by
    have h3 := pow_le_pow_left₀ (norm_nonneg v) (mem_closedBall_zero_iff.1 hv) 2
    rw [hnorm, show v 2 = 0 from hv2] at h3
    obtain ⟨q, hq, h4⟩ := exists_mem_neckRim (x := v 0) (y := v 1) (by linarith)
    refine ⟨q, hq, h4.trans ?_⟩
    ext i
    fin_cases i
    exacts [rfl, rfl, hv2.symm]
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, hψr⟩ := Manifold.exists_radialSqueeze
    (E := EuclideanSpace ℝ (Fin 3)) (b := 21 / 20) (c := 1) zero_le_one (by norm_num)
  set D := scaleMap ![10, 10, δ / 2]
  set D' := scaleMap ![1 / 10, 1 / 10, 2 / δ]
  have hD' (v : EuclideanSpace ℝ (Fin 3)) : D' (D v) = v := by
    ext i
    rw [scaleMap_apply, scaleMap_apply]
    fin_cases i <;> simp [field]
  have hDD' (v : EuclideanSpace ℝ (Fin 3)) : D (D' v) = v := by
    ext i
    rw [scaleMap_apply, scaleMap_apply]
    fin_cases i <;> simp [field]
  have hD (v : EuclideanSpace ℝ (Fin 3)) : D (ψ v) ∈ neckCoord neckCut '' neckRim := by
    have h3 := pow_lt_pow_left₀ (hψb v) (norm_nonneg _) two_ne_zero
    rw [hnorm] at h3
    refine hδK (mem_cthickening_of_dist_le _ !₂[10 * ψ v 0, 10 * ψ v 1, 0] _ _ ⟨?_, rfl⟩ ?_)
    · rw [mem_closedBall_zero_iff]
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [hnorm]
      change (10 * ψ v 0) ^ 2 + (10 * ψ v 1) ^ 2 + 0 ^ 2 ≤ _
      nlinarith [sq_nonneg (ψ v 2)]
    · rw [dist_eq_norm]
      refine le_of_sq_le_sq ?_ hδ.le
      rw [hnorm]
      change (10 * ψ v 0 - 10 * ψ v 0) ^ 2 + (10 * ψ v 1 - 10 * ψ v 1) ^ 2 +
        (δ / 2 * ψ v 2 - 0) ^ 2 ≤ _
      nlinarith [sq_nonneg (ψ v 0), sq_nonneg (ψ v 1), sq_nonneg δ]
  set κ := fun v => Function.invFunOn (neckCoord neckCut) neckRim (D (ψ v)) with hκ
  have hκ1 (v : EuclideanSpace ℝ (Fin 3)) : κ v ∈ neckRim := Function.invFunOn_mem (hD v)
  have hκ2 (v : EuclideanSpace ℝ (Fin 3)) : neckCoord neckCut (κ v) = D (ψ v) :=
    Function.invFunOn_eq (hD v)
  have hκc : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun v =>
    ContDiffAt.comp v (hinv _ (hD v)) (D.contDiff.comp hψ).contDiffAt
  have hleft (v : EuclideanSpace ℝ (Fin 3)) : σ (D' (neckCoord neckCut (κ v))) = v := by
    rw [hκ2, hD', hσψ]
  have hκ0 : neckCoord neckCut (κ 0) = 0 := by
    obtain ⟨r, -, h3⟩ := hψr 0
    rw [hκ2, h3, smul_zero, map_zero]
  have hψd (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ ≤ 1) : fderiv ℝ ψ v = .id ℝ _ := by
    have h3 : IsClosed {v | fderiv ℝ ψ v = .id ℝ _} :=
      isClosed_eq (hψ.continuous_fderiv (by simp)) continuous_const
    refine closure_minimal (fun w hw => ?_) h3
      (closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero ▸ mem_closedBall_zero_iff.2 hv)
    have h4 : ψ =ᶠ[𝓝 w] id := eventually_of_mem (isOpen_ball.mem_nhds hw) fun x hx =>
      hψ1 x (mem_ball_zero_iff.1 hx).le
    exact h4.fderiv_eq.trans fderiv_id
  refine ⟨κ, hκc, Function.LeftInverse.injective
    (g := fun q => σ (D' (neckCoord neckCut q))) hleft, fun v => ?_, fun v => ?_, ?_, ?_, hκ1,
      fun v hv => ?_, fun q hq h0 h1 => ?_⟩
  · refine Knot.det_fderiv_ne_zero_of_leftInverse (g := fun q => σ (D' (neckCoord neckCut q))) ?_
      (hκc.differentiable (by simp) v) hleft
    refine DifferentiableAt.comp _ ?_ (D'.differentiableAt.comp _ ((hT _).differentiableAt
      (by simp)))
    rw [hκ2, hD']
    exact (hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb v)))).differentiableAt
      (by simp)
  · obtain ⟨r, hr, h3⟩ := hψr v
    have h4 : neckCut (κ v) = δ / 2 * (r * v 2) := by
      have h5 : neckCut (κ v) = D (ψ v) 2 := congrFun (congrArg WithLp.ofLp (hκ2 v)) 2
      rw [h5, h3]
      rfl
    rw [h4, sign_mul, sign_mul, sign_pos (half_pos hδ), sign_pos hr, one_mul, one_mul]
  · have h3 : κ 0 0 * neckFactor (κ 0) = 0 := congrFun (congrArg WithLp.ofLp hκ0) 0
    exact (mul_eq_zero.1 h3).resolve_right (neckFactor_pos_of_mem (hκ1 0)).ne'
  · have h3 : κ 0 1 * neckFactor (κ 0) = 0 := congrFun (congrArg WithLp.ofLp hκ0) 1
    exact (mul_eq_zero.1 h3).resolve_right (neckFactor_pos_of_mem (hκ1 0)).ne'
  · set w := fderiv ℝ κ v (EuclideanSpace.single 2 1)
    have h3 : fderiv ℝ (neckCoord neckCut) (κ v) w = D (EuclideanSpace.single 2 1) := by
      have h4 : neckCoord neckCut ∘ κ = D ∘ ψ := funext hκ2
      have h5 := fderiv_comp v ((hT (κ v)).differentiableAt (by simp))
        (hκc.differentiable (by simp) v)
      rw [h4, fderiv_comp v D.differentiableAt (hψ.differentiable (by simp) v), hψd v hv,
        ContinuousLinearMap.fderiv] at h5
      exact (congrArg (fun L => L (EuclideanSpace.single 2 1)) h5).symm
    have hV := neckLine_two_pos_of_mem (hκ1 v)
    have h4 := smul_eq_smul_neckLine (hn (κ v)) (neckFactor_pos_of_mem (hκ1 v)).ne' (w := w)
      (by rw [h3, scaleMap_apply]; simp) (by rw [h3, scaleMap_apply]; simp)
    have h5 : w = (w 2 / neckLine 1 (κ v) 2) • neckLine 1 (κ v) := by
      rw [div_eq_inv_mul, mul_smul, ← h4, inv_smul_smul₀ hV.ne']
    have h6 : fderiv ℝ neckCut (κ v) w = δ / 2 := by
      have h7 := congrFun (congrArg WithLp.ofLp ((fderiv_neckCoord (hn (κ v)) w).symm.trans h3)) 2
      rw [scaleMap_apply] at h7
      simpa using h7
    rw [h5, map_smul, smul_eq_mul] at h6
    refine ⟨-(w 2 / neckLine 1 (κ v) 2), ?_, by rwa [neg_neg]⟩
    by_contra! h7
    nlinarith [mul_nonneg (neg_nonpos.1 h7) (neg_pos.2 (hneg (hκ1 v))).le]
  · have hqs : q 0 ^ 2 + q 1 ^ 2 ≤ 1 + q 2 ^ 2 := by
      have := neck_le_neckCut q
      rw [hq, neck] at this
      linarith
    have hq0 : 7 / 20 < q 2 := by
      by_contra! h3
      have h4 := pow_le_pow_left₀ h0.le h3 2
      rw [neckCut, neck, Real.smoothTransition.one_of_one_le (by linarith)] at hq
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hqr : q ∈ neckRim := ⟨hq0, by linarith, by nlinarith⟩
    have hv : ‖D' (neckCoord neckCut q)‖ < 1 := by
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      rw [hnorm, scaleMap_apply, scaleMap_apply, scaleMap_apply]
      change (1 / 10 * (q 0 * neckFactor q)) ^ 2 + (1 / 10 * (q 1 * neckFactor q)) ^ 2 +
        (2 / δ * neckCut q) ^ 2 < 1 ^ 2
      have h3 := neckFactor_pos_of_mem hqr
      have h4 : neckFactor q ≤ 597 / 64 - (q 0 ^ 2 + q 1 ^ 2) := by
        rw [neckFactor]
        nlinarith
      have h5 : q 0 ^ 2 + q 1 ^ 2 ≤ 89 / 64 := by nlinarith
      have h6 : 0 ≤ q 0 ^ 2 + q 1 ^ 2 := by positivity
      have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3.le h4 2) h6
      have h8 : (q 0 ^ 2 + q 1 ^ 2) * (597 / 64 - (q 0 ^ 2 + q 1 ^ 2)) ^ 2 < 100 := by
        generalize q 0 ^ 2 + q 1 ^ 2 = a at h5 h6
        nlinarith [mul_nonneg h6 (sub_nonneg.2 h5)]
      rw [hq]
      linarith
    refine ⟨D' (neckCoord neckCut q), mem_ball_zero_iff.2 hv,
      injOn_neckCoord_neckCut (hκ1 _) hqr ?_⟩
    rw [hκ2, hψ1 _ hv.le, hDD']

/-- The determinant of the map which multiplies the coordinates. -/
theorem det_scaleMap (d : Fin 3 → ℝ) : (scaleMap d).det = d 0 * d 1 * d 2 := by
  have h : (scaleMap d : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanLin (Matrix.diagonal d) := by
    ext v i
    simp [scaleMap_apply, Matrix.mulVec_diagonal]
  rw [ContinuousLinearMap.det, h, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin,
    LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]

/-- **The chart at the end of a neck.** A region around the boundary of the end, without its part
far from the disc, has a chart in which the boundary is flat and the lines are vertical. -/
theorem exists_neckChart {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ κ ∧ Function.Injective κ ∧ (∀ v, 0 < (fderiv ℝ κ v).det) ∧
      (∀ v, SignType.sign (neckCut (κ v)) = SignType.sign (v 2)) ∧ κ 0 0 = 0 ∧ κ 0 1 = 0 ∧
      (∀ v, 0 < ε * κ v 2 ∧ |κ v 2| < 3 / 4 ∧ κ v 0 ^ 2 + κ v 1 ^ 2 < 8 / 5) ∧
      (∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
        fderiv ℝ κ v (EuclideanSpace.single 2 1) = -c • neckLine ε (κ v)) ∧
      ∀ q, neckCut q = 0 → 0 < ε * q 2 → |q 2| ≤ 5 / 8 → q ∈ κ '' ball 0 1 := by
  obtain ⟨κ, hκ, hi, hdet, hs, h0, h1, hrim, hline, him⟩ := exists_upperChart
  have hMM := neckMirror_neckMirror hε
  have hM2 (q : EuclideanSpace ℝ (Fin 3)) : neckMirror ε q 2 = ε * q 2 := rfl
  have hM0 (q : EuclideanSpace ℝ (Fin 3)) : neckMirror ε q 0 = q 0 := one_mul _
  have hM1 (q : EuclideanSpace ℝ (Fin 3)) : neckMirror ε q 1 = q 1 := one_mul _
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  obtain ⟨e, he, hpos⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ v, 0 < (fderiv ℝ (neckMirror ε ∘ κ ∘ scaleMap ![e, 1, 1]) v).det := by
    have hd (e : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
        (fderiv ℝ (neckMirror ε ∘ κ ∘ scaleMap ![e, 1, 1]) v).det =
          ε * (fderiv ℝ κ (scaleMap ![e, 1, 1] v)).det * e := by
      have h3 := hκ.differentiable (by simp) (scaleMap ![e, 1, 1] v)
      rw [fderiv_comp v (neckMirror ε).differentiableAt
        (h3.comp v (scaleMap ![e, 1, 1]).differentiableAt), fderiv_comp v h3
          (scaleMap ![e, 1, 1]).differentiableAt, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.fderiv]
      have h4 (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        (A ∘L B).det = A.det * B.det := LinearMap.det_comp _ _
      rw [h4, h4, neckMirror, det_scaleMap, det_scaleMap]
      simp [mul_assoc]
    rcases Knot.forall_det_pos_or_forall_det_neg hκ hdet with h | h
    · exact ⟨ε, hε, fun v => by rw [hd, mul_right_comm, hεε, one_mul]; exact h _⟩
    · refine ⟨-ε, by rcases hε with rfl | rfl <;> simp, fun v => ?_⟩
      rw [hd, mul_neg, mul_right_comm, hεε, one_mul, neg_pos]
      exact h _
  set R := scaleMap ![e, 1, 1]
  have hR2 (v : EuclideanSpace ℝ (Fin 3)) : R v 2 = v 2 := one_mul _
  have hRR (v : EuclideanSpace ℝ (Fin 3)) : R (R v) = v := by
    ext i
    rcases he with rfl | rfl <;> fin_cases i <;> simp [R, scaleMap_apply]
  have hRn (v : EuclideanSpace ℝ (Fin 3)) : ‖R v‖ = ‖v‖ := by
    rcases he with rfl | rfl <;>
      simp [R, scaleMap_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨neckMirror ε ∘ κ ∘ R, (neckMirror ε).contDiff.comp (hκ.comp R.contDiff),
    (Function.LeftInverse.injective hMM).comp (hi.comp (Function.LeftInverse.injective hRR)), hpos,
    fun v => ?_, ?_, ?_, fun v => ?_, fun v hv => ?_, fun q hq hq0 hq1 => ?_⟩
  · rw [Function.comp_apply, neckCut_neckMirror hε, Function.comp_apply, hs, hR2]
  · rw [Function.comp_apply, hM0, Function.comp_apply, map_zero, h0]
  · rw [Function.comp_apply, hM1, Function.comp_apply, map_zero, h1]
  · obtain ⟨h3, h4, h5⟩ := hrim (R v)
    have h6 : 0 < κ (R v) 2 := by linarith
    rw [Function.comp_apply, Function.comp_apply, hM0, hM1, hM2, ← mul_assoc, hεε, one_mul,
      abs_mul, hε1, one_mul, abs_of_pos h6]
    exact ⟨h6, h4, h5⟩
  · obtain ⟨c, hc, h3⟩ := hline (R v) ((hRn v).trans_le hv)
    refine ⟨c, hc, ?_⟩
    have h4 := hκ.differentiable (by simp) (R v)
    have h5 : R (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
      ext i
      fin_cases i <;> simp [R, scaleMap_apply]
    have h6 := neckLine_neckMirror hε (neckMirror ε (κ (R v)))
    rw [hMM] at h6
    rw [fderiv_comp v (neckMirror ε).differentiableAt (h4.comp v R.differentiableAt),
      fderiv_comp v h4 R.differentiableAt, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h5, h3, map_smul, h6, hMM]
    rfl
  · obtain ⟨v, hv, h3⟩ := him (neckMirror ε q) ((neckCut_neckMirror hε q).trans hq) hq0 (by
      rw [hM2, ← abs_of_pos hq0, abs_mul, hε1, one_mul]
      exact hq1)
    refine ⟨R v, mem_ball_zero_iff.2 ((hRn v).trans_lt (mem_ball_zero_iff.1 hv)), ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hRR, h3, hMM]

end FurtherProofs.KuperbergFramed

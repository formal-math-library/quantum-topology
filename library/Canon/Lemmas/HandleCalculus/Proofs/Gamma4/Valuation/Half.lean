/-
One part of a cut sphere, closed off by the standard cap, is again a smooth sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Parts
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.DiscPush
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Sphere
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective

/-!
# Closing off a part by a cap

The part above the neck of a smooth sphere, closed off by the standard cap, has a defining
function made from that of the sphere and that of the cap, and every circle on it separates it:
a circle misses a point of the cap, so it can be swept off the cap, and then it separates the
sphere. So the capped part is the image of the round sphere under a diffeomorphism of space.

## Main results

* `HandleCalculus.Gamma4.exists_definingFunction_half`
* `HandleCalculus.Gamma4.separatedByCircles_half`
* `HandleCalculus.Gamma4.isRoundable_half`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm roundSphere cylinder capBelow capProfile cutBox DefiningFunction
  SeparatedByCircles IsRoundable)

/-! ## The defining function -/

/-- The cap and the wall above it, as zeros of one function. -/
theorem mem_capBelow_or_cylinder_iff {p : ℂ × ℝ} :
    p ∈ capBelow 2 ∪ cylinder (Ici 2) ↔ ‖p.1‖ ^ 2 = capProfile (2 - p.2) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro (h | h)
    · exact h.2
    · rw [Canon.Alexander.capProfile_of_nonpos (by linarith [h.2.out]), h.1, one_pow]
  · rcases le_or_gt p.2 2 with h2 | h2
    · exact Or.inl ⟨h2, h⟩
    · refine Or.inr ⟨?_, h2.le⟩
      rw [Canon.Alexander.capProfile_of_nonpos (by linarith)] at h
      exact (sq_eq_one_iff.1 h).resolve_right fun h' => by linarith [norm_nonneg p.1]

/-- A function which vanishes on the unit wall near a regular point and is negative just inside
grows outwards there. -/
theorem fderiv_radial_pos {v : ℂ × ℝ → ℝ} {p : ℂ × ℝ} (hv : DifferentiableAt ℝ v p)
    (h1 : ‖p.1‖ = 1) (hne : fderiv ℝ v p ≠ 0)
    (hzero : ∀ᶠ q in 𝓝 p, ‖q.1‖ = 1 → v q = 0)
    (hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), v (p + t • (p.1, (0 : ℝ))) < 0) :
    0 < fderiv ℝ v p (p.1, 0) := by
  have hp : v p = 0 := hzero.self_of_nhds h1
  have hd : HasFDerivAt v (fderiv ℝ v p) p := hv.hasFDerivAt
  have hcurve : ∀ (γ : ℝ → ℂ × ℝ) (d : ℂ × ℝ), γ 0 = p → HasDerivAt γ d 0 →
      HasDerivAt (fun t => v (γ t)) (fderiv ℝ v p d) 0 := fun γ d hγ hd' => by
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hd' hγ.symm
  have hvanish : ∀ (γ : ℝ → ℂ × ℝ) (d : ℂ × ℝ), γ 0 = p → HasDerivAt γ d 0 →
      (∀ t, ‖(γ t).1‖ = 1) → fderiv ℝ v p d = 0 := fun γ d hγ hd' hn => by
    refine (hcurve γ d hγ hd').unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hc : Tendsto γ (𝓝 0) (𝓝 p) := hγ ▸ hd'.continuousAt
    filter_upwards [hc.eventually hzero] with t ht
    exact ht (hn t)
  have hline : ∀ d : ℂ × ℝ, HasDerivAt (fun t : ℝ => p + t • d) d 0 := fun d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hvert : fderiv ℝ v p ((0 : ℂ), (1 : ℝ)) = 0 :=
    hvanish _ _ (by simp) (hline _) fun t => by simpa using h1
  have htang : fderiv ℝ v p (Complex.I * p.1, 0) = 0 := by
    refine hvanish (fun t : ℝ => (Complex.exp (t * Complex.I) * p.1, p.2)) _ (by simp) ?_
      fun t => by simp [Complex.norm_exp, h1]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have h := (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const Complex.I).cexp).comp_ofReal
    simpa using h.mul_const p.1
  refine lt_of_le_of_ne ?_ fun h0 => hne (ContinuousLinearMap.ext fun w => ?_)
  · refine ge_of_tendsto (hcurve _ _ (by simp) (hline (p.1, 0))).tendsto_slope_zero_left ?_
    filter_upwards [hneg, self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, zero_smul, add_zero, hp, sub_zero, smul_eq_mul]
    exact (mul_pos_of_neg_of_neg (inv_neg''.2 ht0) ht).le
  · set a := w.1 * (starRingEnd ℂ) p.1 with ha
    have hw : w = a.re • (p.1, (0 : ℝ)) + a.im • (Complex.I * p.1, (0 : ℝ)) +
        w.2 • ((0 : ℂ), (1 : ℝ)) := by
      refine Prod.ext ?_ (by simp)
      have hn : (starRingEnd ℂ) p.1 * p.1 = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Complex.real_smul]
      calc w.1 = a * p.1 := by rw [ha, mul_assoc, hn, mul_one]
        _ = (a.re + a.im * Complex.I) * p.1 := by rw [Complex.re_add_im]
        _ = _ := by ring
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul, ← h0, htang, hvert]
    simp

/-- A function without zeros on a connected set has one sign there. -/
theorem exists_sign {v : ℂ × ℝ → ℝ} (hv : Continuous v) {K : Set (ℂ × ℝ)}
    (hK : IsPreconnected K) (h0 : ∀ p ∈ K, v p ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ p ∈ K, σ * v p < 0 := by
  by_cases h : ∀ p ∈ K, v p < 0
  · exact ⟨1, one_ne_zero, fun p hp => by simpa using h p hp⟩
  · push Not at h
    obtain ⟨p, hp, hp0⟩ := h
    refine ⟨-1, by norm_num, fun q hq => ?_⟩
    by_contra hq0
    rw [neg_one_mul, not_lt, neg_nonneg] at hq0
    obtain ⟨r, hr, hr0⟩ := hK.intermediate_value hq hp hv.continuousOn ⟨hq0, hp0⟩
    exact h0 r hr hr0

/-- The annulus around the unit disc is connected. -/
theorem isPreconnected_annulus {r : ℝ} (I : Set ℝ) (hI : Convex ℝ I) :
    IsPreconnected {p : ℂ × ℝ | 1 < ‖p.1‖ ∧ ‖p.1‖ < r ∧ p.2 ∈ I} := by
  have h : {p : ℂ × ℝ | 1 < ‖p.1‖ ∧ ‖p.1‖ < r ∧ p.2 ∈ I} =
      (fun q : (ℝ × ℂ) × ℝ => (q.1.1 • q.1.2, q.2)) ''
        ((Ioo 1 r ×ˢ sphere (0 : ℂ) 1) ×ˢ I) := by
    ext ⟨x, z⟩
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨((‖x‖, ‖x‖⁻¹ • x), z), ⟨⟨⟨h1, h2⟩, ?_⟩, h3⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by simpa using (one_pos.trans h1).ne')]
    · simp only [smul_smul, mul_inv_cancel₀ (show ‖x‖ ≠ 0 by simpa using (one_pos.trans h1).ne'),
        one_smul]
    · rintro ⟨⟨⟨t, y⟩, z'⟩, ⟨⟨⟨ht1, ht2⟩, hy⟩, hz⟩, he⟩
      rw [mem_sphere_zero_iff_norm] at hy
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t), hy, mul_one]
      exact ⟨ht1, ht2, hz⟩
  rw [h]
  exact ((isPreconnected_Ioo.prod (isConnected_sphere (by
    rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).isPreconnected).prod
      hI.isPreconnected).image _ (by fun_prop : Continuous _).continuousOn

/-- The cut-off for the blend: zero where the cap is, one away from it. -/
def blendWeight (κ : ℝ) (p : ℂ × ℝ) : ℝ :=
  1 - Real.smoothTransition (((1 + κ / 2) ^ 2 - ‖p.1‖ ^ 2) /
      ((1 + κ / 2) ^ 2 - (1 + κ / 4) ^ 2)) *
    (Real.smoothTransition (4 - p.2) * Real.smoothTransition (p.2 + 2))

/-- The properties of the cut-off. -/
theorem blendWeight_spec {κ : ℝ} (hκ : 0 < κ) :
    ContDiff ℝ ∞ (blendWeight κ) ∧ (∀ p, blendWeight κ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + κ / 4 → p.2 ∈ Icc (-1) 3 → blendWeight κ p = 0) ∧
      ∀ p : ℂ × ℝ, p ∉ closedBall (0 : ℂ) (1 + κ / 2) ×ˢ Icc (-2 : ℝ) 4 → blendWeight κ p = 1 := by
  have hd : 0 < (1 + κ / 2) ^ 2 - (1 + κ / 4) ^ 2 := by nlinarith
  refine ⟨?_, fun p => ?_, fun p h1 h2 => ?_, fun p hp => ?_⟩
  · exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).div_const _)).mul
      ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_snd.add contDiff_const))))
  · have h := fun x => And.intro (Real.smoothTransition.nonneg x) (Real.smoothTransition.le_one x)
    refine ⟨sub_nonneg.2 (mul_le_one₀ (h _).2 (mul_nonneg (h _).1 (h _).1)
      (mul_le_one₀ (h _).2 (h _).1 (h _).2)), sub_le_self _ ?_⟩
    exact mul_nonneg (h _).1 (mul_nonneg (h _).1 (h _).1)
  · rw [blendWeight, Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.one_of_one_le (by linarith [h2.2]),
      Real.smoothTransition.one_of_one_le (by linarith [h2.1])]
    · ring
    · rw [le_div_iff₀ hd, one_mul]
      nlinarith [norm_nonneg p.1]
  · rw [mem_prod, mem_closedBall_zero_iff, mem_Icc, not_and_or, not_and_or, not_le, not_le,
      not_le] at hp
    rw [blendWeight]
    rcases hp with h | h | h
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [norm_nonneg p.1]) hd.le)]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos (show p.2 + 2 ≤ 0 by linarith)]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos (show 4 - p.2 ≤ 0 by linarith)]
      ring

/-- The function of the cap has nonzero differential on the cap. -/
theorem fderiv_capFun_ne_zero {p : ℂ × ℝ}
    (h : ‖p.1‖ ^ 2 = capProfile (2 - p.2)) :
    fderiv ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - capProfile (2 - q.2)) p ≠ 0 := fun h0 => by
  have hd : DifferentiableAt ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - capProfile (2 - q.2)) p :=
    ((((contDiff_norm_sq ℝ).comp contDiff_fst).sub (Canon.Alexander.contDiff_capProfile.comp
      (contDiff_const.sub contDiff_snd))).differentiable (by simp) p :)
  have hcurve : ∀ (γ : ℝ → ℂ × ℝ) (d : ℂ × ℝ), γ 0 = p → HasDerivAt γ d 0 →
      HasDerivAt (fun t => ‖(γ t).1‖ ^ 2 - capProfile (2 - (γ t).2)) 0 0 := fun γ d hγ hd' => by
    have h' := hd.hasFDerivAt
    rw [h0, ← hγ] at h'
    simpa [Function.comp_def] using h'.comp_hasDerivAt (0 : ℝ) hd'
  by_cases hx : p.1 = 0
  · have hz : 0 < 2 - p.2 := by
      by_contra hle
      rw [Canon.Alexander.capProfile_of_nonpos (not_lt.1 hle), hx] at h
      simp at h
    have h1 := hcurve (fun t => (p.1, p.2 + t)) _ (by simp)
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2))
    have hc : HasDerivAt (fun t : ℝ => 2 - (p.2 + t)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.2).const_sub 2
    have hq : HasDerivAt capProfile (deriv capProfile (2 - p.2)) (2 - (p.2 + 0)) := by
      simpa using
        (Canon.Alexander.contDiff_capProfile.differentiable (by simp) (2 - p.2)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => ‖p.1‖ ^ 2 - capProfile (2 - (p.2 + t)))
        (-(deriv capProfile (2 - p.2) * -1)) 0 := (hq.comp (0 : ℝ) hc).const_sub _
    linarith [h1.unique h2, Canon.Alexander.deriv_capProfile_neg hz]
  · have h1 := hcurve (fun t => ((1 + t) • p.1, p.2)) _ (by simp)
      ((((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const p.1).prodMk (hasDerivAt_const _ _))
    have h2 : HasDerivAt (fun t : ℝ => ‖(1 + t) • p.1‖ ^ 2 - capProfile (2 - p.2))
        (2 * ‖p.1‖ ^ 2) 0 := by
      simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖p.1‖ ^ 2)).sub_const
        (capProfile (2 - p.2))
    nlinarith [h1.unique h2, norm_pos_iff.2 hx]

/-- Near the wall a function of the sphere has, up to a constant factor, the sign of the squared
radius less one and grows outwards. -/
theorem exists_signed_wall {S : Set (ℂ × ℝ)} {u : ℂ × ℝ → ℝ} {κ : ℝ}
    (hu : ContDiff ℝ ∞ u) (huS : ∀ p, p ∈ S ↔ u p = 0) (hu' : ∀ p ∈ S, fderiv ℝ u p ≠ 0)
    (hκ : 0 < κ)
    (hwall : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + κ → p.2 ∈ Icc (-5) 5 → (p ∈ S ↔ ‖p.1‖ = 1)) :
    ∃ σ : ℝ, σ ≠ 0 ∧ (∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-5 : ℝ) 5, σ * u p < 0) ∧
      (∀ p : ℂ × ℝ, 1 < ‖p.1‖ → ‖p.1‖ < 1 + κ → p.2 ∈ Ioo (-5) 5 → 0 < σ * u p) ∧
      ∀ p : ℂ × ℝ, ‖p.1‖ = 1 → p.2 ∈ Ioo (-5) 5 →
        0 < fderiv ℝ (fun q => σ * u q) p (p.1, 0) := by
  have hKpre : IsPreconnected (ball (0 : ℂ) 1 ×ˢ Ioo (-5 : ℝ) 5) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.prod isPreconnected_Ioo
  obtain ⟨σ, hσ, hneg⟩ := exists_sign hu.continuous hKpre fun p hp h => by
      have := (hwall p (by linarith [mem_ball_zero_iff.1 hp.1]) (Ioo_subset_Icc_self hp.2)).1
        ((huS p).2 h)
      linarith [mem_ball_zero_iff.1 hp.1]
  refine ⟨σ, hσ, ?_⟩
  set v : ℂ × ℝ → ℝ := fun p => σ * u p
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul hu
  have hvd : ∀ p, fderiv ℝ v p = σ • fderiv ℝ u p := fun p =>
    fderiv_const_mul (hu.differentiable (by simp) p) σ
  have hv0 : ∀ p, v p = 0 ↔ p ∈ S := fun p => by simp [v, hσ, huS]
  have hrad : ∀ p : ℂ × ℝ, ‖p.1‖ = 1 → p.2 ∈ Ioo (-5) 5 → 0 < fderiv ℝ v p (p.1, 0) := by
    intro p h1 h2
    refine fderiv_radial_pos (hv.differentiable (by simp) p) h1 ?_ ?_ ?_
    · rw [hvd]
      exact smul_ne_zero hσ (hu' p ((hwall p (by linarith) (Ioo_subset_Icc_self h2)).2 h1))
    · filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds (show p ∈ ball (0 : ℂ) (1 + κ) ×ˢ
        Ioo (-5 : ℝ) 5 from ⟨by rw [mem_ball_zero_iff]; linarith, h2⟩)] with q hq hq1
      exact (hv0 q).2 ((hwall q (by linarith) (Ioo_subset_Icc_self hq.2)).2 hq1)
    · filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      refine hneg _ ⟨?_, by simpa using h2⟩
      rw [mem_ball_zero_iff]
      show ‖p.1 + t • p.1‖ < 1
      rw [show p.1 + t • p.1 = (1 + t) • p.1 by rw [add_smul, one_smul], norm_smul, h1, mul_one,
        Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
  have hout : ∀ p : ℂ × ℝ, 1 < ‖p.1‖ → ‖p.1‖ < 1 + κ → p.2 ∈ Ioo (-5) 5 → 0 < v p := by
    obtain ⟨τ, hτ, hτ'⟩ := exists_sign hv.continuous (isPreconnected_annulus (r := 1 + κ)
      (Ioo (-5) 5) (convex_Ioo _ _)) fun p hp h => by
        linarith [(hwall p hp.2.1.le (Ioo_subset_Icc_self hp.2.2)).1 ((hv0 p).1 h), hp.1]
    have hd : 0 < fderiv ℝ v ((1 : ℂ), (0 : ℝ)) ((1 : ℂ), (0 : ℝ)) :=
      hrad ((1 : ℂ), (0 : ℝ)) (by simp) (by norm_num)
    have hline : HasDerivAt (fun t : ℝ => v (((1 : ℂ), (0 : ℝ)) + t • ((1 : ℂ), (0 : ℝ))))
        (fderiv ℝ v (1, 0) (1, 0)) 0 := by
      have hcl : HasDerivAt (fun t : ℝ => ((1 : ℂ), (0 : ℝ)) + t • ((1 : ℂ), (0 : ℝ)))
          ((1 : ℂ), (0 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℂ), (0 : ℝ))).const_add ((1 : ℂ), (0
            : ℝ))
      exact (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcl (by simp)
    obtain ⟨t, ⟨ht0, htκ⟩, hpos⟩ : ∃ t : ℝ, t ∈ Ioo 0 κ ∧
        0 < v (((1 : ℂ), (0 : ℝ)) + t • ((1 : ℂ), (0 : ℝ))) := by
      have h1 := hline.tendsto_slope_zero_right.eventually_const_lt hd
      obtain ⟨t, ht, h2⟩ :=
        ((eventually_of_mem (Ioo_mem_nhdsGT hκ) fun t ht => ht).and h1).exists
      refine ⟨t, ht, ?_⟩
      have hv10 : v ((1 : ℂ), (0 : ℝ)) = 0 :=
        (hv0 _).2 ((hwall _ (by simp [hκ.le]) (by norm_num)).2 (by simp))
      simp only [zero_add, zero_smul, add_zero, hv10, sub_zero, smul_eq_mul] at h2
      exact pos_of_mul_pos_right h2 (inv_nonneg.2 ht.1.le)
    intro p h1 h2 h3
    have hp := hτ' p ⟨h1, h2, h3⟩
    have ht := hτ' _ (show ((1 : ℂ), (0 : ℝ)) + t • ((1 : ℂ), (0 : ℝ)) ∈
        {q : ℂ × ℝ | 1 < ‖q.1‖ ∧ ‖q.1‖ < 1 + κ ∧ q.2 ∈ Ioo (-5) 5} by
      refine ⟨?_, ?_, by norm_num⟩ <;>
        (simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, mul_one]
         rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
           Real.norm_of_nonneg (by linarith)]
         linarith))
    have hτneg : τ < 0 := by nlinarith
    nlinarith
  exact ⟨hneg, hout, hrad⟩

/-- **A defining function of the capped part.** -/
theorem exists_definingFunction_half {S P Q : Set (ℂ × ℝ)} {u : ℂ × ℝ → ℝ} {κ : ℝ}
    (hu : ContDiff ℝ ∞ u) (huS : ∀ p, p ∈ S ↔ u p = 0) (hu' : ∀ p ∈ S, fderiv ℝ u p ≠ 0)
    (hκ : 0 < κ) (hQ : IsCompact Q) (hPQ : Disjoint P Q)
    (hPb : P ∩ cutBox κ = cylinder (Icc 2 5)) (hbox : S ∩ cutBox κ = cylinder (Icc (-5) 5))
    (he : S = P ∪ cylinder (Icc (-2) 2) ∪ Q) :
    Nonempty (DefiningFunction (P ∪ capBelow 2)) := by
  have hwall : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + κ → p.2 ∈ Icc (-5) 5 → (p ∈ S ↔ ‖p.1‖ = 1) :=
    fun p h1 h2 => by
      have hb : p ∈ cutBox κ := ⟨mem_closedBall_zero_iff.2 h1, h2⟩
      exact ⟨fun hp => (hbox ▸ ⟨hp, hb⟩ : p ∈ cylinder (Icc (-5) 5)).1,
        fun h => ((hbox.symm ▸ ⟨h, h2⟩ : p ∈ S ∩ cutBox κ)).1⟩
  obtain ⟨σ, hσ, hneg, hout, hrad⟩ := exists_signed_wall hu huS hu' hκ hwall
  set v : ℂ × ℝ → ℝ := fun p => σ * u p
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul hu
  have hvd : ∀ p, fderiv ℝ v p = σ • fderiv ℝ u p := fun p =>
    fderiv_const_mul (hu.differentiable (by simp) p) σ
  have hv0 : ∀ p, v p = 0 ↔ p ∈ S := fun p => by simp [v, hσ, huS]
  obtain ⟨hμ, hμI, hμ0, hμ1⟩ := blendWeight_spec hκ
  set g : ℂ × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 - capProfile (2 - p.2)
  have hg : ContDiff ℝ ∞ g := ((contDiff_norm_sq ℝ).comp contDiff_fst).sub
    (Canon.Alexander.contDiff_capProfile.comp (contDiff_const.sub contDiff_snd))
  set F : ℂ × ℝ → ℝ := fun p => blendWeight κ p * v p + (1 - blendWeight κ p) * g p
  have hF : ContDiff ℝ ∞ F := (hμ.mul hv).add ((contDiff_const.sub hμ).mul hg)
  set O₁ : Set (ℂ × ℝ) := (closedBall 0 (1 + κ / 2) ×ˢ Icc (-2) 4 ∪ Q ∪ cylinder (Icc (-2) 2))ᶜ
  set O₂ : Set (ℂ × ℝ) := ball 0 (1 + κ) ×ˢ Ioo 0 5
  have hO₁ : IsOpen O₁ := (((isClosed_closedBall.prod isClosed_Icc).union hQ.isClosed).union
    (isCompact_cylinder _ _).isClosed).isOpen_compl
  have hO₂ : IsOpen O₂ := isOpen_ball.prod isOpen_Ioo
  have hT2 : ∀ p ∈ O₂, p ∈ P ∪ capBelow 2 ↔ g p = 0 := fun p hp => by
    have hg0 : g p = 0 ↔ p ∈ capBelow 2 ∪ cylinder (Ici 2) :=
      sub_eq_zero.trans mem_capBelow_or_cylinder_iff.symm
    have hb : p ∈ cutBox κ :=
      ⟨ball_subset_closedBall hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    rw [hg0]
    constructor
    · rintro (h | h)
      · obtain ⟨h1, h2⟩ : p ∈ cylinder (Icc 2 5) := hPb ▸ ⟨h, hb⟩
        exact Or.inr ⟨h1, h2.1⟩
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (hPb.symm ▸ ⟨h.1, h.2, hp.2.2.le⟩ : p ∈ P ∩ cutBox κ).1
  have hF2 : ∀ p ∈ O₂, F p = 0 ↔ g p = 0 := fun p hp => by
    have hp1 := mem_ball_zero_iff.1 hp.1
    have hp2 : p.2 ∈ Ioo (-5) 5 := ⟨by linarith [hp.2.1], hp.2.2⟩
    obtain ⟨hμl, hμu⟩ := hμI p
    rcases lt_trichotomy ‖p.1‖ 1 with h | h | h
    · rcases lt_or_ge p.2 2 with hz | hz
      · simp [F, hμ0 p (by linarith) ⟨by linarith [hp.2.1], by linarith⟩]
      · have h1 : v p < 0 := hneg p ⟨mem_ball_zero_iff.2 h, hp2⟩
        have h2 : g p < 0 := by
          simp only [g, Canon.Alexander.capProfile_of_nonpos (show 2 - p.2 ≤ 0 by linarith)]
          nlinarith [norm_nonneg p.1]
        refine iff_of_false (fun h0 => ?_) h2.ne
        simp only [F] at h0
        rcases hμl.eq_or_lt with hw | hw
        · rw [← hw] at h0; linarith
        · nlinarith [mul_neg_of_pos_of_neg hw h1, mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.2 hμu) h2.le]
    · rcases lt_or_ge p.2 2 with hz | hz
      · simp [F, hμ0 p (by linarith) ⟨by linarith [hp.2.1], by linarith⟩]
      · have h1 : v p = 0 := (hv0 p).2 ((hwall p (by linarith) (Ioo_subset_Icc_self hp2)).2 h)
        have h2 : g p = 0 := by
          simp [g, Canon.Alexander.capProfile_of_nonpos (show 2 - p.2 ≤ 0 by linarith), h]
        simp [F, h1, h2]
    · have h1 : 0 < v p := hout p h hp1 hp2
      have h2 : 0 < g p := by
        simp only [g]
        nlinarith [Canon.Alexander.capProfile_le_one (2 - p.2)]
      refine iff_of_false (fun h0 => ?_) h2.ne'
      simp only [F] at h0
      rcases hμl.eq_or_lt with hw | hw
      · rw [← hw] at h0; linarith
      · nlinarith [mul_pos hw h1, mul_nonneg (sub_nonneg.2 hμu) h2.le]
  have hF1 : ∀ p ∈ O₁, F =ᶠ[𝓝 p] v := fun p hp => by
    filter_upwards [hO₁.mem_nhds hp] with q hq
    simp [F, hμ1 q fun h => hq (Or.inl (Or.inl h))]
  refine ⟨⟨F, O₁ ∪ O₂, hO₁.union hO₂, fun p hp => ?_, hF.contDiffOn, fun p hp => ?_, fun p hp =>
      ?_⟩⟩
  · by_cases hb : p ∈ closedBall (0 : ℂ) (1 + κ / 2) ×ˢ Icc (-2 : ℝ) 4
    · right
      rcases hp with hp | hp
      · obtain ⟨-, h2⟩ : p ∈ cylinder (Icc 2 5) := hPb ▸ ⟨hp, ⟨closedBall_subset_closedBall
          (by linarith) hb.1, by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
        exact ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hb.1]),
          by linarith [h2.1], by linarith [hb.2.2]⟩
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hp
        exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith [h1.1], by linarith [h1.2]⟩
    · rcases hp with hp | hp
      · by_cases hc : p ∈ cylinder (Icc (-2) 2)
        · exact absurd ⟨mem_closedBall_zero_iff.2 (by linarith [hc.1]),
            hc.2.1, by linarith [hc.2.2]⟩ hb
        · exact Or.inl fun h => h.elim (fun h => h.elim hb fun h => disjoint_left.1 hPQ hp h) hc
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hp
        exact absurd ⟨mem_closedBall_zero_iff.2 (by linarith), by linarith [h1.1],
          by linarith [h1.2]⟩ hb
  · rcases hp with hp | hp
    · rw [(hF1 p hp).eq_of_nhds, hv0, he]
      refine ⟨fun h => h.elim (fun h => Or.inl (Or.inl h)) fun h => ?_, fun h => ?_⟩
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds h
        exact absurd (Or.inl (Or.inl ⟨mem_closedBall_zero_iff.2 (by linarith), by linarith [h1.1],
          by linarith [h1.2]⟩)) hp
      · rcases h with (h | h) | h
        · exact Or.inl h
        · exact absurd (Or.inr h) hp
        · exact absurd (Or.inl (Or.inr h)) hp
    · rw [hF2 p hp, hT2 p hp]
  · by_cases hp1 : p ∈ O₁
    · rw [(hF1 p hp1).fderiv_eq, hvd]
      refine smul_ne_zero hσ (hu' p ?_)
      rw [he]
      rcases hp with h | h
      · exact Or.inl (Or.inl h)
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds h
        exact absurd (Or.inl (Or.inl ⟨mem_closedBall_zero_iff.2 (by linarith), by linarith [h1.1],
          by linarith [h1.2]⟩)) hp1
    · have hp2 : p ∈ O₂ := by
        simp only [O₁, mem_compl_iff, not_not] at hp1
        rcases hp with h | h
        · rcases hp1 with (h' | h') | h'
          · obtain ⟨-, h2⟩ : p ∈ cylinder (Icc 2 5) := hPb ▸ ⟨h, ⟨closedBall_subset_closedBall
              (by linarith) h'.1, by linarith [h'.2.1], by linarith [h'.2.2]⟩⟩
            exact ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 h'.1]),
              by linarith [h2.1], by linarith [h'.2.2]⟩
          · exact absurd h' (disjoint_left.1 hPQ h)
          · obtain ⟨-, h2⟩ : p ∈ cylinder (Icc 2 5) := hPb ▸ ⟨h, cylinder_subset_cutBox hκ.le
              (Icc_subset_Icc (by norm_num) (by norm_num)) h'⟩
            exact ⟨mem_ball_zero_iff.2 (by linarith [h'.1]), by linarith [h2.1],
              by linarith [h'.2.2]⟩
        · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds h
          exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith [h1.1], by linarith [h1.2]⟩
      have hg0 : g p = 0 := (hT2 p hp2).1 hp
      intro hd0
      by_cases hz : p.2 ≤ 2
      · have hn : ‖p.1‖ ≤ 1 := by
          have := sub_eq_zero.1 hg0
          nlinarith [Canon.Alexander.capProfile_le_one (2 - p.2), norm_nonneg p.1]
        have hev : F =ᶠ[𝓝 p] g := by
          filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds (show p ∈ ball (0 : ℂ) (1 + κ / 4)
            ×ˢ Ioo (-1 : ℝ) 3 from ⟨mem_ball_zero_iff.2 (by linarith),
              by linarith [hp2.2.1], by linarith⟩)] with q hq
          simp [F, hμ0 q (mem_ball_zero_iff.1 hq.1).le (Ioo_subset_Icc_self hq.2)]
        exact fderiv_capFun_ne_zero (sub_eq_zero.1 hg0) ((hev.fderiv_eq (𝕜 := ℝ)).symm.trans hd0)
      · push Not at hz
        have h1 : ‖p.1‖ = 1 := by
          rcases mem_capBelow_or_cylinder_iff.2 (sub_eq_zero.1 hg0) with h | h
          · linarith [h.1]
          · exact h.1
        have hp5 : p.2 ∈ Ioo (-5) 5 := ⟨by linarith, hp2.2.2⟩
        have hv0' : v p = 0 := (hv0 p).2 ((hwall p (by linarith) (Ioo_subset_Icc_self hp5)).2 h1)
        have hsum : fderiv ℝ F p =
            blendWeight κ p • fderiv ℝ v p + (1 - blendWeight κ p) • fderiv ℝ g p := by
          have hd := ((hμ.differentiable (by simp) p).hasFDerivAt.fun_mul
            (hv.differentiable (by simp) p).hasFDerivAt).fun_add
            (((hμ.differentiable (by simp) p).hasFDerivAt.const_sub 1).fun_mul
            (hg.differentiable (by simp) p).hasFDerivAt)
          rw [show F = fun q => blendWeight κ q * v q + (1 - blendWeight κ q) * g q from rfl,
            hd.fderiv, hv0', hg0]
          simp
        have hgr : fderiv ℝ g p (p.1, 0) = 2 := by
          have h2 : HasDerivAt (fun t : ℝ => g (p + t • (p.1, (0 : ℝ)))) 2 0 := by
            have e : (fun t : ℝ => g (p + t • (p.1, (0 : ℝ)))) =
                fun t => (1 + t) ^ 2 - capProfile (2 - p.2) := by
              funext t
              simp only [g, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
                add_zero]
              rw [show p.1 + t • p.1 = (1 + t) • p.1 by rw [add_smul, one_smul], norm_smul, h1,
                mul_one, Real.norm_eq_abs, sq_abs]
            rw [e]
            simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const
              (capProfile (2 - p.2))
          have hc : HasDerivAt (fun t : ℝ => p + t • (p.1, (0 : ℝ))) (p.1, (0 : ℝ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p.1, (0 : ℝ))).const_add p
          exact ((hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
            (by simp)).unique h2
        have h0 := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L (p.1, 0)) hd0
        simp only [hsum, add_apply, smul_apply, hgr,
          zero_apply, smul_eq_mul] at h0
        obtain ⟨hμl, hμu⟩ := hμI p
        rcases hμl.eq_or_lt with hw | hw
        · rw [← hw] at h0; linarith
        · nlinarith [mul_pos hw (hrad p h1 hp5)]

/-! ## Circles on the capped part -/

/-- The capped end of a part, flattened onto the disc of radius two. -/
def discCoord (p : ℂ × ℝ) : ℂ :=
  max 1 (1 + (p.2 - 2) / 3) • p.1

/-- The flattening is a bijection of the capped end onto the disc. -/
theorem discCoord_spec :
    InjOn discCoord (capBelow 2 ∪ cylinder (Icc 2 5)) ∧
      discCoord '' (capBelow 2 ∪ cylinder (Icc 2 5)) = closedBall 0 2 ∧
      (∀ p ∈ capBelow 2, ‖discCoord p‖ ≤ 1) ∧
      ∀ p ∈ cylinder (Icc 2 5), ‖discCoord p‖ = 1 + (p.2 - 2) / 3 := by
  have hanti : StrictAntiOn capProfile (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      Canon.Alexander.contDiff_capProfile.continuous.continuousOn fun z hz => ?_
    rw [interior_Ici] at hz
    exact Canon.Alexander.deriv_capProfile_neg hz
  have hcap : ∀ p ∈ capBelow 2, discCoord p = p.1 := fun p hp => by
    rw [discCoord, max_eq_left (by linarith [hp.1]), one_smul]
  have hcapn : ∀ p ∈ capBelow 2, ‖discCoord p‖ ≤ 1 := fun p hp => by
    rw [hcap p hp]; exact (Canon.Alexander.mem_capBelow_bounds hp).2
  have hcyl : ∀ p ∈ cylinder (Icc 2 5), ‖discCoord p‖ = 1 + (p.2 - 2) / 3 := fun p hp => by
    rw [discCoord, max_eq_right (by linarith [hp.2.1]), norm_smul, hp.1, mul_one,
      Real.norm_of_nonneg (by linarith [hp.2.1])]
  refine ⟨fun p hp q hq he => ?_, Subset.antisymm ?_ (fun w hw => ?_), hcapn, hcyl⟩
  · rcases hp with hp | hp <;> rcases hq with hq | hq
    · rw [hcap p hp, hcap q hq] at he
      refine Prod.ext he ?_
      have := hanti.injOn (show 2 - p.2 ∈ Ici (0 : ℝ) by simp; exact hp.1)
        (show 2 - q.2 ∈ Ici (0 : ℝ) by simp; exact hq.1) (by rw [← hp.2, ← hq.2, he])
      linarith
    · have hz : q.2 = 2 := by
        linarith [hcapn p hp, hcyl q hq, congrArg norm he, hq.2.1]
      have he' : p.1 = q.1 := by
        rw [hcap p hp, discCoord, max_eq_left (by linarith), one_smul] at he
        exact he
      refine Prod.ext he' ?_
      have := hanti.injOn (show 2 - p.2 ∈ Ici (0 : ℝ) by simp; exact hp.1)
        (self_mem_Ici) (by
          rw [← hp.2, Canon.Alexander.capProfile_of_nonpos le_rfl, he', hq.1, one_pow])
      linarith
    · have hz : p.2 = 2 := by
        linarith [hcapn q hq, hcyl p hp, congrArg norm he, hp.2.1]
      have he' : p.1 = q.1 := by
        rw [hcap q hq, discCoord, max_eq_left (by linarith), one_smul] at he
        exact he
      refine Prod.ext he' ?_
      have := hanti.injOn (show 2 - q.2 ∈ Ici (0 : ℝ) by simp; exact hq.1)
        (self_mem_Ici) (by
          rw [← hq.2, Canon.Alexander.capProfile_of_nonpos le_rfl, ← he', hp.1, one_pow])
      linarith
    · have hz : p.2 = q.2 := by linarith [hcyl p hp, hcyl q hq, congrArg norm he]
      rw [discCoord, discCoord, hz] at he
      exact Prod.ext (smul_right_injective ℂ (by positivity : max (1 : ℝ) (1 + (q.2 - 2) / 3) ≠ 0)
        he) hz
  · rintro _ ⟨p, hp | hp, rfl⟩ <;> rw [mem_closedBall_zero_iff]
    · linarith [hcapn p hp]
    · linarith [hcyl p hp, hp.2.2]
  · rw [mem_closedBall_zero_iff] at hw
    rcases le_or_gt ‖w‖ 1 with h | h
    · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' zero_le_one
        Canon.Alexander.contDiff_capProfile.continuous.continuousOn
        (show ‖w‖ ^ 2 ∈ Icc (capProfile 1) (capProfile 0) by
          rw [Canon.Alexander.capProfile_of_nonpos le_rfl, Canon.Alexander.capProfile_eq_mul 1]
          exact ⟨by simp, by nlinarith [norm_nonneg w]⟩)
      have hp : ((w, 2 - t) : ℂ × ℝ) ∈ capBelow 2 := ⟨by linarith [ht.1], by simp [hte]⟩
      exact ⟨_, Or.inl hp, hcap _ hp⟩
    · refine ⟨(‖w‖⁻¹ • w, 2 + 3 * (‖w‖ - 1)), Or.inr ⟨?_, by linarith, by linarith⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      · rw [discCoord, show (1 : ℝ) + (2 + 3 * (‖w‖ - 1) - 2) / 3 = ‖w‖ by ring,
          max_eq_right h.le, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]

/-- A circle leaves out a point of the inner disc of the capped end. -/
theorem exists_not_mem_circle {γ : ℂ → ℂ × ℝ} (hγ : ContinuousOn γ (sphere 0 1))
    (hinj : InjOn γ (sphere 0 1)) :
    ∃ p ∈ capBelow 2 ∪ cylinder (Icc 2 5), ‖discCoord p‖ < 1 ∧ p ∉ γ '' sphere 0 1 := by
  obtain ⟨hDinj, hDimg, -, -⟩ := discCoord_spec
  set D := capBelow 2 ∪ cylinder (Icc 2 5)
  have : CompactSpace D := isCompact_iff_compactSpace.1
    ((Canon.Alexander.Slicing.isCompact_capBelow 2).union (isCompact_cylinder 2 5))
  have hdc : Continuous discCoord := by unfold discCoord; fun_prop
  by_contra! hall
  let a : Circle → ℂ × ℝ := fun z => γ z
  have hcirc : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  have hac : Continuous a := hγ.comp_continuous continuous_subtype_val hcirc
  have hai : Injective a := fun z w e => Subtype.ext (hinj (hcirc z) (hcirc w) e)
  let e := (hac.isClosedEmbedding hai).isEmbedding.toHomeomorph
  have hrng : range a = γ '' sphere 0 1 := by
    ext p
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hcirc z, hz⟩,
      fun ⟨w, hw, hwp⟩ => ⟨⟨w, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩, hwp⟩⟩
  let π : D ≃ discCoord '' D := Equiv.Set.imageOfInjOn discCoord D hDinj
  let π' : D ≃ₜ discCoord '' D := Continuous.homeoOfEquivCompactToT2
    (f := π) ((hdc.comp continuous_subtype_val).subtype_mk _)
  have hhalf : ∀ z : Circle, (1 / 2 : ℝ) • (z : ℂ) ∈ discCoord '' D := fun z => by
    rw [hDimg, mem_closedBall_zero_iff, norm_smul, Circle.norm_coe]; norm_num
  have hback : ∀ w : discCoord '' D, discCoord (π'.symm w : ℂ × ℝ) = w := fun w =>
    congrArg Subtype.val (π'.apply_symm_apply w)
  have hr : ∀ w : discCoord '' D, ‖(w : ℂ)‖ < 1 → (π'.symm w : ℂ × ℝ) ∈ range a := fun w hw =>
    hrng ▸ hall _ (π'.symm w).2 (by rwa [hback])
  let k : Circle → Circle := fun z => e.symm
    ⟨_, hr ⟨_, hhalf z⟩ (by rw [norm_smul, Circle.norm_coe]; norm_num)⟩
  have hk : ∀ z, a (k z) = π'.symm ⟨_, hhalf z⟩ := fun z =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hkc : Continuous k := e.symm.continuous.comp (Continuous.subtype_mk
    (continuous_subtype_val.comp (π'.symm.continuous.comp
      (Continuous.subtype_mk ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_subtype_val)
          _)))
    _)
  have hki : Injective k := fun z w hzw => by
    have h := congrArg discCoord ((hk z).symm.trans (hzw ▸ hk w))
    rw [hback, hback] at h
    exact Subtype.ext (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)
  have h0 : (0 : ℂ) ∈ discCoord '' D := by rw [hDimg]; simp
  obtain ⟨u, hu⟩ := hr ⟨0, h0⟩ (by simp)
  obtain ⟨z, hz⟩ := Canon.surjective_of_injective_circle (h := k) hkc hki u
  rw [← hz, hk] at hu
  have h := congrArg discCoord hu
  rw [hback, hback] at h
  simp only [smul_eq_zero] at h
  rcases h with h | h
  · norm_num at h
  · exact Circle.coe_ne_zero z h

/-- **Every circle on the capped part separates it.** -/
theorem separatedByCircles_half {S P Q : Set (ℂ × ℝ)} {κ : ℝ} (hsep : SeparatedByCircles S)
    (hκ : 0 < κ) (hP : IsCompact P) (hPQ : Disjoint P Q)
    (hPb : P ∩ cutBox κ = cylinder (Icc 2 5)) (hQb : Q ∩ cutBox κ = cylinder (Icc (-5) (-2)))
    (hQc : IsPreconnected Q) (he : S = P ∪ cylinder (Icc (-2) 2) ∪ Q) :
    SeparatedByCircles (P ∪ capBelow 2) := by
  intro γ hγ hinj hsub hpre
  obtain ⟨hDinj, hDimg, hcapn, hcyln⟩ := discCoord_spec
  set D := capBelow 2 ∪ cylinder (Icc 2 5) with hDdef
  have hDc : IsCompact D :=
    (Canon.Alexander.Slicing.isCompact_capBelow 2).union (isCompact_cylinder 2 5)
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  have hdc : Continuous discCoord := by unfold discCoord; fun_prop
  let π : D ≃ discCoord '' D := Equiv.Set.imageOfInjOn discCoord D hDinj
  let π' : D ≃ₜ discCoord '' D := Continuous.homeoOfEquivCompactToT2
    (f := π) ((hdc.comp continuous_subtype_val).subtype_mk _)
  have hinv : ∀ p ∈ D, invFunOn discCoord D (discCoord p) = p := fun p hp =>
    hDinj.leftInvOn_invFunOn hp
  have hinvc : ContinuousOn (invFunOn discCoord D) (closedBall 0 2) := by
    rw [← hDimg, continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp π'.symm.continuous).congr fun w => ?_
    have hw : discCoord (π'.symm w : ℂ × ℝ) = w := congrArg Subtype.val (π'.apply_symm_apply w)
    change (π'.symm w : ℂ × ℝ) = invFunOn discCoord D w
    conv_rhs => rw [← hw, hinv _ (π'.symm w).2]
  have hinvmem : ∀ w ∈ closedBall (0 : ℂ) 2, invFunOn discCoord D w ∈ D ∧
      discCoord (invFunOn discCoord D w) = w := fun w hw => by
    rw [← hDimg] at hw
    exact ⟨invFunOn_mem hw, invFunOn_eq hw⟩
  -- sweep the circle off the cap
  obtain ⟨q, hq, hq1, hqγ⟩ := exists_not_mem_circle hγ hinj
  set U : Set ℂ := (discCoord '' (γ '' sphere 0 1 ∩ D))ᶜ with hUdef
  have hU : U ∈ 𝓝 (discCoord q) := by
    refine IsOpen.mem_nhds ?_ fun ⟨p, ⟨hp, hpD⟩, hpq⟩ => hqγ (hDinj hpD hq hpq ▸ hp)
    exact (((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn hγ).inter_right
      hDc.isClosed |>.image hdc).isClosed.isOpen_compl
  obtain ⟨h, hfix, hmap, hout⟩ := exists_homeomorph_sweep hq1 hU
  classical
  set f : ℂ × ℝ → ℂ × ℝ := fun p => if p ∈ D then invFunOn discCoord D (h (discCoord p)) else p
  set P' : Set (ℂ × ℝ) := P \ (ball 0 (1 + κ) ×ˢ Ioo (-5) 5)
  have hP' : IsClosed P' := (hP.diff (isOpen_ball.prod isOpen_Ioo)).isClosed
  have hmem2 : ∀ p ∈ D, ‖discCoord p‖ ≤ 2 := fun p hp => by
    have := hDimg ▸ mem_image_of_mem discCoord hp
    simpa using this
  have hD5 : ∀ p ∈ D, p ∈ P' → ‖discCoord p‖ = 2 := fun p hp hp' => by
    have hb : ∀ {I : Set ℝ}, I ⊆ Icc (-5) 5 → p ∈ cylinder I → p.2 = 5 ∨ p.2 = -5 := by
      intro I hI hc
      by_contra hne
      rw [not_or] at hne
      exact hp'.2 ⟨by rw [mem_ball_zero_iff, hc.1]; linarith,
        lt_of_le_of_ne (hI hc.2).1 (Ne.symm hne.2), lt_of_le_of_ne (hI hc.2).2 hne.1⟩
    rcases hp with hp | hp
    · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hp
      exact absurd ⟨mem_ball_zero_iff.2 (by linarith), by linarith [h1.1], by linarith [h1.2]⟩ hp'.2
    · rcases hb (Icc_subset_Icc (by norm_num) le_rfl) hp with h | h
      · rw [hcyln p hp, h]; norm_num
      · linarith [hp.2.1]
  have hTD : P ∪ capBelow 2 = D ∪ P' := by
    refine Subset.antisymm (union_subset (fun p hp => ?_) fun p hp => Or.inl (Or.inl hp))
      (union_subset ?_ fun p hp => Or.inl hp.1)
    · by_cases hb : p ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 : ℝ) 5
      · exact Or.inl (Or.inr (hPb ▸ ⟨hp, ball_subset_closedBall hb.1, Ioo_subset_Icc_self hb.2⟩))
      · exact Or.inr ⟨hp, hb⟩
    · exact union_subset (fun p hp => Or.inr hp) fun p hp =>
        Or.inl (hPb.symm ▸ hp : p ∈ P ∩ cutBox κ).1
  have hfD : ∀ p ∈ D, f p ∈ D ∧ discCoord (f p) = h (discCoord p) := fun p hp => by
    simp only [f, if_pos hp]
    exact hinvmem _ (by simpa using hmap _ (hmem2 p hp))
  have hfP : ∀ p ∈ P', f p = p := fun p hp => by
    by_cases hpD : p ∈ D
    · simp only [f, if_pos hpD, hfix _ (hD5 p hpD hp).ge, hinv p hpD]
    · simp only [f, if_neg hpD]
  have hfc : ContinuousOn f (P ∪ capBelow 2) := by
    rw [hTD]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun p hp => hfP p hp)
      hDc.isClosed hP'
    exact (hinvc.comp ((h.continuous.comp hdc).continuousOn) fun p hp => by
      simpa using hmap _ (hmem2 p hp)).congr fun p hp => by simp [f, hp]
  have hfT : MapsTo f (P ∪ capBelow 2) (P ∪ capBelow 2) := fun p hp => by
    rw [hTD] at hp ⊢
    exact hp.imp (fun h => (hfD p h).1) fun h => (hfP p h).symm ▸ h
  have hfi : InjOn f (P ∪ capBelow 2) := fun p hp p' hp' e => by
    rw [hTD] at hp hp'
    by_cases h1 : p ∈ D <;> by_cases h2 : p' ∈ D
    · exact hDinj h1 h2 (h.injective (by rw [← (hfD p h1).2, ← (hfD p' h2).2, e]))
    · have e2 : f p = p' := e.trans (hfP p' (hp'.resolve_left h2))
      exact absurd (e2 ▸ (hfD p h1).1) h2
    · have e2 : f p' = p := e.symm.trans (hfP p (hp.resolve_left h1))
      exact absurd (e2 ▸ (hfD p' h2).1) h1
    · rwa [hfP p (hp.resolve_left h1), hfP p' (hp'.resolve_left h2)] at e
  have hfs : P ∪ capBelow 2 ⊆ f '' (P ∪ capBelow 2) := fun p hp => by
    rw [hTD] at hp ⊢
    rcases hp with hp | hp
    · have hw : ‖h.symm (discCoord p)‖ ≤ 2 := by
        by_contra hc
        have := hfix _ (not_le.1 hc).le
        rw [h.apply_symm_apply] at this
        exact hc (this ▸ hmem2 p hp)
      obtain ⟨hm1, hm2⟩ := hinvmem _ (mem_closedBall_zero_iff.2 hw)
      refine ⟨_, Or.inl hm1, hDinj (hfD _ hm1).1 hp ?_⟩
      rw [(hfD _ hm1).2, hm2, h.apply_symm_apply]
    · exact ⟨p, Or.inr hp, hfP p hp⟩
  set G : Set (ℂ × ℝ) := f '' (γ '' sphere 0 1)
  have hG : G ⊆ P ∧ ∀ p ∈ G, p ∉ capBelow 2 ∧ p ∉ cylinder (Icc (-2) 2) ∧ p ∉ Q := by
    have key : ∀ p ∈ G, p ∈ P ∧ p ∉ capBelow 2 := by
      rintro _ ⟨p, hp, rfl⟩
      have hpT := hsub hp
      rw [hTD] at hpT
      by_cases hpD : p ∈ D
      · obtain ⟨hm, he'⟩ := hfD p hpD
        have h1 : 1 < ‖discCoord (f p)‖ := he' ▸ hout _ (hmem2 p hpD)
          fun hc => hc ⟨p, ⟨hp, hpD⟩, rfl⟩
        refine ⟨?_, fun hc => by linarith [hcapn _ hc]⟩
        exact (hPb.symm ▸ (hm.resolve_left fun hc => by linarith [hcapn _ hc]) :
          f p ∈ P ∩ cutBox κ).1
      · rw [hfP p (hpT.resolve_left hpD)]
        exact ⟨(hpT.resolve_left hpD).1, fun hc => hpD (Or.inl hc)⟩
    refine ⟨fun p hp => (key p hp).1, fun p hp => ⟨(key p hp).2, fun hc => ?_,
      disjoint_left.1 hPQ (key p hp).1⟩⟩
    obtain ⟨h1, h2⟩ : p ∈ cylinder (Icc 2 5) := hPb ▸ ⟨(key p hp).1,
      cylinder_subset_cutBox hκ.le (Icc_subset_Icc (by norm_num) (by norm_num)) hc⟩
    exact (key p hp).2 ⟨hc.2.2, by
      rw [h1, Canon.Alexander.capProfile_of_nonpos (by linarith [h2.1]), one_pow]⟩
  -- the swept circle separates the sphere, so it separates the capped part
  have hne : ¬ IsPreconnected (S \ G) := by
    have e : G = (f ∘ γ) '' sphere 0 1 := (image_comp f γ _).symm
    rw [e]
    refine hsep _ (hfc.comp hγ fun z hz => hsub (mem_image_of_mem γ hz))
      (hfi.comp hinj fun z hz => hsub (mem_image_of_mem γ hz)) ?_
    rw [← e, he]
    exact fun p hp => Or.inl (Or.inl (hG.1 hp))
  apply hne
  have hpre' : IsPreconnected ((P ∪ capBelow 2) \ G) := by
    have e : (P ∪ capBelow 2) \ G = f '' ((P ∪ capBelow 2) \ γ '' sphere 0 1) := by
      rw [hfi.image_sdiff_subset hsub, Subset.antisymm hfT.image_subset hfs]
    rw [e]
    exact hpre.image f (hfc.mono sdiff_subset)
  set C2 : Set (ℂ × ℝ) := cylinder (Icc (-2) 2) ∪ Q
  have hC2 : IsPreconnected C2 := by
    have hrim : ((1 : ℂ), (-2 : ℝ)) ∈ cylinder (Icc (-2) 2) := ⟨by simp, by norm_num⟩
    exact IsPreconnected.union _ hrim (hQb.symm ▸ (⟨by simp, by norm_num⟩ :
      ((1 : ℂ), (-2 : ℝ)) ∈ cylinder (Icc (-5) (-2))) : ((1 : ℂ), (-2 : ℝ)) ∈ Q ∩ cutBox κ).1
      (isConnected_cylinder (convex_Icc _ _) (nonempty_Icc.2 (by norm_num))).isPreconnected hQc
  intro A B hA hB hcov ⟨a, haS, haA⟩ ⟨b, hbS, hbB⟩
  by_contra hno
  have hC2S : C2 ⊆ S \ G := fun p hp => by
    refine ⟨he ▸ hp.elim (fun h => Or.inl (Or.inr h)) Or.inr, fun hg => ?_⟩
    exact hp.elim (hG.2 p hg).2.1 (hG.2 p hg).2.2
  have key : ∀ A B : Set (ℂ × ℝ), IsOpen A → IsOpen B → S \ G ⊆ A ∪ B → C2 ⊆ A →
      ∀ b ∈ S \ G, b ∈ B → ((S \ G) ∩ (A ∩ B)).Nonempty := by
    intro A B hA hB hcov hCA b hb hbB
    by_contra hno
    set N : Set (ℂ × ℝ) := ball 0 (1 + κ) ×ˢ Ioo 0 2
    set K : Set (ℂ × ℝ) := closedBall 0 (1 + κ / 2) ×ˢ Icc 0 2
    have hPK : ∀ p ∈ P, p ∈ K → p ∈ cylinder (Icc (-2) 2) := fun p hp hk => by
      obtain ⟨h1, h2⟩ : p ∈ cylinder (Icc 2 5) := hPb ▸ ⟨hp, closedBall_subset_closedBall
        (by linarith) hk.1, by linarith [hk.2.1], by linarith [hk.2.2]⟩
      exact ⟨h1, by linarith [h2.1], hk.2.2⟩
    have hbP : b ∈ P := by
      rcases (he ▸ hb.1 : b ∈ P ∪ cylinder (Icc (-2) 2) ∪ Q) with (h | h) | h
      · exact h
      · exact absurd ⟨b, hb, hCA (Or.inl h), hbB⟩ hno
      · exact absurd ⟨b, hb, hCA (Or.inr h), hbB⟩ hno
    have hbK : b ∉ K := fun hk => hno ⟨b, hb, hCA (Or.inl (hPK b hbP hk)), hbB⟩
    have hapex : ((0 : ℂ), (1 : ℝ)) ∈ (P ∪ capBelow 2) \ G :=
      ⟨Or.inr Canon.Alexander.axis_one_mem_capBelow,
        fun hg => (hG.2 _ hg).1 Canon.Alexander.axis_one_mem_capBelow⟩
    have hcov' : (P ∪ capBelow 2) \ G ⊆ (A ∪ N) ∪ (B \ K) := fun p hp => by
      rcases hp.1 with h | h
      · rcases hcov ⟨he ▸ Or.inl (Or.inl h), hp.2⟩ with h' | h'
        · exact Or.inl (Or.inl h')
        · by_cases hk : p ∈ K
          · exact Or.inl (Or.inl (hCA (Or.inl (hPK p h hk))))
          · exact Or.inr ⟨h', hk⟩
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds h
        rcases h1.2.lt_or_eq with hz | hz
        · exact Or.inl (Or.inr ⟨mem_ball_zero_iff.2 (by linarith), by linarith [h1.1], hz⟩)
        · refine Or.inl (Or.inl (hCA (Or.inl ⟨?_, by linarith, hz.le⟩)))
          have := h.2
          rw [hz, sub_self, Canon.Alexander.capProfile_of_nonpos le_rfl] at this
          exact (sq_eq_one_iff.1 this).resolve_right fun h' => by linarith [norm_nonneg p.1]
    obtain ⟨p, hp, hpA, hpB, hpK⟩ := hpre' (A ∪ N) (B \ K) (hA.union (isOpen_ball.prod isOpen_Ioo))
      (hB.sdiff (isClosed_closedBall.prod isClosed_Icc)) hcov'
      ⟨_, hapex, Or.inr ⟨by simp; linarith, by norm_num⟩⟩ ⟨b, ⟨Or.inl hbP, hb.2⟩, hbB, hbK⟩
    have hpP : p ∈ P := hp.1.resolve_right fun hc => hpK (by
      obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hc
      exact ⟨mem_closedBall_zero_iff.2 (by linarith), by linarith [h1.1], h1.2⟩)
    refine hno ⟨p, ⟨he ▸ Or.inl (Or.inl hpP), hp.2⟩, hpA.resolve_right fun hn => ?_, hpB⟩
    have : p ∈ cylinder (Icc 2 5) := hPb ▸ ⟨hpP, ball_subset_closedBall hn.1,
      by linarith [hn.2.1], by linarith [hn.2.2]⟩
    linarith [this.2.1, hn.2.2]
  rcases isPreconnected_iff_subset_of_disjoint.1 hC2 A B hA hB (hC2S.trans hcov)
      (eq_empty_iff_forall_notMem.2 fun p ⟨hp, hpAB⟩ => hno ⟨p, hC2S hp, hpAB⟩) with h | h
  · exact hno (key A B hA hB hcov h b hbS hbB)
  · exact hno ((key B A hB hA (union_comm A B ▸ hcov) h a haS haA).imp
      fun p hp => ⟨hp.1, hp.2.2, hp.2.1⟩)

/-- **The capped part is a smooth sphere.** -/
theorem isRoundable_half {S P Q : Set (ℂ × ℝ)} {u : ℂ × ℝ → ℝ} {κ : ℝ}
    (hu : ContDiff ℝ ∞ u) (huS : ∀ p, p ∈ S ↔ u p = 0) (hu' : ∀ p ∈ S, fderiv ℝ u p ≠ 0)
    (hsep : SeparatedByCircles S) (hκ : 0 < κ) (hP : IsCompact P) (hQ : IsCompact Q)
    (hPQ : Disjoint P Q) (hPb : P ∩ cutBox κ = cylinder (Icc 2 5))
    (hQb : Q ∩ cutBox κ = cylinder (Icc (-5) (-2))) (hPc : IsPreconnected P)
    (hQc : IsPreconnected Q) (hbox : S ∩ cutBox κ = cylinder (Icc (-5) 5))
    (he : S = P ∪ cylinder (Icc (-2) 2) ∪ Q) : IsRoundable (P ∪ capBelow 2) := by
  obtain ⟨d⟩ := exists_definingFunction_half hu huS hu' hκ hQ hPQ hPb hbox he
  refine Canon.Alexander.isRoundable_of_separatedByCircles d
    (hP.union (Canon.Alexander.Slicing.isCompact_capBelow 2)) ?_
    (separatedByCircles_half hsep hκ hP hPQ hPb hQb hQc he)
  have hr : ((1 : ℂ), (2 : ℝ)) ∈ P :=
    (hPb.symm ▸ (⟨by simp, by norm_num⟩ : ((1 : ℂ), (2 : ℝ)) ∈ cylinder (Icc 2 5)) :
      ((1 : ℂ), (2 : ℝ)) ∈ P ∩ cutBox κ).1
  have hr' : ((1 : ℂ), (2 : ℝ)) ∈ capBelow 2 :=
    ⟨le_rfl, by simp [Canon.Alexander.capProfile_of_nonpos le_rfl]⟩
  refine IsConnected.union ⟨_, hr, hr'⟩ ⟨⟨_, hr⟩, hPc⟩ ⟨⟨_, hr'⟩, ?_⟩
  obtain ⟨hinj, himg, hcapn, hcyln⟩ := discCoord_spec
  have hD : IsCompact (capBelow 2) := Canon.Alexander.Slicing.isCompact_capBelow 2
  have : CompactSpace (capBelow 2) := isCompact_iff_compactSpace.1 hD
  have hdc : Continuous discCoord := by unfold discCoord; fun_prop
  have him : discCoord '' capBelow 2 = closedBall 0 1 := by
    refine Subset.antisymm (fun w ⟨p, hp, e⟩ => by simpa [← e] using hcapn p hp) fun w hw => ?_
    obtain ⟨p, hp | hp, e⟩ := himg.symm ▸ (closedBall_subset_closedBall one_le_two hw)
    · exact ⟨p, hp, e⟩
    · have h1 : p.2 = 2 := by
        have := hcyln p hp
        rw [e] at this
        linarith [mem_closedBall_zero_iff.1 hw, hp.2.1]
      exact ⟨p, ⟨h1.le, by simp [h1, hp.1, Canon.Alexander.capProfile_of_nonpos le_rfl]⟩, e⟩
  let π' : capBelow 2 ≃ₜ discCoord '' capBelow 2 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn discCoord _ (hinj.mono subset_union_left))
    ((hdc.comp continuous_subtype_val).subtype_mk _)
  have : PreconnectedSpace (discCoord '' capBelow 2) := isPreconnected_iff_preconnectedSpace.1
    (him ▸ (convex_closedBall (0 : ℂ) 1).isPreconnected)
  exact isPreconnected_iff_preconnectedSpace.2
    (π'.symm.surjective.denseRange.preconnectedSpace π'.symm.continuous)

end HandleCalculus.Gamma4

end

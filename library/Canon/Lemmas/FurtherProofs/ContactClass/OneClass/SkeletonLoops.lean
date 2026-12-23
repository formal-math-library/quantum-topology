/-
The loops of the skeleton of a disc with bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedCut
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.SkeletonCharts
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopRadius

/-!
# The loops of the skeleton

The skeleton of a disc with bands consists of one loop for each band, which comes from the centre of
the disc, runs through the middle of the band and returns to the centre.

## Main definitions

* `ContactClass.endRay e p`: the direction in which the disc meets an end of a band.
* `ContactClass.BandedPlane.loop B i`: the loop through the band `i`.
-/

open Set Function Filter Complex FarFloer.Contact.BandedDisc
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}

/-- The direction in which the disc meets the end `p` of a band. -/
def endRay (e : Fin d × Bool → Fin (2 * d)) (p : Fin d × Bool) : ℂ :=
  exp ((π * (e p : ℕ) / d : ℝ) * I)

theorem norm_endRay (p : Fin d × Bool) : ‖endRay e p‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- A point on a ray in the coordinates of the end. -/
theorem endMap_eq_mul_endRay (p : Fin d × Bool) {r : ℝ} (hr : 0 < r) :
    endMap d (e p) ((5 - r ^ 2 : ℝ) * I) = r * endRay e p := by
  rw [endMap, im_ofReal_mul, re_ofReal_mul, I_im, I_re, mul_one, mul_zero, add_zero, sub_sub_cancel,
    Real.log_pow, exp_add, ← ofReal_exp]
  norm_num [Real.exp_log hr, endRay]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- The loop of the skeleton through the band `i`, with the time measured from its middle. -/
def BandedPlane.loop (B : BandedPlane e Y) (i : Fin d) (t : ℝ) : Y :=
  if t < 0 then B.disc (loopRadius (-t) * endRay e (i, false))
  else if 0 < t then B.disc (loopRadius t * endRay e (i, true)) else B.strip i 0

variable (B : BandedPlane e Y) (i : Fin d)

/-- The loop in the disc. -/
theorem BandedPlane.loop_sideSign_mul (b : Bool) {v : ℝ} (hv : 0 < v) :
    B.loop i (sideSign b * v) = B.disc (loopRadius v * endRay e (i, b)) := by
  cases b
  · simp [loop, sideSign, hv]
  · simp [loop, sideSign, hv, hv.le.not_gt]

/-- Near the centre the loop runs along the radii to the band. -/
theorem BandedPlane.loop_sub_half {u : ℝ} (hu : |u| < 1 / 4) :
    B.loop i (u - 1 / 2) = B.disc (u * endRay e (i, false)) ∧
      B.loop i (1 - u - 1 / 2) = B.disc (u * endRay e (i, true)) := by
  have h1 := abs_lt.1 hu
  have h2 := fun b => B.loop_sideSign_mul i b (v := 1 / 2 - u) (by linarith)
  simp only [loopRadius_eq_sub (v := 1 / 2 - u) (by linarith) (by linarith), sub_sub_cancel] at h2
  rw [← h2 false, ← h2 true]
  constructor <;> congr 1 <;> simp only [sideSign] <;> norm_num
  ring

theorem normSq_loopRadius_mul_endRay (p : Fin d × Bool) {v : ℝ} (hv : 0 < v) :
    normSq (loopRadius v * endRay e p) < 5 := by
  rw [map_mul, normSq_ofReal, normSq_eq_norm_sq, norm_endRay, one_pow, mul_one, ← sq]
  exact sq_loopRadius_lt hv

/-- Each time before or after the middle lies on one side. -/
theorem exists_eq_sideSign_mul {t : ℝ} (h : t ≠ 0) : ∃ (b : Bool) (v : ℝ), 0 < v ∧
    t = sideSign b * v := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨false, -t, neg_pos.2 h, by simp [sideSign]⟩
  · exact ⟨true, t, h, by simp [sideSign]⟩

/-- The loop in the band. -/
theorem BandedPlane.loop_eq_strip {t : ℝ} (ht : |t| ≤ 1 / 8) : B.loop i t = B.strip i (t * I) := by
  have hd : 0 < d := i.pos
  rcases eq_or_ne t 0 with rfl | h0
  · simp [loop]
  obtain ⟨b, v, hv, rfl⟩ := exists_eq_sideSign_mul h0
  rw [abs_mul, abs_sideSign, one_mul, abs_of_pos hv] at ht
  have h2 : 0 < 5 - v := by linarith
  have h3 := endMap_eq_mul_endRay (e := e) (i, b) (Real.sqrt_pos.2 h2)
  rw [Real.sq_sqrt h2.le, sub_sub_cancel] at h3
  rw [B.loop_sideSign_mul i b hv, loopRadius_of_le ht, ← h3, B.disc_endMap (i, b) ⟨?_, ?_⟩ ?_]
  · push_cast
    rw [mul_assoc]
  · simp
    positivity
  · simp [abs_of_pos hv]
    linarith
  · simpa using hv

/-- The loop in a chart. -/
theorem BandedPlane.exists_loop_eq (t : ℝ) : ∃ (f : ℂ → Y) (ζ : ℝ → ℂ) (a : ℂ),
    B.loop i =ᶠ[𝓝 t] f ∘ ζ ∧ ContDiff ℝ ∞ ζ ∧ HasDerivAt ζ a t ∧ a ≠ 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ f (ζ t) := by
  rcases eq_or_ne t 0 with rfl | h0
  · refine ⟨B.strip i, fun t => t * I, 1 * I, ?_, ofRealCLM.contDiff.mul contDiff_const,
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I, by simp,
      B.isLocalDiffeomorphAt_strip i _ (by simpa using BandedPlane.zero_mem_band i)⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 8 by norm_num)]
      with t ht using B.loop_eq_strip i (by simpa using ht)
  · obtain ⟨b, v, hv, rfl⟩ := exists_eq_sideSign_mul h0
    have h1 : sideSign b * (sideSign b * v) = v := by rw [← mul_assoc, sideSign_mul_self, one_mul]
    refine ⟨B.disc, fun t => loopRadius (sideSign b * t) * endRay e (i, b),
      ((deriv loopRadius v * sideSign b : ℝ) : ℂ) * endRay e (i, b), ?_,
      (ofRealCLM.contDiff.comp (contDiff_loopRadius.comp (by fun_prop))).mul contDiff_const, ?_, ?_,
      B.isLocalDiffeomorphAt_disc _ ?_⟩
    · filter_upwards [(continuous_const_mul (sideSign b)).continuousAt.eventually
        (lt_mem_nhds (h1.symm ▸ hv))] with t ht
      rw [comp_apply, ← B.loop_sideSign_mul i b ht, ← mul_assoc, sideSign_mul_self, one_mul]
    · have h2 := (((contDiff_loopRadius.differentiable (by simp) _).hasDerivAt.comp (sideSign b * v)
        ((hasDerivAt_id _).const_mul (sideSign b))).ofReal_comp).mul_const (endRay e (i, b))
      rwa [id, h1, mul_one] at h2
    · refine mul_ne_zero (ofReal_ne_zero.2 (mul_ne_zero (deriv_loopRadius_neg hv).ne fun h => ?_))
        (exp_ne_zero _)
      simpa [h] using abs_sideSign b
    · simpa only [h1] using normSq_loopRadius_mul_endRay (i, b) hv

/-- The loop is smooth. -/
theorem BandedPlane.contMDiff_loop : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (B.loop i) := fun t => by
  obtain ⟨f, ζ, a, h, hζ, -, -, hf⟩ := B.exists_loop_eq i t
  exact (hf.contMDiffAt.comp t hζ.contMDiff.contMDiffAt).congr_of_eventuallyEq h

/-- The loop is immersed. -/
theorem BandedPlane.mfderiv_loop_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (B.loop i) t (1 : ℝ) ≠ 0 := by
  obtain ⟨f, ζ, a, h, -, hζ, ha, hf⟩ := B.exists_loop_eq i t
  have h1 := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    hζ.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h
  rw [h1.mfderiv]
  refine fun h0 => ha ?_
  have h2 := (hf.mfderivToContinuousLinearEquiv (by simp)).injective
    ((congrArg _ (one_smul ℝ a)).symm.trans (h0.trans (map_zero _).symm))
  exact h2

/-- The rays at the ends of the bands are different. -/
theorem injective_endRay (he : Injective e) : Injective (endRay e) := fun p q h => by
  have hd : 0 < d := p.1.pos
  have h4 : (((5 - 1 ^ 2 : ℝ) : ℂ) * I).im < 5 := by norm_num
  have h0 : |(((5 - 1 ^ 2 : ℝ) : ℂ) * I).re| < π / (2 * d) := by
    norm_num
    positivity
  refine he (Fin.ext (endMap_eq_endMap hd (e p).2 (e q).2 h4 h4 h0 h0 ?_).1)
  rw [endMap_eq_mul_endRay p one_pos, endMap_eq_mul_endRay q one_pos, h]

/-- The loop lies in the open page. -/
theorem BandedPlane.height_loop_pos (t : ℝ) : 0 < B.height (B.loop i t) := by
  have hd : 0 < d := i.pos
  rcases eq_or_ne t 0 with rfl | h0
  · simp [loop, B.height_strip i _ (BandedPlane.zero_mem_band i), bandProfile]
  · obtain ⟨b, v, hv, rfl⟩ := exists_eq_sideSign_mul h0
    have h5 := normSq_loopRadius_mul_endRay (e := e) (i, b) hv
    rw [B.loop_sideSign_mul i b hv, B.height_disc _ h5, profile]
    have h1 := lobes_endMap (j := e (i, b)) hd (z := ((5 - 1 ^ 2 : ℝ) : ℂ) * I) (by norm_num)
    rw [endMap_eq_mul_endRay _ one_pos] at h1
    rw [← real_smul] at h5 ⊢
    rw [lobes_real_smul]
    norm_num at h1
    rw [h1]
    have := denom_pos (loopRadius v • endRay e (i, b))
    have := sub_pos.2 h5
    positivity

/-- The core of a band lies on the loop. -/
theorem BandedPlane.exists_loop_eq_strip {z : ℂ} (hz : z ∈ band d) (h0 : z.re = 0) :
    ∃ t, |t| < 1 / 2 ∧ B.loop i t = B.strip i z := by
  rcases eq_or_ne z.im 0 with h | h
  · exact ⟨0, by norm_num, by rw [show z = 0 from Complex.ext h0 h]; simp [loop]⟩
  obtain ⟨b, y, hy, hzy⟩ := exists_eq_sideSign_mul h
  have hy1 : y < 1 := by simpa [hzy, abs_mul, abs_sideSign, abs_of_pos hy] using hz.2
  have hr : 0 < 5 - y := by linarith
  obtain ⟨v, hv, hv2, hvr⟩ := exists_loopRadius_eq (Real.sqrt_nonneg (5 - y)) (by
    rw [Real.sq_sqrt hr.le]
    linarith)
  have h3 := endMap_eq_mul_endRay (e := e) (i, b) (Real.sqrt_pos.2 hr)
  rw [Real.sq_sqrt hr.le, sub_sub_cancel] at h3
  refine ⟨sideSign b * v, ?_, ?_⟩
  · rw [abs_mul, abs_sideSign, one_mul, abs_of_pos hv]
    refine hv2.lt_of_ne fun h => (Real.sqrt_pos.2 hr).ne ?_
    rw [← hvr, h, loopRadius_half]
  · rw [B.loop_sideSign_mul i b hv, hvr, ← h3, B.disc_endMap (i, b) ⟨?_, ?_⟩ (by simpa using hy)]
    · congr 1
      exact Complex.ext (by simp [h0]) (by simp [hzy])
    · have hd : 0 < d := i.pos
      simp
      positivity
    · simpa [abs_of_pos hy] using hy1

variable {i} in
/-- The loops are disjoint and embedded but for the centre. -/
theorem BandedPlane.eq_of_loop_eq (he : Injective e) {k : Fin d} {s t : ℝ} (hs : |s| < 1 / 2)
    (ht : |t| ≤ 1 / 2) (h : B.loop i s = B.loop k t) : i = k ∧ s = t := by
  have h0 := BandedPlane.zero_mem_band i
  have hz : ∀ i, B.loop i 0 = B.strip i 0 := fun i => by simp [loop]
  have hmix : ∀ {i k : Fin d} {t : ℝ}, t ≠ 0 → B.loop k t ≠ B.loop i 0 := fun {i k t} ht h => by
    obtain ⟨b, v, hv, rfl⟩ := exists_eq_sideSign_mul ht
    rw [B.loop_sideSign_mul k b hv, hz,
      B.disc_eq_strip_iff _ (normSq_loopRadius_mul_endRay _ hv) i 0 h0] at h
    exact h.1 rfl
  rcases eq_or_ne s 0 with rfl | hs0
  · obtain rfl : t = 0 := of_not_not fun ht0 => hmix ht0 h.symm
    rw [hz, hz] at h
    exact ⟨(B.eq_of_strip_eq i k 0 h0 0 h0 h).1, rfl⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hmix hs0 h
  obtain ⟨b, v, hv, rfl⟩ := exists_eq_sideSign_mul hs0
  obtain ⟨c, w, hw, rfl⟩ := exists_eq_sideSign_mul ht0
  rw [abs_mul, abs_sideSign, one_mul, abs_of_pos ‹_›] at hs ht
  rw [B.loop_sideSign_mul i b hv, B.loop_sideSign_mul k c hw] at h
  have h1 := B.injOn_disc (normSq_loopRadius_mul_endRay _ hv) (normSq_loopRadius_mul_endRay _ hw) h
  have h2 := congrArg norm h1
  have hvr := loopRadius_pos hv.le hs
  rw [norm_mul, norm_mul, norm_endRay, norm_endRay, mul_one, mul_one, norm_real, norm_real,
    Real.norm_of_nonneg hvr.le, Real.norm_of_nonneg (loopRadius_nonneg hw.le ht)] at h2
  obtain rfl := strictAntiOn_loopRadius.injOn hv.le hw.le h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (injective_endRay he (mul_left_cancel₀ (ofReal_ne_zero.2 hvr.ne') h1))
  exact ⟨rfl, rfl⟩

/-- The diameters through the ends of the bands lie in the skeleton. -/
theorem BandedPlane.disc_mul_endRay_mem_skeleton (p : Fin d × Bool) {r : ℝ}
    (hr : normSq (r * endRay e p) < 5) : B.disc (r * endRay e p) ∈ B.skeleton := by
  refine .inl ⟨_, ⟨hr, .inr ?_⟩, rfl⟩
  rw [norm_mul, norm_endRay, mul_one, norm_real]
  rcases le_total 0 r with h | h
  · exact ⟨e p, by rw [Real.norm_of_nonneg h, endRay]⟩
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.1.pos.ne'
  rw [Real.norm_of_nonpos h, endRay, ofReal_neg]
  rcases lt_or_ge (e p : ℕ) d with h1 | h1
  · refine ⟨⟨e p + d, by lia⟩, ?_⟩
    rw [show (π * ((e p + d : ℕ) : ℝ) / d : ℝ) = π * (e p : ℕ) / d + π by
      push_cast
      field_simp, ofReal_add, add_mul, exp_add, exp_pi_mul_I]
    ring
  · refine ⟨⟨e p - d, by lia⟩, ?_⟩
    rw [show (π * ((e p - d : ℕ) : ℝ) / d : ℝ) = π * (e p : ℕ) / d - π by
      rw [Nat.cast_sub h1]
      field_simp, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I]
    ring

/-- The loop runs in the skeleton at all times. -/
theorem BandedPlane.loop_mem_skeleton (t : ℝ) : B.loop i t ∈ B.skeleton := by
  rcases eq_or_ne t 0 with rfl | h0
  · exact .inr (mem_iUnion.2 ⟨i, 0, ⟨BandedPlane.zero_mem_band i, rfl⟩, by simp [loop]⟩)
  obtain ⟨b, v, hv, rfl⟩ := exists_eq_sideSign_mul h0
  rw [B.loop_sideSign_mul i b hv]
  exact B.disc_mul_endRay_mem_skeleton _ (normSq_loopRadius_mul_endRay _ hv)

/-- **The skeleton consists of the centre and the loops.** -/
theorem BandedPlane.mem_skeleton_iff (he : Injective e) {y : Y} :
    y ∈ B.skeleton ↔ y = B.disc 0 ∨ ∃ i t, |t| ≤ 1 / 2 ∧ B.loop i t = y := by
  refine ⟨?_, ?_⟩
  · rintro (⟨ζ, ⟨hζ, rfl | ⟨j, hj⟩⟩, rfl⟩ | h)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := ((Fintype.bijective_iff_injective_and_card e).2
        ⟨he, by simp [mul_comm]⟩).surjective j
      obtain ⟨v, hv, hv2, hvr⟩ := exists_loopRadius_eq (norm_nonneg ζ) (by
        rwa [← normSq_eq_norm_sq])
      refine .inr ⟨p.1, sideSign p.2 * v, ?_, ?_⟩
      · rwa [abs_mul, abs_sideSign, one_mul, abs_of_pos hv]
      · rw [B.loop_sideSign_mul p.1 p.2 hv, hvr]
        exact congrArg B.disc hj.symm
    · obtain ⟨i, z, ⟨hz, h0⟩, rfl⟩ := mem_iUnion.1 h
      obtain ⟨t, ht, h1⟩ := B.exists_loop_eq_strip i hz h0
      exact .inr ⟨i, t, ht.le, h1⟩
  · rintro (rfl | ⟨i, t, -, rfl⟩)
    · exact .inl ⟨0, ⟨by simp, .inl rfl⟩, rfl⟩
    · exact B.loop_mem_skeleton i t

end ContactClass

/-
The germs along the components of the middle link.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleChart

/-!
# Germs along the middle link

In space the middle loop is the blend of the middle line and the tube of the fields of an arc link
off its middle; the other components carry the tubes of their fields.  Narrowed in the normal
plane and completed by the tube of the new core they give the middle cores.

## Main definitions

* `HandleCalculus.spaceGerm`: the germs in space.
* `HandleCalculus.narrow`: the plane drawn into a disc.
* `HandleCalculus.middleGerm`: the germs with the middle in the new tube.

## Main results

* `HandleCalculus.contDiffAt_spaceGerm`, `HandleCalculus.spaceGerm_spec`
* `HandleCalculus.arcLink_shiftArc_near`, `HandleCalculus.arcLink_shiftArc_far`
-/

noncomputable section

open Set Function Filter Real
open scoped ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold)
open Canon.Link (frameTube frameMap frameDet)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sine of half a parameter off the middle. -/
theorem sin_half_ne_zero {t : ℝ} (n : ℤ) (ht : |t| ≤ π) (h0 : t ≠ 0) :
    sin ((t + n * (2 * π)) / 2) ≠ 0 := by
  rw [show (t + n * (2 * π)) / 2 = t / 2 + n * π by ring, Real.sin_add_int_mul_pi]
  refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) ?_
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rcases h0.lt_or_gt with h | h
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'

/-- Where the sine of half the parameter does not vanish it is off the middle. -/
theorem ne_zero_of_sin_half {t : ℝ} {n : ℤ} (h : sin ((t + n * (2 * π)) / 2) ≠ 0) : t ≠ 0 := by
  rintro rfl
  refine h ?_
  rw [show (0 + n * (2 * π)) / 2 = (n : ℝ) * π by ring]
  exact Real.sin_int_mul_pi n

/-- The plane drawn into the disc of twice the radius `r`, fixed within `r`. -/
def narrow (r : ℝ) (w : ℂ) : ℂ := Cerf.squeezeMix 0 r (r⁻¹ • w)

theorem contDiff_narrow (r : ℝ) : ContDiff ℝ ∞ (narrow r) :=
  Cerf.contDiff_squeezeMix.comp
    ((contDiff_const (c := ((0 : ℝ), r))).prodMk (contDiff_id.const_smul _))

theorem norm_narrow_lt {r : ℝ} (hr : 0 < r) (w : ℂ) : ‖narrow r w‖ < 2 * r :=
  Cerf.norm_squeezeMix_zero_lt hr _

theorem narrow_of_norm_le {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) : narrow r w = w := by
  rw [narrow, Cerf.squeezeMix_zero, Cerf.squeeze_of_norm_le, smul_smul, mul_inv_cancel₀ hr.ne',
    one_smul]
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]

private theorem periodic_deriv {f : ℝ → E3} (h : Periodic f 1) : Periodic (deriv f) 1 :=
  fun t => by rw [← deriv_comp_add_const, funext h]

variable {G : ℝ → ℂ → E3} {W W' : SpatialFramedLink}
  {E : Fin W.numComponents ≃ Fin W'.numComponents} {i a : Fin W.numComponents} {σ : ℝ}
  (hex : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
  {m : ℕ} (p : Fin m ↪ Fin W.numComponents) {i₀ : Fin m}

/-- The germ in space along the component `p l`. -/
def spaceGerm (e : ℝ) (i₀ l : Fin m) (q : ℝ × ℂ) : E3 :=
  if l = i₀ then middleBlend hex e q
  else frameTube (W.curve (p l)) (W.framing (p l))
    (fun u => Canon.normalVector (deriv (W.curve (p l)) u) (W.framing (p l) u))
    (q.1 / (2 * π), q.2)

variable {e : ℝ}

omit p in
theorem middleBlend_add (s : ℝ) (v : ℂ) :
    middleBlend hex e (s + 2 * π, v) = middleBlend hex e (s, v) := by
  have h : middleTime (s + 2 * π) = middleTime s + 1 := by
    simp only [middleTime]
    field_simp
    ring
  simp only [middleBlend, middleWeight_add, middleLine, middlePos_add, middleTube, frameTube, h]
  rw [(middleLink hex).periodic i, ((middleLink hex).isFraming i).periodic,
    periodic_deriv ((middleLink hex).periodic i)]

theorem spaceGerm_add (l : Fin m) (n : ℤ) (s : ℝ) (v : ℂ) :
    spaceGerm hex p e i₀ l (s + n * (2 * π), v) = spaceGerm hex p e i₀ l (s, v) := by
  refine Cerf.apply_add_int (fun s v => ?_) n s v
  simp only [spaceGerm]
  split_ifs
  · exact middleBlend_add hex s v
  · simp only [frameTube, show (s + 2 * π) / (2 * π) = s / (2 * π) + 1 by field_simp]
    rw [W.periodic, (W.isFraming _).periodic, periodic_deriv (W.periodic _)]

/-- The germs are smooth off the middle. -/
theorem contDiffAt_spaceGerm (e : ℝ) (l : Fin m) {q : ℝ × ℂ}
    (h : l = i₀ → sin (q.1 / 2) ≠ 0) : ContDiffAt ℝ ∞ (spaceGerm hex p e i₀ l) q := by
  by_cases hl : l = i₀
  · obtain ⟨t, n, ht, hq⟩ := Cerf.exists_eq_add_int q.1
    rw [show spaceGerm hex p e i₀ l = middleBlend hex e from funext fun x => if_pos hl,
      show q = (t + n * (2 * π), q.2) from Prod.ext hq rfl]
    exact contDiffAt_middleBlend n hex e (ne_zero_of_sin_half (n := n) (hq ▸ h hl)) ht
  · rw [show spaceGerm hex p e i₀ l = _ from funext fun x => if_neg hl]
    exact ((Canon.Link.contDiff_frameTube (W.smooth _) (W.isFraming _).smooth
      (Canon.contDiff_normalVector (W.smooth _) (W.isFraming _).smooth)).comp
      ((contDiff_fst.div_const _).prodMk contDiff_snd)).contDiffAt

/-- The components of an arc link other than the one which moves are those of the link. -/
theorem arcLink_of_ne (hi₀ : p i₀ = i) {l : Fin m} (hl : l ≠ i₀) {f : ℝ → ℂ} (hf : IsArc f)
    (x : ℝ) : (arcLink hex hf x).curve (p l) = W.curve (p l) ∧
      (arcLink hex hf x).framing (p l) = W.framing (p l) := by
  have h : p l ≠ i := fun h => hl (p.injective (h.trans hi₀.symm))
  exact ⟨Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩

/-- **Off the middle the germs are immersed along their cores and framed as the middle link.** -/
theorem spaceGerm_spec
    (he : ∀ q ∈ polarDomain, e * frameDet (fderiv ℝ (polarTube G) q (0, Complex.I))
      (fderiv ℝ (polarTube G) q (0, 1)) (fderiv ℝ (polarTube G) q (1, 0)) < 0)
    (hi₀ : p i₀ = i) (l : Fin m) {t : ℝ} (n : ℤ) (ht : t ∈ Ioc (-π) π)
    (h : l = i₀ → 1 / 8 ≤ |t|) :
    spaceGerm hex p e i₀ l (t + n * (2 * π), 0) =
        (middleLink hex).curve (p l) (loopTime i₀ l (t + n * (2 * π))) ∧
      Injective (fderiv ℝ (spaceGerm hex p e i₀ l) (t + n * (2 * π), 0)) ∧
      fderiv ℝ (spaceGerm hex p e i₀ l) (t + n * (2 * π), 0) (0, 1) =
        (middleLink hex).framing (p l) (loopTime i₀ l (t + n * (2 * π))) := by
  set s := t + n * (2 * π)
  rcases eq_or_ne l i₀ with rfl | hl
  · rw [show spaceGerm hex p e l l = middleBlend hex e from funext fun x => if_pos rfl,
      loopTime, if_pos rfl]
    obtain ⟨h1, h2⟩ := injective_fderiv_middleBlend n hex he ht (h rfl)
    refine ⟨?_, h1, ?_⟩
    · rw [middleBlend_zero n hex ht (le_trans (by norm_num) (h rfl)), hi₀]
    · rw [h2, hi₀]
  · obtain ⟨hc, hf⟩ := arcLink_of_ne hex p hi₀ hl
      (isArc_smallArc (κ := 1 / 8) (by norm_num) le_rfl) 1
    rw [show (middleLink hex).curve (p l) = W.curve (p l) from hc,
      show (middleLink hex).framing (p l) = W.framing (p l) from hf]
    set γ := W.curve (p l)
    set V := W.framing (p l)
    set N : ℝ → E3 := fun u => Canon.normalVector (deriv γ u) (V u)
    have hγ : ContDiff ℝ ∞ γ := W.smooth _
    have hV : ContDiff ℝ ∞ V := (W.isFraming _).smooth
    set L : ℝ × ℂ →L[ℝ] ℝ × ℂ := ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ) with hL
    have hg : spaceGerm hex p e i₀ l = frameTube γ V N ∘ L := by
      funext q
      simp [spaceGerm, hl, L, γ, V, N, div_eq_inv_mul]
    have hL0 : L (s, 0) = (s / (2 * π), 0) := by simp [L, div_eq_inv_mul]
    have hd : fderiv ℝ (spaceGerm hex p e i₀ l) (s, 0) =
        (frameMap (deriv γ (s / (2 * π))) (V (s / (2 * π))) (N (s / (2 * π)))).comp L := by
      rw [hg]
      refine (HasFDerivAt.comp (s, (0 : ℂ)) ?_ L.hasFDerivAt).fderiv
      rw [hL0]
      exact Canon.Link.hasFDerivAt_frameTube hγ hV (Canon.contDiff_normalVector hγ hV) _
    simp only [loopTime, if_neg hl]
    refine ⟨?_, ?_, ?_⟩
    · rw [hg, comp_apply, hL0]
      simp [frameTube]
    · rw [hd, ContinuousLinearMap.coe_comp]
      refine ((Canon.Link.injective_frameMap_iff _ _ _).2
        (Canon.Link.frameDet_normalVector_pos (W.deriv_ne_zero _ _)
          ((W.isFraming _).ne_smul_deriv _)).ne').comp fun v w hvw => ?_
      obtain ⟨h1, h2⟩ : (2 * π)⁻¹ * v.1 = (2 * π)⁻¹ * w.1 ∧ v.2 = w.2 := by
        simpa [L, pi_ne_zero] using hvw
      exact Prod.ext (mul_left_cancel₀ (by positivity) h1) h2
    · rw [hd]
      simp [L, Canon.Link.frameMap_apply]

variable {r : ℝ} {D : ℝ → ℝ}

omit p in
/-- Near the middle the arc link of a shift is the shifted middle line. -/
theorem arcLink_shiftArc_near (hD : IsMiddleShift r D) (hp : IsArc (shiftArc D)) {t : ℝ} (n : ℤ)
    (ht : t ∈ Ioc (-π) π) (h : |t| ≤ 2 / 5) :
    (arcLink hex hp 1).curve i (middleTime (t + n * (2 * π))) =
        polarTube G (0, ⟨-(4 / π) * D t, 4 / π * t⟩) ∧
      (arcLink hex hp 1).framing i (middleTime (t + n * (2 * π))) =
        fderiv ℝ (polarTube G) (0, ⟨-(4 / π) * D t, 4 / π * t⟩)
          (0, ((-(4 / π) : ℝ) : ℂ)) := by
  obtain ⟨hf, hw⟩ := middleTime_window n (h.trans (by norm_num)) (t := t)
  have hy : |4 / π * t| ≤ 3 / 5 := by
    rw [abs_mul, abs_of_pos (div_pos four_pos pi_pos), div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    nlinarith [pi_gt_three]
  refine ⟨?_, ?_⟩
  · show arcCurve G W i _ i _ = _
    simp only [arcCurve, Function.update_self, arcSplice, if_pos hf.2.le, hw,
      shiftArc_window hD ht]
  · show arcFraming G W i σ 1 _ i _ = _
    simp only [arcFraming, Function.update_self, arcSplice, if_pos hf.2.le, hw,
      shiftArc_window hD ht]
    rw [crossField_middle (by exact hy)]

/-- Off the middle the arc link of a shift is the middle link. -/
theorem arcLink_shiftArc_far (hi₀ : p i₀ = i) (hD : IsMiddleShift r D) (hp : IsArc (shiftArc D))
    (l : Fin m) {t : ℝ} (n : ℤ) (ht : t ∈ Ioc (-π) π) (h : l = i₀ → 1 / 8 ≤ |t|) :
    (arcLink hex hp 1).curve (p l) (loopTime i₀ l (t + n * (2 * π))) =
        (middleLink hex).curve (p l) (loopTime i₀ l (t + n * (2 * π))) ∧
      (arcLink hex hp 1).framing (p l) (loopTime i₀ l (t + n * (2 * π))) =
        (middleLink hex).framing (p l) (loopTime i₀ l (t + n * (2 * π))) := by
  rcases eq_or_ne l i₀ with rfl | hl
  · rw [hi₀]
    simp only [loopTime, if_true]
    show arcCurve G W i (shiftArc D) i _ = arcCurve G W i (smallArc (1 / 8)) i _ ∧
      arcFraming G W i σ 1 (shiftArc D) i _ = arcFraming G W i σ 1 (smallArc (1 / 8)) i _
    simp only [arcCurve, arcFraming, Function.update_self, arcSplice]
    by_cases hle : Int.fract (middleTime (t + n * (2 * π))) ≤ 1 / 2
    · have hy : 1 / 8 ≤ |4 / π * t| := by
        rw [abs_mul, abs_of_pos (div_pos four_pos pi_pos), div_mul_eq_mul_div, le_div_iff₀ pi_pos]
        nlinarith [pi_lt_d2, h rfl]
      have e' : shiftArc D (4 / π * t) = smallArc (1 / 8) (4 / π * t) := by
        rw [shiftArc_window hD ht, hD.eq_zero t ht (le_trans (by norm_num) (h rfl)),
          smallArc_of_le (by norm_num) hy]
        apply Complex.ext <;> simp
      simp only [if_pos hle, windowParam_middleTime ht hle, e', and_self]
    · simp only [if_neg hle, and_self]
  · obtain ⟨h1, h2⟩ := arcLink_of_ne hex p hi₀ hl hp 1
    obtain ⟨h3, h4⟩ := arcLink_of_ne hex p hi₀ hl
      (isArc_smallArc (κ := 1 / 8) (by norm_num) le_rfl) 1
    exact ⟨(congrFun h1 _).trans (congrFun h3 _).symm, (congrFun h2 _).trans (congrFun h4 _).symm⟩

/-- The germs in the manifold: the middle lies in the tube `T` of the new core. -/
def middleGerm {X : Type*} (e : ℝ) (i₀ : Fin m) (χ : E3 → X) (T : ℝ × ℂ → X) (r : ℝ) (l : Fin m)
    (q : ℝ × ℂ) : X :=
  if l = i₀ ∧ innerWeight q.1 ≠ 0 then
    T (e * (narrow r q.2).im, middlePos q.1 + (narrow r q.2).re * Complex.I)
  else χ (spaceGerm hex p e i₀ l (q.1, narrow r q.2))

end HandleCalculus

end

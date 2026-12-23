/-
The energy of the logarithm of the difference of two solutions.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Planar
import Canon.Lemmas.FurtherProofs.BorderedCells.Absorption
import Canon.Lemmas.FurtherProofs.BorderedCells.ValueForm

/-!
# The energy of the logarithm of a difference

Let two maps of an open set of the plane to the strip be holomorphic for complex structures that
depend on the point and on the real part, the structures of the second within `ε` of those of the
first.  Let `w` be a positive function whose square is superharmonic for all the structures, such
that `w` times the difference `P` of the real parts is small near the boundary.  Then, where this
product exceeds a number `δ ≥ ε`, the energy of the logarithm of `P` is bounded, and the bound does
not depend on `δ` or the second map.

## Main definitions

* `FurtherProofs.BorderedCells.IsCompared`: the two maps.

## Main results

* `FurtherProofs.BorderedCells.IsCompared.setIntegral_cutOffDeriv_le`: the bound.
-/

open Set MeasureTheory Filter Topology
open BorderedFloer.CurveBootstrap (area)
open FloerTheory.BorderedNice (setIntegral_wedge_eq_zero)

noncomputable section

namespace FurtherProofs.BorderedCells

/-- Two maps `p₀ + q₀ i` and `p₁ + q₁ i` of an open set to the strip, the first holomorphic for the
structures `κ r` at the value `r` of its real part, the second for structures within `ε` of those. -/
structure IsCompared (Ω : Set ℂ) (κ : ℝ → ℂ → ℂ →L[ℝ] ℂ) (T : ℂ → ℂ →L[ℝ] ℂ)
    (p₀ q₀ p₁ q₁ : ℂ → ℝ) (M L ε : ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen Ω
  /-- The first map is smooth. -/
  contDiffOn₀ : ContDiffOn ℝ 2 p₀ Ω ∧ ContDiffOn ℝ 2 q₀ Ω
  /-- The second map is smooth. -/
  contDiffOn₁ : ContDiffOn ℝ 2 p₁ Ω ∧ ContDiffOn ℝ 2 q₁ Ω
  /-- The real parts lie in the open unit interval. -/
  mem_Ioo : ∀ z ∈ Ω, p₀ z ∈ Ioo (0 : ℝ) 1 ∧ p₁ z ∈ Ioo (0 : ℝ) 1
  /-- The structures `κ r` are complex structures. -/
  sq_apply : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ω, ∀ v, κ r z (κ r z v) = -v
  /-- They are bounded. -/
  norm_le : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ω, ‖κ r z‖ ≤ M
  /-- They depend on the value in a Lipschitz way. -/
  lipschitz : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ω, ‖κ r z - κ s z‖ ≤ L * |r - s|
  /-- The structures of the second map are complex structures that keep the orientation. -/
  sq_apply₁ : ∀ z ∈ Ω, ∀ v, T z (T z v) = -v ∧ 0 ≤ area v (T z v)
  /-- They are bounded. -/
  norm_le₁ : ∀ z ∈ Ω, ‖T z‖ ≤ M
  /-- They are near those of the first. -/
  close : ∀ z ∈ Ω, ‖T z - κ (p₁ z) z‖ ≤ ε
  /-- The first map is holomorphic. -/
  fderiv_im₀ : ∀ z ∈ Ω, fderiv ℝ q₀ z = -(fderiv ℝ p₀ z).comp (κ (p₀ z) z)
  /-- The second map is holomorphic. -/
  fderiv_im₁ : ∀ z ∈ Ω, fderiv ℝ q₁ z = -(fderiv ℝ p₁ z).comp (T z)

namespace IsCompared

variable {Ω K : Set ℂ} {κ : ℝ → ℂ → ℂ →L[ℝ] ℂ} {T : ℂ → ℂ →L[ℝ] ℂ} {p₀ q₀ p₁ q₁ w : ℂ → ℝ}
  {M L ε σ δ : ℝ} (h : IsCompared Ω κ T p₀ q₀ p₁ q₁ M L ε)
include h

/-- The differential of the difference of the imaginary parts is, up to the composition with the
structure, that of the difference of the real parts and a multiple of the first differential. -/
theorem fderiv_im_sub {z : ℂ} (hz : z ∈ Ω) :
    ∃ b : ℂ →L[ℝ] ℝ, ‖b‖ ≤ ‖fderiv ℝ p₀ z‖ * (L * |p₁ z - p₀ z| + ε) ∧
      fderiv ℝ q₁ z - fderiv ℝ q₀ z = -(fderiv ℝ p₁ z - fderiv ℝ p₀ z).comp (T z) - b := by
  refine ⟨(fderiv ℝ p₀ z).comp (T z - κ (p₀ z) z), ?_, ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have e : T z - κ (p₀ z) z = (T z - κ (p₁ z) z) + (κ (p₁ z) z - κ (p₀ z) z) := by abel
    rw [e, add_comm (L * _)]
    exact (norm_add_le _ _).trans (add_le_add (h.close z hz)
      (h.lipschitz _ (h.mem_Ioo z hz).2 _ (h.mem_Ioo z hz).1 z hz))
  · rw [h.fderiv_im₀ z hz, h.fderiv_im₁ z hz, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp]
    abel

/-- **The energy of the logarithm.**  Against the derivative of the cut-off at the weighted difference
the square of its differential integrates to at most a multiple of `δ`. -/
theorem setIntegral_cutOffDeriv_le (hM : 1 ≤ M) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hσ : σ = 1 ∨ σ = -1)
    (hw : ContDiffOn ℝ 2 w Ω) (hw1 : ∀ z ∈ Ω, w z ∈ Ioc (0 : ℝ) 1)
    (hη : ContDiffOn ℝ 1 (fun q : ℝ × ℂ => (fderiv ℝ (fun y => w y ^ 2) q.2).comp (κ q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ω))
    (hcurl : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ω,
      0 ≤ fderiv ℝ (fun y => (fderiv ℝ (fun y => w y ^ 2) y).comp (κ r y)) z 1 Complex.I -
        fderiv ℝ (fun y => (fderiv ℝ (fun y => w y ^ 2) y).comp (κ r y)) z Complex.I 1)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hout : ∀ z ∈ Ω, z ∉ K → σ * (p₁ z - p₀ z) * w z ≤ δ)
    (he : IntegrableOn (fun z => w z * ‖fderiv ℝ p₀ z‖ ^ 2 + ‖fderiv ℝ w z‖ ^ 2 / w z) Ω) :
    ∫ z in Ω, cutOffDeriv δ (σ * (p₁ z - p₀ z) * w z) *
        (w z ^ 3 * ‖fderiv ℝ p₁ z - fderiv ℝ p₀ z‖ ^ 2) ≤
      4000 * M ^ 4 * (L + 1) ^ 2 * δ *
        ∫ z in Ω, (w z * ‖fderiv ℝ p₀ z‖ ^ 2 + ‖fderiv ℝ w z‖ ^ 2 / w z) := by
  have hΩ := h.isOpen
  have hM0 : 0 < M := one_pos.trans_le hM
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hp₀ := h.contDiffOn₀.1.of_le h12
  have hp₁ := h.contDiffOn₁.1.of_le h12
  have hwc := hw.of_le h12
  have hd : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ 1 g Ω → ∀ z ∈ Ω, DifferentiableAt ℝ g z := fun hg z hz =>
    (hg.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hdc : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ 1 g Ω → ContinuousOn (fderiv ℝ g) Ω := fun hg =>
    hg.continuousOn_fderiv_of_isOpen hΩ le_rfl
  set P : ℂ → ℝ := fun z => σ * (p₁ z - p₀ z)
  set Q : ℂ → ℝ := fun z => σ * (q₁ z - q₀ z)
  have hP : ContDiffOn ℝ 1 P Ω := contDiffOn_const.mul (hp₁.sub hp₀)
  have hQ : ContDiffOn ℝ 2 Q Ω := contDiffOn_const.mul (h.contDiffOn₁.2.sub h.contDiffOn₀.2)
  set R : ℂ → ℝ := fun z => P z * w z
  have hR : ContDiffOn ℝ 1 R Ω := hP.mul hwc
  set S : ℂ → ℝ := fun z => cutOff δ (R z)
  have hS : ContDiffOn ℝ 1 S Ω := (contDiff_cutOff hδ).comp_contDiffOn hR
  have hS0 : ∀ z ∈ Ω, z ∉ K → S z = 0 := fun z hz hzK => cutOff_eq_zero hδ (hout z hz hzK)
  set G : ℂ → ℝ := fun z => w z ^ 2
  have hG : ContDiffOn ℝ 2 G Ω := hw.pow 2
  set η : ℝ → ℂ → ℂ →L[ℝ] ℝ := fun r y => (fderiv ℝ G y).comp (κ r y)
  have hPd : ∀ z ∈ Ω, fderiv ℝ P z = σ • (fderiv ℝ p₁ z - fderiv ℝ p₀ z) := fun z hz => by
    exact (((hd hp₁ z hz).hasFDerivAt.sub (hd hp₀ z hz).hasFDerivAt).const_mul σ).fderiv
  have hQd : ∀ z ∈ Ω, fderiv ℝ Q z = σ • (fderiv ℝ q₁ z - fderiv ℝ q₀ z) := fun z hz => by
    exact (((hd (h.contDiffOn₁.2.of_le h12) z hz).hasFDerivAt.sub
      (hd (h.contDiffOn₀.2.of_le h12) z hz).hasFDerivAt).const_mul σ).fderiv
  have hGd : ∀ z ∈ Ω, fderiv ℝ G z = (2 * w z) • fderiv ℝ w z := fun z hz => by
    simp only [G]
    rw [fderiv_fun_pow 2 (hd hwc z hz)]
    simp
  have hSd : ∀ z ∈ Ω, fderiv ℝ S z =
      cutOffDeriv δ (R z) • (w z • fderiv ℝ P z + P z • fderiv ℝ w z) := fun z hz => by
    have hRz : HasFDerivAt R (P z • fderiv ℝ w z + w z • fderiv ℝ P z) z :=
      (hd hP z hz).hasFDerivAt.mul (hd hwc z hz).hasFDerivAt
    rw [show fderiv ℝ S z = _ from ((hasDerivAt_cutOff hδ (R z)).comp_hasFDerivAt z hRz).fderiv,
      add_comm]
  have hPabs : ∀ z, |p₁ z - p₀ z| = |P z| := fun z => by simp only [P, abs_mul, hσa, one_mul]
  have hSP : ∀ z ∈ Ω, 0 ≤ S z * P z := fun z hz => by
    rcases le_or_gt (R z) δ with hle | hlt
    · simp only [S, cutOff_eq_zero hδ hle, zero_mul, le_refl]
    · refine mul_nonneg (cutOff_mem hδ _).1 (le_of_lt ?_)
      by_contra hneg
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) (hw1 z hz).1.le
      simp only [R] at hlt
      linarith
  have hηle : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ω, ‖η r z‖ ≤ M * (2 * w z * ‖fderiv ℝ w z‖) := by
    intro r hr z hz
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [hGd z hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(hw1 z hz).1]), mul_comm M]
    exact mul_le_mul_of_nonneg_left (h.norm_le r hr z hz)
      (mul_nonneg (by linarith [(hw1 z hz).1]) (norm_nonneg _))
  have hcc : ContinuousOn (fun z => M * (2 * w z * ‖fderiv ℝ w z‖)) Ω :=
    continuousOn_const.mul ((continuousOn_const.mul hwc.continuousOn).mul (hdc hwc).norm)
  -- the products with the fields at the two functions
  set X : ℂ → ℝ := fun z => σ * (S z * (wedge (fderiv ℝ p₁ z) (η (p₁ z) z) -
    wedge (fderiv ℝ p₀ z) (η (p₀ z) z)))
  have hX : ∫ z in Ω, X z ≤
      ∫ z in Ω, 2 * (‖fderiv ℝ S z‖ * |P z| * (M * (2 * w z * ‖fderiv ℝ w z‖))) := by
    rcases hσ with hσ1 | hσ1
    · have := setIntegral_wedge_sub_le hΩ hK hKΩ hη hp₀ hp₁ (fun z hz => (h.mem_Ioo z hz).1)
        (fun z hz => (h.mem_Ioo z hz).2) hS hS0 (fun z hz => by simpa [P, hσ1] using hSP z hz)
        hcurl hcc hηle
      simpa only [X, hσ1, one_mul, hPabs] using this
    · have := setIntegral_wedge_sub_le hΩ hK hKΩ hη hp₁ hp₀ (fun z hz => (h.mem_Ioo z hz).2)
        (fun z hz => (h.mem_Ioo z hz).1) hS hS0 (fun z hz => by simpa [P, hσ1] using hSP z hz)
        hcurl hcc hηle
      simp only [abs_sub_comm (p₀ _), hPabs] at this
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) this
      simp only [X, hσ1]
      ring
  -- integration by parts against the difference of the imaginary parts
  have hout' : ∀ {g : ℂ → ℝ}, (∀ z ∈ Ω, z ∉ K → g z = 0) → ∀ z ∈ Ω, z ∉ K → fderiv ℝ g z = 0 :=
    fun {g} hg z hz hzK => by
      have he : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hΩ.mem_nhds hz, hK.isClosed.isOpen_compl.mem_nhds hzK] with w h1 h2
          using hg w h1 h2
      rw [he.fderiv_eq, fderiv_const_apply]
  have hwedge : ∀ {a b : ℂ → ℂ →L[ℝ] ℝ}, ContinuousOn a Ω → ContinuousOn b Ω →
      ContinuousOn (fun z => wedge (a z) (b z)) Ω := fun ha hb =>
    ((ha.clm_apply continuousOn_const).mul (hb.clm_apply continuousOn_const)).sub
      ((ha.clm_apply continuousOn_const).mul (hb.clm_apply continuousOn_const))
  have hdQ : ContinuousOn (fderiv ℝ Q) Ω := hdc (hQ.of_le h12)
  have hdG : ContinuousOn (fderiv ℝ G) Ω := hdc (hG.of_le h12)
  have hA1 : IntegrableOn (fun z => G z * wedge (fderiv ℝ S z) (fderiv ℝ Q z)) Ω :=
    integrableOn_of_eq_zero hΩ hK hKΩ (hG.continuousOn.mul (hwedge (hdc hS) hdQ))
      fun z hz hzK => by simp [hout' hS0 z hz hzK, wedge]
  have hA2 : IntegrableOn (fun z => S z * wedge (fderiv ℝ G z) (fderiv ℝ Q z)) Ω :=
    integrableOn_of_eq_zero hΩ hK hKΩ (hS.continuousOn.mul (hwedge hdG hdQ))
      fun z hz hzK => by rw [hS0 z hz hzK, zero_mul]
  have hY : IntegrableOn (fun z => 2 * (‖fderiv ℝ S z‖ * |P z| * (M * (2 * w z * ‖fderiv ℝ w z‖))))
      Ω := integrableOn_of_eq_zero hΩ hK hKΩ
    (continuousOn_const.mul (((hdc hS).norm.mul hP.continuousOn.abs).mul hcc))
      fun z hz hzK => by simp [hout' hS0 z hz hzK]
  have hZ : IntegrableOn (fun z => 4 * ε * S z * (w z * ‖fderiv ℝ w z‖) * ‖fderiv ℝ p₁ z‖) Ω :=
    integrableOn_of_eq_zero hΩ hK hKΩ
      (((continuousOn_const.mul hS.continuousOn).mul (hwc.continuousOn.mul (hdc hwc).norm)).mul
        (hdc hp₁).norm) fun z hz hzK => by simp [hS0 z hz hzK]
  have hXi : IntegrableOn X Ω := by
    have hη' : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ 1 g Ω → (∀ z ∈ Ω, g z ∈ Ioo (0 : ℝ) 1) →
        ContinuousOn (fun z => η (g z) z) Ω := fun hg hgm =>
      hη.continuousOn.comp (hg.continuousOn.prodMk continuousOn_id) fun z hz => ⟨hgm z hz, hz⟩
    exact integrableOn_of_eq_zero hΩ hK hKΩ
      (continuousOn_const.mul (hS.continuousOn.mul
        ((hwedge (hdc hp₁) (hη' hp₁ fun z hz => (h.mem_Ioo z hz).2)).sub
          (hwedge (hdc hp₀) (hη' hp₀ fun z hz => (h.mem_Ioo z hz).1)))))
      fun z hz hzK => by simp only [X, hS0 z hz hzK, zero_mul, mul_zero]
  have hparts : ∫ z in Ω, G z * wedge (fderiv ℝ S z) (fderiv ℝ Q z) =
      -∫ z in Ω, S z * wedge (fderiv ℝ G z) (fderiv ℝ Q z) := by
    rw [eq_neg_iff_add_eq_zero, ← integral_add hA1 hA2]
    have h0 := setIntegral_wedge_eq_zero (F := fun z => G z * S z) (b := Q) hΩ hK hKΩ
      ((hG.of_le h12).mul hS) (fun z hz hzK => by rw [hS0 z hz hzK, mul_zero]) hQ
    rw [← h0]
    refine setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
    have e : fderiv ℝ (fun z => G z * S z) z = G z • fderiv ℝ S z + S z • fderiv ℝ G z :=
      ((hd (hG.of_le h12) z hz).hasFDerivAt.mul (hd hS z hz).hasFDerivAt).fderiv
    simp only [e, wedge, add_apply, smul_apply, smul_eq_mul]
    ring
  have hle : ∫ z in Ω, G z * wedge (fderiv ℝ S z) (fderiv ℝ Q z) ≤
      (∫ z in Ω, 2 * (‖fderiv ℝ S z‖ * |P z| * (M * (2 * w z * ‖fderiv ℝ w z‖)))) +
        ∫ z in Ω, 4 * ε * S z * (w z * ‖fderiv ℝ w z‖) * ‖fderiv ℝ p₁ z‖ := by
    rw [hparts, ← integral_neg]
    refine (setIntegral_mono_on hA2.fun_neg (hXi.fun_add hZ) hΩ.measurableSet fun z hz => ?_).trans
      ((integral_add hXi hZ).trans_le (add_le_add hX le_rfl))
    set a := fderiv ℝ p₁ z
    set E := T z - κ (p₁ z) z
    have hE : ‖E‖ ≤ ε := h.close z hz
    have e1 : wedge (fderiv ℝ G z) (a.comp (κ (p₁ z) z)) = wedge a (η (p₁ z) z) :=
      wedge_comp_comm (h.sq_apply _ (h.mem_Ioo z hz).2 z hz) _ _
    have e0 : wedge (fderiv ℝ G z) ((fderiv ℝ p₀ z).comp (κ (p₀ z) z)) =
        wedge (fderiv ℝ p₀ z) (η (p₀ z) z) :=
      wedge_comp_comm (h.sq_apply _ (h.mem_Ioo z hz).1 z hz) _ _
    have eT : a.comp (T z) = a.comp (κ (p₁ z) z) + a.comp E := by
      rw [← ContinuousLinearMap.comp_add]
      simp [E]
    have e : -(S z * wedge (fderiv ℝ G z) (fderiv ℝ Q z)) =
        X z + σ * S z * wedge (fderiv ℝ G z) (a.comp E) := by
      rw [hQd z hz, wedge_smul, wedge_sub, h.fderiv_im₀ z hz, h.fderiv_im₁ z hz, wedge_neg,
        wedge_neg, eT, wedge_add, e1, e0]
      simp only [X]
      ring
    rw [e]
    refine add_le_add le_rfl ((le_abs_self _).trans ?_)
    have hS' := (cutOff_mem hδ (R z)).1
    rw [abs_mul, abs_mul, hσa, one_mul, abs_of_nonneg hS']
    have hb : ‖fderiv ℝ G z‖ = 2 * w z * ‖fderiv ℝ w z‖ := by
      rw [hGd z hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(hw1 z hz).1])]
    calc S z * |wedge (fderiv ℝ G z) (a.comp E)|
        ≤ S z * (2 * (2 * w z * ‖fderiv ℝ w z‖ * (‖a‖ * ε))) := by
          refine mul_le_mul_of_nonneg_left ((abs_wedge_le _ _).trans ?_) hS'
          rw [hb]
          have := (hw1 z hz).1.le
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
      _ = _ := by ring
  -- the pointwise inequality
  set e : ℂ → ℝ := fun z => w z * ‖fderiv ℝ p₀ z‖ ^ 2 + ‖fderiv ℝ w z‖ ^ 2 / w z
  set N : ℂ → ℝ := fun z => cutOffDeriv δ (R z) * (w z ^ 3 * ‖fderiv ℝ p₁ z - fderiv ℝ p₀ z‖ ^ 2)
  have hNi : IntegrableOn N Ω :=
    integrableOn_of_eq_zero hΩ hK hKΩ (((continuous_cutOffDeriv hδ).comp_continuousOn
      hR.continuousOn).mul ((hwc.continuousOn.pow 3).mul (((hdc hp₁).sub (hdc hp₀)).norm.pow 2)))
      fun z hz hzK => by simp only [N, cutOffDeriv_eq_zero hδ (hout z hz hzK), R, P, zero_mul]
  have hpoint : ∀ z ∈ Ω, N z / (8 * M) ≤ G z * wedge (fderiv ℝ S z) (fderiv ℝ Q z) -
      2 * (‖fderiv ℝ S z‖ * |P z| * (M * (2 * w z * ‖fderiv ℝ w z‖))) -
        4 * ε * S z * (w z * ‖fderiv ℝ w z‖) * ‖fderiv ℝ p₁ z‖ +
          500 * M ^ 3 * (L + 1) ^ 2 * δ * e z := by
    intro z hz
    obtain ⟨hw0, hw1'⟩ := hw1 z hz
    rcases le_or_gt (R z) δ with hRδ | hRδ
    · have hN0 : N z = 0 := by simp only [N, cutOffDeriv_eq_zero hδ hRδ, zero_mul]
      have hS0' : S z = 0 := cutOff_eq_zero hδ hRδ
      have hdS0 : fderiv ℝ S z = 0 := by rw [hSd z hz, cutOffDeriv_eq_zero hδ hRδ, zero_smul]
      have he0 : 0 ≤ e z := by positivity
      rw [hN0, hS0', hdS0]
      simp only [wedge, zero_apply, zero_mul, sub_self, mul_zero, norm_zero, zero_div, zero_add]
      positivity
    have hP0 : 0 < P z := by
      by_contra hneg
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) hw0.le
      simp only [R] at hRδ
      linarith
    have hP1 : P z ≤ 1 := by
      rw [← abs_of_pos hP0, ← hPabs]
      obtain ⟨h0, h1⟩ := h.mem_Ioo z hz
      rw [abs_le]
      constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    have hεP : ε ≤ P z := hεδ.trans (hRδ.le.trans (mul_le_of_le_one_right hP0.le hw1'))
    obtain ⟨b, hb, hbe⟩ := h.fderiv_im_sub hz
    obtain ⟨hT2, hTpos⟩ := forall_and.1 (h.sq_apply₁ z hz)
    set a := fderiv ℝ P z with ha
    set D := ‖a‖
    set A := ‖fderiv ℝ p₀ z‖
    set W := ‖fderiv ℝ w z‖
    set q := cutOffDeriv δ (R z)
    have hq0 : 0 ≤ q := cutOffDeriv_nonneg hδ _
    have hD : ‖fderiv ℝ p₁ z - fderiv ℝ p₀ z‖ = D := by
      simp only [D, ha, hPd z hz, norm_smul, Real.norm_eq_abs, hσa, one_mul]
    have hb' : ‖σ • b‖ ≤ (L + 1) * (A * P z) := by
      rw [norm_smul, Real.norm_eq_abs, hσa, one_mul]
      refine hb.trans ?_
      rw [hPabs, abs_of_pos hP0]
      calc A * (L * P z + ε) ≤ A * (L * P z + P z) := by gcongr
        _ = _ := by ring
    have hdQz : fderiv ℝ Q z = -a.comp (T z) - σ • b := by
      rw [hQd z hz, hbe, ha, hPd z hz, smul_sub, smul_neg, ContinuousLinearMap.smul_comp]
    have hdQn : ‖fderiv ℝ Q z‖ ≤ M * D + (L + 1) * (A * P z) := by
      rw [hdQz]
      refine (norm_sub_le _ _).trans (add_le_add ?_ hb')
      rw [norm_neg, mul_comm M]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (h.norm_le₁ z hz) (norm_nonneg _))
    have k1 : D ^ 2 / (4 * M) - 2 * (D * ((L + 1) * (A * P z))) ≤ wedge a (fderiv ℝ Q z) := by
      have h1 := norm_sq_le_neg_wedge hT2 hTpos (h.norm_le₁ z hz) a
      have h2 : wedge a (σ • b) ≤ 2 * (D * ((L + 1) * (A * P z))) :=
        (le_abs_self _).trans ((abs_wedge_le _ _).trans (by gcongr))
      rw [hdQz, wedge_sub, wedge_neg]
      have h3 : D ^ 2 / (4 * M) ≤ -wedge a (a.comp (T z)) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have k2 : -(2 * (W * (M * D + (L + 1) * (A * P z)))) ≤
        wedge (fderiv ℝ w z) (fderiv ℝ Q z) :=
      (neg_le_neg ((abs_wedge_le _ _).trans (by gcongr))).trans (neg_abs_le _)
    have hdS : ‖fderiv ℝ S z‖ ≤ q * (w z * D + P z * W) := by
      rw [hSd z hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq0]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) hq0
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw0, abs_of_pos hP0]
    have hA1' : q * (w z ^ 3 * (D ^ 2 / (4 * M) - 2 * (D * ((L + 1) * (A * P z)))) -
        w z ^ 2 * P z * (2 * (W * (M * D + (L + 1) * (A * P z))))) ≤
          G z * wedge (fderiv ℝ S z) (fderiv ℝ Q z) := by
      rw [hSd z hz, smul_wedge, add_wedge, smul_wedge, smul_wedge]
      have m1 := mul_le_mul_of_nonneg_left k1 (pow_pos hw0 3).le
      have m2 := mul_le_mul_of_nonneg_left k2 (mul_pos (pow_pos hw0 2) hP0).le
      calc _ ≤ q * (w z ^ 3 * wedge a (fderiv ℝ Q z) +
            w z ^ 2 * P z * wedge (fderiv ℝ w z) (fderiv ℝ Q z)) :=
            mul_le_mul_of_nonneg_left (by linarith) hq0
        _ = _ := by
            simp only [G]
            ring
    have hY' : 2 * (‖fderiv ℝ S z‖ * |P z| * (M * (2 * w z * W))) ≤
        q * (w z * D + P z * W) * (4 * M * (P z * w z * W)) := by
      rw [abs_of_pos hP0]
      calc _ = ‖fderiv ℝ S z‖ * (4 * M * (P z * w z * W)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdS (by positivity)
    have hZ' : 4 * ε * S z * (w z * W) * ‖fderiv ℝ p₁ z‖ ≤
        4 * ε * S z * (w z * W) * (D + A) := by
      have hS' := (cutOff_mem hδ (R z)).1
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hD]
      exact (norm_le_norm_sub_add _ _)
    have key := absorb (D := D) (A := A) (W := W) hM hL hw0 hw1' hP1 (norm_nonneg _)
      (norm_nonneg _) hδ hε hεδ hRδ
    have e0 : N z = q * (w z ^ 3 * D ^ 2) := by simp only [N, hD, q]
    have e1 : cutOffDeriv δ (P z * w z) = q := rfl
    have e2 : cutOff δ (P z * w z) = S z := rfl
    have e3 : e z = w z * A ^ 2 + W ^ 2 / w z := rfl
    rw [e1, e2] at key
    rw [e0, e3]
    refine key.trans (add_le_add ?_ le_rfl)
    refine le_trans (le_of_eq ?_) (sub_le_sub (sub_le_sub hA1' hY') hZ')
    ring
  have hint : ∫ z in Ω, N z / (8 * M) ≤ 500 * M ^ 3 * (L + 1) ^ 2 * δ * ∫ z in Ω, e z := by
    refine (setIntegral_mono_on (hNi.div_const _) (((hA1.fun_sub hY).fun_sub hZ).fun_add
      (he.const_mul _)) hΩ.measurableSet hpoint).trans ?_
    rw [integral_add ((hA1.fun_sub hY).fun_sub hZ) (he.const_mul _),
      integral_sub (hA1.fun_sub hY) hZ, integral_sub hA1 hY,
      integral_const_mul (500 * M ^ 3 * (L + 1) ^ 2 * δ) e]
    linarith
  rw [integral_div, div_le_iff₀ (by positivity)] at hint
  refine hint.trans (le_of_eq ?_)
  ring

end IsCompared

end FurtherProofs.BorderedCells

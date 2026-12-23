/-
Stokes' theorem for one-forms on the half plane, between half circles.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# One-forms on the half plane

Let a one-form on the closed half plane vanish on vectors along the real line.  The integral of its
exterior derivative over a half disc without smaller half discs is the difference of its integrals
over the half circles.  For one half annulus this is the divergence theorem in polar coordinates;
in general the form is extended over one hole after the other.

## Main definitions

* `KnotContact.Compactness.halfCurl A`: the exterior derivative of the one-form `A`.
* `KnotContact.Compactness.halfIntegral A x r`: its integral over a half circle.

## Main results

* `KnotContact.Compactness.setIntegral_polar`: integrals in polar coordinates.
* `KnotContact.Compactness.setIntegral_sector`: Stokes' theorem for a sector.
* `KnotContact.Compactness.setIntegral_halfCurl_annulus`: Stokes' theorem for a half annulus.
* `KnotContact.Compactness.setIntegral_halfCurl`: the same for a half disc with holes.
-/

open MeasureTheory Set Metric
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Compactness

/-- The value on `(1, i)` of the exterior derivative of a one-form on the closed half plane. -/
def halfCurl (A : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  fderivWithin ℝ A upperHalf z 1 Complex.I - fderivWithin ℝ A upperHalf z Complex.I 1

/-- The integral of a one-form over the half circle of radius `r` about the real point `x`, from
the right to the left. -/
def halfIntegral (A : ℂ → ℂ →L[ℝ] ℝ) (x r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, A (x + r * Complex.exp (t * Complex.I))
    (r * Complex.exp (t * Complex.I) * Complex.I)

variable {A A' : ℂ → ℂ →L[ℝ] ℝ} {N : Set ℂ} {x r s : ℝ}

private theorem hasFDerivAt_exp (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (q.2 * Complex.I))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.exp (q.2 * Complex.I) * Complex.I))
      q := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (q.2 * Complex.I) * Complex.I) q.2 := by
    simpa using ((hasDerivAt_id (q.2 : ℂ)).mul_const Complex.I).cexp.comp_ofReal
  refine (h1.hasFDerivAt.comp q hasFDerivAt_snd).congr_fderiv ?_
  ext <;> simp

private theorem hasFDerivAt_polar (x : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (x : ℂ) + q.1 * Complex.exp (q.2 * Complex.I))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.exp (q.2 * Complex.I)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (q.1 * Complex.exp (q.2 * Complex.I) * Complex.I)) q := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul (hasFDerivAt_exp q)).const_add (x : ℂ)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun q => by simp)
  ext <;> simp [mul_assoc]

/-- The derivatives within the half plane are continuous. -/
theorem continuousOn_fderivWithin_upperHalf (hN : IsOpen N)
    (hA : ContDiffOn ℝ 1 A (N ∩ upperHalf)) :
    ContinuousOn (fderivWithin ℝ A upperHalf) (N ∩ upperHalf) := by
  have hu : UniqueDiffOn ℝ (N ∩ upperHalf) := by
    rw [inter_comm]
    exact (show UniqueDiffOn ℝ upperHalf from fun z hz => uniqueDiffWithinAt_upper hz).inter hN
  refine (hA.continuousOn_fderivWithin hu le_rfl).congr fun z hz => ?_
  rw [inter_comm, fderivWithin_inter (hN.mem_nhds hz.1)]

theorem continuousOn_halfCurl (hN : IsOpen N) (hA : ContDiffOn ℝ 1 A (N ∩ upperHalf)) :
    ContinuousOn (halfCurl A) (N ∩ upperHalf) := by
  have h := continuousOn_fderivWithin_upperHalf hN hA
  exact ((h.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
    ((h.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- Integrals in polar coordinates about a real point. -/
theorem setIntegral_polar {W : Set ℂ} {Q : Set (ℝ × ℝ)} (hW : MeasurableSet W)
    (hQ : MeasurableSet Q) (hQ' : Q ⊆ polarCoord.target)
    (h : ∀ q ∈ polarCoord.target, x + q.1 * Complex.exp (q.2 * Complex.I) ∈ W ↔ q ∈ Q)
    (f : ℂ → ℝ) :
    ∫ z in W, f z = ∫ q in Q, q.1 * f (x + q.1 * Complex.exp (q.2 * Complex.I)) := by
  rw [← integral_indicator hW, ← integral_add_left_eq_self _ (x : ℂ),
    ← Complex.integral_comp_polarCoord_symm, ← inter_eq_right.2 hQ', ← setIntegral_indicator hQ]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
  have h1 : Complex.polarCoord.symm q = q.1 * Complex.exp (q.2 * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    push_cast
    rfl
  by_cases hqW : q ∈ Q
  · simp [h1, indicator_of_mem ((h q hq).2 hqW), indicator_of_mem hqW]
  · simp [h1, indicator_of_notMem (mt (h q hq).1 hqW), indicator_of_notMem hqW]

/-- Integrals over half annuli in polar coordinates. -/
theorem setIntegral_halfAnnulus (f : ℂ → ℝ) (hs : 0 ≤ s) :
    ∫ z in {z : ℂ | 0 < z.im ∧ s < ‖z - x‖ ∧ ‖z - x‖ < r}, f z =
      ∫ q in Ioo s r ×ˢ Ioo 0 Real.pi, q.1 * f (x + q.1 * Complex.exp (q.2 * Complex.I)) := by
  have hW : IsOpen {z : ℂ | 0 < z.im ∧ s < ‖z - x‖ ∧ ‖z - x‖ < r} :=
    (isOpen_lt continuous_const Complex.continuous_im).and
      ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const))
  refine setIntegral_polar hW.measurableSet (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun q hq => ⟨hs.trans_lt hq.1.1, by linarith [hq.2.1, Real.pi_pos], hq.2.2⟩) (fun q hq => ?_) f
  have h0 : 0 < q.1 := hq.1
  have h3 : 0 < Real.sin q.2 ↔ 0 < q.2 :=
    ⟨fun h => not_le.1 fun h' => h.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h' hq.2.1.le),
      fun h => Real.sin_pos_of_pos_of_lt_pi h hq.2.2⟩
  simp [Complex.exp_ofReal_mul_I_im, Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h0, h3, hq.2.2]
  tauto

/-- **Stokes' theorem for a sector**, in polar coordinates: `B` is the derivative of the one-form
`A` inside. -/
theorem setIntegral_sector {B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {M : Set ℂ} {α β : ℝ} (hsr : s ≤ r)
    (hαβ : α ≤ β) (hA : ContinuousOn A M) (hB : ContinuousOn B M)
    (hM : ∀ ρ ∈ Icc s r, ∀ t ∈ Icc α β, (x : ℂ) + ρ * Complex.exp (t * Complex.I) ∈ M)
    (hd : ∀ ρ ∈ Ioo s r, ∀ t ∈ Ioo α β, HasFDerivAt A (B (x + ρ * Complex.exp (t * Complex.I)))
      (x + ρ * Complex.exp (t * Complex.I))) :
    ∫ q in Ioo s r ×ˢ Ioo α β, q.1 *
        (B (x + q.1 * Complex.exp (q.2 * Complex.I)) 1 Complex.I -
          B (x + q.1 * Complex.exp (q.2 * Complex.I)) Complex.I 1) =
      (∫ ρ in s..r, -A (x + ρ * Complex.exp (β * Complex.I)) (Complex.exp (β * Complex.I))) -
        (∫ ρ in s..r, -A (x + ρ * Complex.exp (α * Complex.I)) (Complex.exp (α * Complex.I))) +
          (∫ t in α..β, A (x + r * Complex.exp (t * Complex.I))
            (r * Complex.exp (t * Complex.I) * Complex.I)) -
              ∫ t in α..β, A (x + s * Complex.exp (t * Complex.I))
                (s * Complex.exp (t * Complex.I) * Complex.I) := by
  set P : ℝ × ℝ → ℂ := fun q => x + q.1 * Complex.exp (q.2 * Complex.I) with hP
  set e : ℝ × ℝ → ℂ := fun q => Complex.exp (q.2 * Complex.I) with he
  set b : ℝ × ℝ → ℂ := fun q => q.1 * Complex.exp (q.2 * Complex.I) * Complex.I with hb
  have hP' := hasFDerivAt_polar x
  have hb' (q : ℝ × ℝ) := (hasFDerivAt_polar 0 q).mul_const Complex.I
  simp only [Complex.ofReal_zero, zero_add] at hb'
  have hPm : MapsTo P (Icc (s, α) (r, β)) M := by
    rintro ⟨ρ, t⟩ hq
    rw [Icc_prod_eq] at hq
    exact hM ρ hq.1 t hq.2
  have hcont : ContinuousOn P (Icc (s, α) (r, β)) :=
    fun q _ => (hP' q).continuousAt.continuousWithinAt
  have hAP : ContinuousOn (fun q => A (P q)) (Icc (s, α) (r, β)) := hA.comp hcont hPm
  have hBP : ContinuousOn (fun q => B (P q)) (Icc (s, α) (r, β)) := hB.comp hcont hPm
  let P' (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b q)
  let f' (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := (A (P q)).comp (Complex.I • P' q) +
    ((B (P q)).comp (P' q)).flip (b q)
  let g' (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := -((A (P q)).comp ((ContinuousLinearMap.snd ℝ ℝ
    ℝ).smulRight (e q * Complex.I)) + ((B (P q)).comp (P' q)).flip (e q))
  have hdiv (q : ℝ × ℝ) : f' q (1, 0) + g' q (0, 1) =
      q.1 * (B (P q) 1 Complex.I - B (P q) Complex.I 1) := by
    have h := FloerAnalysis.CPT.sub_eq_mul_sub (B (P q)) (e q) (b q)
    have h1 : (e q).re * (b q).im - (e q).im * (b q).re = q.1 := by
      simp [he, hb, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linear_combination q.1 * Real.sin_sq_add_cos_sq q.2
    rw [h1] at h
    rw [← h]
    simp only [f', g', P', add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero,
      zero_add, smul_eq_mul, mul_comm Complex.I]
    ring
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le
    (fun q => A (P q) (b q)) (fun q => -A (P q) (e q)) f' g' (s, α) (r, β) ⟨hsr, hαβ⟩ ∅
    countable_empty (hAP.clm_apply fun q _ => (hb' q).continuousAt.continuousWithinAt)
    (hAP.clm_apply fun q _ => (hasFDerivAt_exp q).continuousAt.continuousWithinAt).neg
    (fun q hq => ((hd q.1 hq.1.1 q.2 hq.1.2).comp q (hP' q)).clm_apply (hb' q))
    (fun q hq => (((hd q.1 hq.1.1 q.2 hq.1.2).comp q (hP' q)).clm_apply (hasFDerivAt_exp q)).neg)
    (by
      simp_rw [hdiv]
      exact (continuousOn_fst.mul (((hBP.clm_apply continuousOn_const).clm_apply
        continuousOn_const).sub ((hBP.clm_apply continuousOn_const).clm_apply
          continuousOn_const))).integrableOn_compact isCompact_Icc)
  simp_rw [hdiv, Icc_prod_eq] at key
  exact (setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)).trans key

/-- **Stokes' theorem between two half circles.** -/
theorem setIntegral_halfCurl_annulus (hN : IsOpen N) (hA : ContDiffOn ℝ 1 A (N ∩ upperHalf))
    (hA0 : ∀ t : ℝ, (t : ℂ) ∈ N → A t 1 = 0) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hsub : ∀ z ∈ upperHalf, s ≤ ‖z - x‖ → ‖z - x‖ ≤ r → z ∈ N) :
    ∫ z in {z : ℂ | 0 < z.im ∧ s < ‖z - x‖ ∧ ‖z - x‖ < r}, halfCurl A z =
      halfIntegral A x r - halfIntegral A x s := by
  have hM : ∀ ρ ∈ Icc s r, ∀ t ∈ Icc 0 Real.pi,
      (x : ℂ) + ρ * Complex.exp (t * Complex.I) ∈ N ∩ upperHalf := fun ρ hρ t ht => by
    have h1 := halfCircle_mem (hs.trans hρ.1) ht x
    have h2 : ‖(x : ℂ) + ρ * Complex.exp (t * Complex.I) - x‖ = ρ := by
      simpa [Complex.norm_exp_ofReal_mul_I] using hs.trans hρ.1
    exact ⟨hsub _ h1 (hρ.1.trans_eq h2.symm) (h2.trans_le hρ.2), h1⟩
  have key := setIntegral_sector (x := x) hsr Real.pi_pos.le hA.continuousOn
    (continuousOn_fderivWithin_upperHalf hN hA) hM fun ρ hρ t ht => by
      have h1 : 0 < ((x : ℂ) + ρ * Complex.exp (t * Complex.I)).im := by
        simpa [Complex.exp_ofReal_mul_I_im] using
          mul_pos (hs.trans_lt hρ.1) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      have h2 := hM ρ (Ioo_subset_Icc_self hρ) t (Ioo_subset_Icc_self ht)
      rw [fderivWithin_upperHalf h1]
      exact ((hA.contDiffAt (Filter.inter_mem (hN.mem_nhds h2.1)
        (upperHalf_mem_nhds h1))).differentiableAt one_ne_zero).hasFDerivAt
  rw [setIntegral_halfAnnulus _ hs]
  refine key.trans ?_
  rw [halfIntegral, halfIntegral, sub_left_inj, add_eq_right]
  have h0 (ρ : ℝ) (hρ : ρ ∈ uIcc s r) : -A (x + ρ * Complex.exp (Real.pi * Complex.I))
      (Complex.exp (Real.pi * Complex.I)) = 0 := by
    rw [uIcc_of_le hsr] at hρ
    have h1 := (hM ρ hρ Real.pi (right_mem_Icc.2 Real.pi_pos.le)).1
    rw [Complex.exp_pi_mul_I, mul_neg_one, ← sub_eq_add_neg, ← Complex.ofReal_sub] at h1 ⊢
    rw [map_neg, hA0 _ h1, neg_neg]
  have h1 (ρ : ℝ) (hρ : ρ ∈ uIcc s r) : -A (x + ρ * Complex.exp ((0 : ℝ) * Complex.I))
      (Complex.exp ((0 : ℝ) * Complex.I)) = 0 := by
    rw [uIcc_of_le hsr] at hρ
    have h1 := (hM ρ hρ 0 (left_mem_Icc.2 Real.pi_pos.le)).1
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_add] at h1 ⊢
    rw [hA0 _ h1, neg_zero]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_congr h1, sub_self]

theorem halfCurl_congr {z : ℂ} (h : A =ᶠ[𝓝 z] A') : halfCurl A z = halfCurl A' z := by
  rw [halfCurl, halfCurl, h.fderivWithin_eq_of_nhds]

theorem halfIntegral_congr (hr : 0 ≤ r) (h : ∀ z : ℂ, ‖z - x‖ = r → A z = A' z) :
    halfIntegral A x r = halfIntegral A' x r :=
  intervalIntegral.integral_congr fun t _ => by
    rw [h _ (by simpa [Complex.norm_exp_ofReal_mul_I] using hr)]

theorem halfIntegral_zero (A : ℂ → ℂ →L[ℝ] ℝ) (x : ℝ) : halfIntegral A x 0 = 0 := by
  simp [halfIntegral]

/-- A one-form is changed near a hole so that it extends over it. -/
private theorem exists_extension (hN : IsOpen N) (hA : ContDiffOn ℝ 1 A (N ∩ upperHalf))
    (hA0 : ∀ t : ℝ, (t : ℂ) ∈ N → A t 1 = 0) {c R : ℝ} (hs : 0 < s) (hsR : s < R) :
    ∃ (A' : ℂ → ℂ →L[ℝ] ℝ) (N' : Set ℂ), IsOpen N' ∧ N ⊆ N' ∧ closedBall (c : ℂ) s ⊆ N' ∧
      ContDiffOn ℝ 1 A' (N' ∩ upperHalf) ∧ (∀ t : ℝ, (t : ℂ) ∈ N' → A' t 1 = 0) ∧
        ∃ R' < R, ∀ z : ℂ, R' ≤ ‖z - c‖ → A' z = A z := by
  let χ : ContDiffBump (c : ℂ) :=
    ⟨s + (R - s) / 3, s + (R - s) / 2, by linarith, by linarith⟩
  refine ⟨fun z => (1 - χ z) • A z, N ∪ ball c χ.rIn, hN.union isOpen_ball, subset_union_left,
    (closedBall_subset_ball (by simp only [χ]; linarith)).trans subset_union_right, ?_, ?_,
    χ.rOut, by simp only [χ]; linarith, ?_⟩
  · rintro z ⟨hz, hz'⟩
    by_cases h : z ∈ ball (c : ℂ) χ.rIn
    · refine (contDiffWithinAt_const (c := 0)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (χ.eventuallyEq_one_of_mem_ball h)] with w hw
        simp [hw]
      · simp [χ.one_of_mem_closedBall (ball_subset_closedBall h)]
    · have hz := hz.resolve_right h
      refine (contDiffWithinAt_const.sub χ.contDiffWithinAt).smul
        ((hA z ⟨hz, hz'⟩).mono_of_mem_nhdsWithin ?_)
      exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hz))
        (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)
  · rintro t (ht | ht)
    · simp [hA0 t ht]
    · simp [χ.one_of_mem_closedBall (ball_subset_closedBall ht)]
  · intro z hz
    simp [χ.zero_of_le_dist (by rwa [dist_eq_norm])]

theorem isOpen_halfRegion {κ : Type*} (p s : κ → ℝ) (F : Finset κ) :
    IsOpen {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ i ∈ F, s i < ‖z - p i‖} := by
  refine (isOpen_lt continuous_const Complex.continuous_im).and
    ((isOpen_lt (by fun_prop) continuous_const).and ?_)
  convert isOpen_biInter_finset fun i (_ : i ∈ F) => isOpen_lt (α := ℝ) (f := fun _ : ℂ => s i)
    (g := fun z => ‖z - p i‖) continuous_const (by fun_prop)
  ext z
  simp

theorem integrableOn_halfCurl {κ : Type*} {p s : κ → ℝ} {F : Finset κ} (hN : IsOpen N)
    (hA : ContDiffOn ℝ 1 A (N ∩ upperHalf)) (hsub : ∀ z ∈ upperHalf, ‖z - x‖ ≤ r →
      (∀ i ∈ F, s i ≤ ‖z - p i‖) → z ∈ N) :
    IntegrableOn (halfCurl A) {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ i ∈ F, s i < ‖z - p i‖} := by
  have hK : IsCompact (closedBall (x : ℂ) r ∩ (upperHalf ∩ ⋂ i ∈ F, {z | s i ≤ ‖z - p i‖})) :=
    (isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const
      Complex.continuous_im).inter (isClosed_biInter fun i _ => isClosed_le continuous_const
        (by fun_prop)))
  refine (((continuousOn_halfCurl hN hA).mono fun z hz => ?_).integrableOn_compact hK).mono_set
    fun z hz => ⟨by simpa [dist_eq_norm] using hz.2.1.le, hz.1.le,
      by simpa using fun i hi => (hz.2.2 i hi).le⟩
  exact ⟨hsub z hz.2.1 (by simpa [dist_eq_norm] using hz.1) (by simpa using hz.2.2), hz.2.1⟩

/-- **Stokes' theorem for a half disc with holes.** -/
theorem setIntegral_halfCurl {κ : Type*} {p s : κ → ℝ} (hr : 0 < r) (hs : ∀ i, 0 < s i)
    (hin : ∀ i, |p i - x| + s i < r) (hap : ∀ i j, i ≠ j → s i + s j < |p i - p j|) (F : Finset κ)
    (hN : IsOpen N) (hA : ContDiffOn ℝ 1 A (N ∩ upperHalf))
    (hA0 : ∀ t : ℝ, (t : ℂ) ∈ N → A t 1 = 0) (hsub : ∀ z ∈ upperHalf, ‖z - x‖ ≤ r →
      (∀ i ∈ F, s i ≤ ‖z - p i‖) → z ∈ N) :
    ∫ z in {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ i ∈ F, s i < ‖z - p i‖}, halfCurl A z =
      halfIntegral A x r - ∑ i ∈ F, halfIntegral A (p i) (s i) := by
  classical
  have hne {z : ℂ} (hz : 0 < z.im) (y : ℝ) : 0 < ‖z - y‖ := norm_sub_pos_iff.2 fun h => by
    simp [h] at hz
  induction F using Finset.induction_on generalizing A N with
  | empty =>
    have h := setIntegral_halfCurl_annulus hN hA hA0 le_rfl hr.le
      fun z hz _ h => hsub z hz h (by simp)
    rw [halfIntegral_zero] at h
    rw [Finset.sum_empty, ← h]
    congr 2
    ext z
    exact ⟨fun hz => ⟨hz.1, hne hz.1 x, hz.2.1⟩, fun hz => ⟨hz.1, hz.2.2, by simp⟩⟩
  | insert i F hi ih =>
    obtain ⟨R, ⟨hR1, hR2⟩, hR⟩ : ∃ R, (|p i - x| + R < r ∧ ∀ j ∈ F, s j + R < |p i - p j|) ∧
        s i < R := by
      refine (((continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const
        (hin i)).and (F.eventually_all.2 fun j hj => (continuousAt_const.add
          continuousAt_id).eventually_lt continuousAt_const ?_) |>.filter_mono
            nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (s i)))).exists
      rw [abs_sub_comm]
      exact hap j i fun h => hi (h ▸ hj)
    obtain ⟨A', N', hN', hNN', hdisc, hA', hA0', R', hR', hAA'⟩ :=
      exists_extension hN hA hA0 (c := p i) (hs i) hR
    have hdist (z : ℂ) (y y' : ℝ) : |y - y'| ≤ ‖z - y‖ + ‖z - y'‖ := by
      have h := norm_sub_le (z - y') (z - y)
      rwa [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_comm] at h
    have hdist' (z : ℂ) (y y' : ℝ) : ‖z - y‖ ≤ ‖z - y'‖ + |y' - y| := by
      have h := norm_sub_le_norm_sub_add_norm_sub z (y' : ℂ) y
      rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have hsub' : ∀ z ∈ upperHalf, ‖z - x‖ ≤ r → (∀ j ∈ F, s j ≤ ‖z - p j‖) → z ∈ N' := by
      intro z hz hzr hzF
      rcases le_total (s i) ‖z - p i‖ with h | h
      · exact hNN' (hsub z hz hzr (by simpa using ⟨h, hzF⟩))
      · exact hdisc (by simpa [dist_eq_norm] using h)
    have hin' {z : ℂ} (hz : ‖z - p i‖ ≤ R) : ‖z - x‖ < r ∧ ∀ j ∈ F, s j < ‖z - p j‖ :=
      ⟨by linarith [hdist' z x (p i)], fun j hj => by linarith [hdist z (p i) (p j), hR2 j hj]⟩
    have h1 := ih hN' hA' hA0' hsub'
    have h2 : halfIntegral A' x r = halfIntegral A x r :=
      halfIntegral_congr hr.le fun z hz => hAA' z (by linarith [hdist' z x (p i)])
    have h3 : ∀ j ∈ F, halfIntegral A' (p j) (s j) = halfIntegral A (p j) (s j) := fun j hj =>
      halfIntegral_congr (hs j).le fun z hz => hAA' z (by linarith [hdist z (p i) (p j), hR2 j hj])
    have h4 : halfIntegral A' (p i) R = halfIntegral A (p i) R :=
      halfIntegral_congr ((hs i).trans hR).le fun z hz => hAA' z (by linarith)
    have e1 := setIntegral_halfCurl_annulus hN hA hA0 (hs i).le hR.le fun z hz h h' =>
      hsub z hz (hin' h').1.le (by simpa using ⟨h, fun j hj => ((hin' h').2 j hj).le⟩)
    have e2 := setIntegral_halfCurl_annulus hN' hA' hA0' le_rfl ((hs i).trans hR).le fun z hz _ h =>
      hsub' z hz (hin' h).1.le fun j hj => ((hin' h).2 j hj).le
    have hD : MeasurableSet {z : ℂ | ‖z - p i‖ < R} :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    have e3 := integral_inter_add_sdiff hD (integrableOn_halfCurl hN hA hsub)
    have e4 := integral_inter_add_sdiff hD (integrableOn_halfCurl hN' hA' hsub')
    rw [halfIntegral_zero, h4] at e2
    rw [Finset.sum_congr rfl h3, h2] at h1
    have s1 : {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ j ∈ insert i F, s j < ‖z - p j‖} ∩
        {z : ℂ | ‖z - p i‖ < R} = {z : ℂ | 0 < z.im ∧ s i < ‖z - p i‖ ∧ ‖z - p i‖ < R} := by
      ext z
      refine ⟨fun hz => ⟨hz.1.1, hz.1.2.2 i (Finset.mem_insert_self i F), hz.2⟩, fun hz =>
        ⟨⟨hz.1, (hin' hz.2.2.le).1, ?_⟩, hz.2.2⟩⟩
      simpa using ⟨hz.2.1, (hin' hz.2.2.le).2⟩
    have s2 : {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ j ∈ F, s j < ‖z - p j‖} ∩
        {z : ℂ | ‖z - p i‖ < R} = {z : ℂ | 0 < z.im ∧ 0 < ‖z - p i‖ ∧ ‖z - p i‖ < R} := by
      ext z
      exact ⟨fun hz => ⟨hz.1.1, hne hz.1.1 _, hz.2⟩, fun hz => ⟨⟨hz.1, hin' hz.2.2.le⟩, hz.2.2⟩⟩
    have s3 : {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ j ∈ insert i F, s j < ‖z - p j‖} \
        {z : ℂ | ‖z - p i‖ < R} = {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ j ∈ F, s j < ‖z - p j‖} \
          {z : ℂ | ‖z - p i‖ < R} := by
      ext z
      refine ⟨fun hz => ⟨⟨hz.1.1, hz.1.2.1, fun j hj => hz.1.2.2 j (Finset.mem_insert_of_mem hj)⟩,
        hz.2⟩, fun hz => ⟨⟨hz.1.1, hz.1.2.1, ?_⟩, hz.2⟩⟩
      simpa using ⟨hR.trans_le (not_lt.1 hz.2), hz.1.2.2⟩
    have e5 : ∫ z in {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ j ∈ F, s j < ‖z - p j‖} \
        {z : ℂ | ‖z - p i‖ < R}, halfCurl A' z = ∫ z in {z : ℂ | 0 < z.im ∧ ‖z - x‖ < r ∧
          ∀ j ∈ F, s j < ‖z - p j‖} \ {z : ℂ | ‖z - p i‖ < R}, halfCurl A z := by
      refine setIntegral_congr_fun ((isOpen_halfRegion p s F).measurableSet.diff hD) fun z hz =>
        halfCurl_congr ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ =>
        ‖w - p i‖)).mem_nhds (hR'.trans_le (not_lt.1 hz.2))] with w hw
      exact hAA' w (le_of_lt hw)
    rw [s1, s3, e1] at e3
    rw [s2, e2, e5] at e4
    rw [Finset.sum_insert hi]
    linarith

end KnotContact.Compactness

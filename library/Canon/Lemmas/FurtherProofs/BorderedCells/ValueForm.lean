/-
Fields of covectors that depend on a value.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Covector
import Canon.Lemmas.FurtherProofs.BorderedCells.Divergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fields of covectors that depend on a value

Let `η r` be a field of covectors on an open set of the plane for every number `r` between zero and
one, and insert for `r` the values of two functions.  The products of the differentials of the
functions with the fields so obtained differ by the differential of a field that is small where the
functions are near each other, and by the differentials of the fields `η r`.  So where these are not
negative the difference integrates, against a function with compact support, to at most a multiple
of the distance of the two functions.

## Main results

* `FurtherProofs.BorderedCells.setIntegral_wedge_sub_le`: the bound.
-/

open Set MeasureTheory Filter Topology

noncomputable section

namespace FurtherProofs.BorderedCells

/-- The product with the differential of a convex combination along the values of the combination has
the derivative that the two variables give. -/
theorem hasDerivAt_wedge_combination {η : ℝ → ℂ → ℂ →L[ℝ] ℝ} {z : ℂ} {p P : ℝ} {a b : ℂ →L[ℝ] ℝ}
    {t : ℝ} (hη : DifferentiableAt ℝ (fun q : ℝ × ℂ => η q.1 q.2) (p + t * P, z)) :
    HasDerivAt (fun s : ℝ => wedge (a + s • b) (η (p + s * P) z))
      (wedge b (η (p + t * P) z) + P * wedge (a + t • b)
        (fderiv ℝ (fun q : ℝ × ℂ => η q.1 q.2) (p + t * P, z) (1, 0))) t := by
  set E' := fderiv ℝ (fun q : ℝ × ℂ => η q.1 q.2) (p + t * P, z)
  have h1 : HasDerivAt (fun s : ℝ => ((p + s * P, z) : ℝ × ℂ)) (P, 0) t := by
    have h := ((hasDerivAt_id t).mul_const P).const_add p
    exact (h.congr_deriv (one_mul P)).prodMk (hasDerivAt_const t z)
  have h2 : HasDerivAt (fun s : ℝ => η (p + s * P) z) (P • E' (1, 0)) t := by
    have h := hη.hasFDerivAt.comp_hasDerivAt t h1
    have e : ((P, 0) : ℝ × ℂ) = P • ((1, 0) : ℝ × ℂ) := by simp
    rw [e, map_smul] at h
    exact h
  have hv : ∀ v : ℂ, HasDerivAt (fun s : ℝ => η (p + s * P) z v) (P * E' (1, 0) v) t := fun v => by
    simpa using h2.clm_apply (hasDerivAt_const t v)
  have ha : ∀ v : ℂ, HasDerivAt (fun s : ℝ => (a + s • b) v) (b v) t := fun v => by
    simpa using ((hasDerivAt_id t).mul_const (b v)).const_add (a v)
  refine (((ha 1).mul (hv Complex.I)).sub ((ha Complex.I).mul (hv 1))).congr_deriv ?_
  simp only [wedge]
  ring

variable {Ω K : Set ℂ} {η : ℝ → ℂ → ℂ →L[ℝ] ℝ} {p₀ p₁ S c : ℂ → ℝ}

/-- **The bound.**  Against a function with compact support the products with the field at two
functions differ by at most a multiple of the distance of these functions. -/
theorem setIntegral_wedge_sub_le (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hη : ContDiffOn ℝ 1 (fun q : ℝ × ℂ => η q.1 q.2) (Ioo (0 : ℝ) 1 ×ˢ Ω))
    (hp₀ : ContDiffOn ℝ 1 p₀ Ω) (hp₁ : ContDiffOn ℝ 1 p₁ Ω)
    (hm₀ : ∀ z ∈ Ω, p₀ z ∈ Ioo (0 : ℝ) 1) (hm₁ : ∀ z ∈ Ω, p₁ z ∈ Ioo (0 : ℝ) 1)
    (hS : ContDiffOn ℝ 1 S Ω) (hS0 : ∀ z ∈ Ω, z ∉ K → S z = 0)
    (hsign : ∀ z ∈ Ω, 0 ≤ S z * (p₁ z - p₀ z))
    (hcurl : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ω,
      0 ≤ fderiv ℝ (η r) z 1 Complex.I - fderiv ℝ (η r) z Complex.I 1)
    (hc : ContinuousOn c Ω) (hle : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ω, ‖η r z‖ ≤ c z) :
    ∫ z in Ω, S z * (wedge (fderiv ℝ p₁ z) (η (p₁ z) z) - wedge (fderiv ℝ p₀ z) (η (p₀ z) z)) ≤
      ∫ z in Ω, 2 * (‖fderiv ℝ S z‖ * |p₁ z - p₀ z| * c z) := by
  set E : ℝ × ℂ → ℂ →L[ℝ] ℝ := fun q => η q.1 q.2
  set O : Set (ℝ × ℂ) := Ioo (0 : ℝ) 1 ×ˢ Ω
  have hO : IsOpen O := isOpen_Ioo.prod hΩ
  set P : ℂ → ℝ := fun z => p₁ z - p₀ z
  set p : ℝ → ℂ → ℝ := fun t z => p₀ z + t * P z
  have hPd : ContDiffOn ℝ 1 P Ω := hp₁.sub hp₀
  have hpm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, (p t z, z) ∈ O := fun t ht z hz => by
    refine ⟨?_, hz⟩
    have h := (convex_Ioo (0 : ℝ) 1) (hm₀ z hz) (hm₁ z hz) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have e : p t z = (1 - t) • p₀ z + t • p₁ z := by simp only [p, P, smul_eq_mul]; ring
    exact e ▸ h
  have hd : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ 1 g Ω → ∀ z ∈ Ω, DifferentiableAt ℝ g z := fun hg z hz =>
    (hg.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hEd : ∀ q ∈ O, DifferentiableAt ℝ E q := fun q hq =>
    (hη.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hq)
  have hdc : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ 1 g Ω → ContinuousOn (fderiv ℝ g) Ω := fun hg =>
    hg.continuousOn_fderiv_of_isOpen hΩ le_rfl
  -- the derivative of the products along the combinations
  set F : ℝ → ℂ → ℝ := fun t z => S z * (wedge (fderiv ℝ P z) (E (p t z, z)) +
    P z * wedge (fderiv ℝ p₀ z + t • fderiv ℝ P z) (fderiv ℝ E (p t z, z) (1, 0)))
  have hpc : ContinuousOn (fun q : ℝ × ℂ => (p q.1 q.2, q.2)) (Icc (0 : ℝ) 1 ×ˢ Ω) := by
    have h0 : ContinuousOn (fun q : ℝ × ℂ => p₀ q.2) (Icc (0 : ℝ) 1 ×ˢ Ω) :=
      hp₀.continuousOn.comp continuousOn_snd fun q hq => hq.2
    have h1 : ContinuousOn (fun q : ℝ × ℂ => P q.2) (Icc (0 : ℝ) 1 ×ˢ Ω) :=
      hPd.continuousOn.comp continuousOn_snd fun q hq => hq.2
    exact (h0.add (continuousOn_fst.mul h1)).prodMk continuousOn_snd
  have hmaps : MapsTo (fun q : ℝ × ℂ => (p q.1 q.2, q.2)) (Icc (0 : ℝ) 1 ×ˢ Ω) O :=
    fun q hq => hpm q.1 hq.1 q.2 hq.2
  have hFc : ContinuousOn (fun q : ℝ × ℂ => F q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Ω) := by
    have hs : ∀ {g : ℂ → ℝ}, ContinuousOn g Ω →
        ContinuousOn (fun q : ℝ × ℂ => g q.2) (Icc (0 : ℝ) 1 ×ˢ Ω) := fun hg =>
      hg.comp continuousOn_snd fun q hq => hq.2
    have hs' : ∀ {g : ℂ → ℂ →L[ℝ] ℝ}, ContinuousOn g Ω → ∀ v : ℂ,
        ContinuousOn (fun q : ℝ × ℂ => g q.2 v) (Icc (0 : ℝ) 1 ×ˢ Ω) := fun hg v =>
      (hg.comp continuousOn_snd fun q hq => hq.2).clm_apply continuousOn_const
    have hE : ∀ v : ℂ, ContinuousOn (fun q : ℝ × ℂ => E (p q.1 q.2, q.2) v) (Icc (0 : ℝ) 1 ×ˢ Ω) :=
      fun v => (hη.continuousOn.comp hpc hmaps).clm_apply continuousOn_const
    have hE' : ∀ v : ℂ, ContinuousOn (fun q : ℝ × ℂ => fderiv ℝ E (p q.1 q.2, q.2) (1, 0) v)
        (Icc (0 : ℝ) 1 ×ˢ Ω) := fun v =>
      (((hη.continuousOn_fderiv_of_isOpen hO le_rfl).comp hpc hmaps).clm_apply
        continuousOn_const).clm_apply continuousOn_const
    have hw : ∀ v : ℂ, ContinuousOn (fun q : ℝ × ℂ => (fderiv ℝ p₀ q.2 + q.1 • fderiv ℝ P q.2) v)
        (Icc (0 : ℝ) 1 ×ˢ Ω) := fun v =>
      (hs' (hdc hp₀) v).add (continuousOn_fst.mul (hs' (hdc hPd) v))
    exact (hs hS.continuousOn).mul ((((hs' (hdc hPd) 1).mul (hE Complex.I)).sub
      ((hs' (hdc hPd) Complex.I).mul (hE 1))).add ((hs hPd.continuousOn).mul
        (((hw 1).mul (hE' Complex.I)).sub ((hw Complex.I).mul (hE' 1)))))
  have hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, z ∉ K → F t z = 0 := fun t _ z hz hzK => by
    simp only [F, hS0 z hz hzK, zero_mul]
  -- the difference is the integral of the derivative
  have hftc : ∀ z ∈ Ω, S z * (wedge (fderiv ℝ p₁ z) (η (p₁ z) z) -
      wedge (fderiv ℝ p₀ z) (η (p₀ z) z)) = ∫ t in (0 : ℝ)..1, F t z := fun z hz => by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ => S z * wedge (fderiv ℝ p₀ z + s • fderiv ℝ P z) (η (p s z) z)) (F t z) t :=
      fun t ht => (hasDerivAt_wedge_combination (hEd _ (hpm t
        (by rwa [uIcc_of_le zero_le_one] at ht) z hz))).const_mul (S z)
    have hcont : ContinuousOn (fun t => F t z) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hFc.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hz⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    have e1 : fderiv ℝ p₀ z + (1 : ℝ) • fderiv ℝ P z = fderiv ℝ p₁ z := by
      simp only [P]
      rw [one_smul, fderiv_fun_sub (hd hp₁ z hz) (hd hp₀ z hz)]
      abel
    rw [e1, zero_smul, add_zero]
    simp only [p, P, one_mul, zero_mul, add_zero, add_sub_cancel]
    ring
  rw [setIntegral_congr_fun hΩ.measurableSet hftc]
  refine setIntegral_intervalIntegral_le hΩ hK hKΩ hFc hF0 fun t ht => ?_
  -- for one combination, the divergence of its field
  set Y : ℂ → ℂ → ℝ := fun v z => S z * P z * E (p t z, z) v
  have hpt : ContDiffOn ℝ 1 (p t) Ω := hp₀.add (contDiffOn_const.mul hPd)
  have hEt : ContDiffOn ℝ 1 (fun z => E (p t z, z)) Ω :=
    hη.comp (hpt.prodMk contDiffOn_id) fun z hz => hpm t ht z hz
  have hY : ∀ v, ContDiffOn ℝ 1 (Y v) Ω := fun v =>
    (hS.mul hPd).mul (hEt.clm_apply contDiffOn_const)
  have hY0 : ∀ v, ∀ z ∈ Ω, z ∉ K → Y v z = 0 := fun v z hz hzK => by
    simp only [Y, hS0 z hz hzK, zero_mul]
  have hout : ∀ {g : ℂ → ℝ}, (∀ z ∈ Ω, z ∉ K → g z = 0) → ∀ z ∈ Ω, z ∉ K → fderiv ℝ g z = 0 :=
    fun {g} hg z hz hzK => by
      have he : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hΩ.mem_nhds hz, hK.isClosed.isOpen_compl.mem_nhds hzK] with w h1 h2
          using hg w h1 h2
      rw [he.fderiv_eq, fderiv_const_apply]
  have hYd : ∀ v w, IntegrableOn (fun z => fderiv ℝ (Y v) z w) Ω := fun v w =>
    integrableOn_of_eq_zero hΩ hK hKΩ ((hdc (hY v)).clm_apply continuousOn_const)
      fun z hz hzK => by rw [hout (hY0 v) z hz hzK, zero_apply]
  have hX : IntegrableOn (fun z => 2 * (‖fderiv ℝ S z‖ * |P z| * c z)) Ω :=
    integrableOn_of_eq_zero hΩ hK hKΩ
      (continuousOn_const.mul (((hdc hS).norm.mul hPd.continuousOn.abs).mul hc))
      fun z hz hzK => by simp [hout hS0 z hz hzK]
  have hFt : IntegrableOn (F t) Ω :=
    integrableOn_of_eq_zero hΩ hK hKΩ
      (hFc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨ht, hz⟩) (hF0 t ht)
  have hpoint : ∀ z ∈ Ω, F t z ≤ 2 * (‖fderiv ℝ S z‖ * |P z| * c z) +
      (fderiv ℝ (Y Complex.I) z 1 - fderiv ℝ (Y 1) z Complex.I) := by
    intro z hz
    set r := p t z
    have hr := hpm t ht z hz
    have hpd : HasFDerivAt (p t) (fderiv ℝ p₀ z + t • fderiv ℝ P z) z :=
      (hd hp₀ z hz).hasFDerivAt.add ((hd hPd z hz).hasFDerivAt.const_mul t)
    have hEz : HasFDerivAt (fun w => E (p t w, w)) ((fderiv ℝ E (r, z)).comp
        ((fderiv ℝ p₀ z + t • fderiv ℝ P z).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
      HasFDerivAt.comp (g := E) (f := fun w => (p t w, w)) z (hEd _ hr).hasFDerivAt
        (hpd.prodMk (hasFDerivAt_id z))
    have hYz : ∀ v w, fderiv ℝ (Y v) z w = fderiv ℝ S z w * P z * E (r, z) v +
        S z * fderiv ℝ P z w * E (r, z) v + S z * P z *
          ((fderiv ℝ p₀ z w + t * fderiv ℝ P z w) * fderiv ℝ E (r, z) (1, 0) v +
            fderiv ℝ E (r, z) (0, w) v) := fun v w => by
      have h := (((hd hS z hz).hasFDerivAt.mul (hd hPd z hz).hasFDerivAt).mul
        (hEz.clm_apply (hasFDerivAt_const v z))).fderiv
      have e : fderiv ℝ E (r, z) (fderiv ℝ p₀ z w + t * fderiv ℝ P z w, w) =
          (fderiv ℝ p₀ z w + t * fderiv ℝ P z w) • fderiv ℝ E (r, z) (1, 0) +
            fderiv ℝ E (r, z) (0, w) := by
        rw [← map_smul, ← map_add]
        simp
      rw [show fderiv ℝ (Y v) z = _ from h]
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, zero_apply, map_zero,
        ContinuousLinearMap.id_apply, zero_add, Pi.mul_apply, e]
      simp only [r]
      ring
    have hcu : 0 ≤ fderiv ℝ E (r, z) (0, 1) Complex.I - fderiv ℝ E (r, z) (0, Complex.I) 1 := by
      have h := hcurl r hr.1 z hz
      have e : ∀ w, fderiv ℝ (η r) z w = fderiv ℝ E (r, z) (0, w) := fun w => by
        have h1 : HasFDerivAt (fun y : ℂ => ((r, y) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
          hasFDerivAt_prodMk_right r z
        exact congrArg (· w) ((hEd _ hr).hasFDerivAt.comp z h1).fderiv
      rwa [e, e] at h
    have hw' : -(P z * wedge (fderiv ℝ S z) (E (r, z))) ≤ 2 * (‖fderiv ℝ S z‖ * |P z| * c z) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      calc |P z| * |wedge (fderiv ℝ S z) (E (r, z))|
          ≤ |P z| * (2 * (‖fderiv ℝ S z‖ * c z)) := by
            refine mul_le_mul_of_nonneg_left ((abs_wedge_le _ _).trans ?_) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle r hr.1 z hz)
              (norm_nonneg _)) zero_le_two
        _ = _ := by ring
    have hs := mul_nonneg (hsign z hz) hcu
    rw [hYz, hYz]
    simp only [F, wedge, add_apply, smul_apply, smul_eq_mul] at hw' ⊢
    linarith
  refine (setIntegral_mono_on hFt (hX.fun_add ((hYd Complex.I 1).fun_sub (hYd 1 Complex.I)))
    hΩ.measurableSet hpoint).trans (le_of_eq ?_)
  rw [integral_add hX ((hYd Complex.I 1).fun_sub (hYd 1 Complex.I)),
    integral_sub (hYd Complex.I 1) (hYd 1 Complex.I),
    setIntegral_fderiv_eq_zero hΩ hK hKΩ (hY Complex.I) (hY0 Complex.I),
    setIntegral_fderiv_eq_zero hΩ hK hKΩ (hY 1) (hY0 1), sub_zero, add_zero]

end FurtherProofs.BorderedCells

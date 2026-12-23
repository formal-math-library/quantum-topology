/-
The lines along which a map to the circle turns outside a side.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate

/-!
# Lines

A field that turns a map `E` outside a side and crosses the edge with the sign `-Im E` has lines,
along which `E` turns at unit speed.  They leave the side where `Im E` is negative and stay outside
until `E` has turned past `1`.

## Main definitions and results

* `FurtherProofs.PropertyP.HasLines`, `FurtherProofs.PropertyP.IsTurnAngle`
* `FurtherProofs.PropertyP.exists_hasLines`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- The lines along which `E` turns at unit speed outside the side `0 ≤ h`.  Forwards from where the
angle `u` of `-E` is not negative, and backwards from where it is not positive, they stay outside
until that angle is three quarters of a turn. -/
structure HasLines {N : Type} [TopologicalSpace N] (h : N → ℝ) (E : N → ℂ) (Θ : ℝ → N → N) :
    Prop where
  continuous : Continuous fun p : ℝ × N => Θ p.1 p.2
  zero : ∀ x, Θ 0 x = x
  add : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)
  turn : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, h (Θ s x) ≤ 0) → E (Θ t x) = exp (t * I) * E x
  forward : ∀ x, h x ≤ 0 → ∀ u t : ℝ, 0 ≤ u → 0 < t → u + t < 3 * Real.pi / 2 →
    E x = -exp (u * I) → h (Θ t x) < 0 ∧ E (Θ t x) = -exp ((u + t : ℝ) * I)
  backward : ∀ x, h x ≤ 0 → ∀ u t : ℝ, 0 ≤ u → 0 < t → u + t < 3 * Real.pi / 2 →
    E x = -exp (-(u * I)) → h (Θ (-t) x) < 0 ∧ E (Θ (-t) x) = -exp (-((u + t : ℝ) * I))

/-- The angle by which `G` turns along lines; outside the side it grows. -/
structure IsTurnAngle {N : Type} [TopologicalSpace N] (h : N → ℝ) (Θ : ℝ → N → N) (G : N → ℂ)
    (J : N → ℝ → ℝ) : Prop where
  continuous : Continuous fun p : N × ℝ => J p.1 p.2
  zero : ∀ x, J x 0 = 0
  apply_eq : ∀ x t, G (Θ t x) = exp (J x t * I) * G x
  strictMonoOn : ∀ x a b, (∀ t ∈ Ioo a b, h (Θ t x) < 0) → StrictMonoOn (J x) (Icc a b)

/-- An angle before three quarters of a turn with positive cosine. -/
private theorem lt_of_cos_pos {x : ℝ} (h1 : x < 3 * Real.pi / 2) (h : 0 < Real.cos x) :
    x < Real.pi / 2 := by
  by_contra! h2
  exact (Real.cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith)).not_gt h

/-- A height that falls with the sine of an angle stays negative while the angle, which grows at
unit speed, is less than three quarters of a turn. -/
private theorem angle_stays {f θ a r : ℝ → ℝ} {d t : ℝ} (hd : 0 < d) (hfc : Continuous f)
    (hf : ∀ s, |f s| ≤ d → HasDerivAt f (-(a s * Real.sin (θ s))) s) (hac : Continuous a)
    (ha : ∀ s, f s ≤ 0 → 0 < a s) (hrc : Continuous r) (hθ : ∀ s, HasDerivAt θ (r s) s)
    (hr : ∀ s, f s ≤ 0 → r s = 1) (hcos : ∀ s, f s = 0 → 0 < Real.cos (θ s)) (h0 : f 0 ≤ 0)
    (hu : 0 ≤ θ 0) (ht : 0 < t) (hut : θ 0 + t < 3 * Real.pi / 2) : f t < 0 ∧ θ t = θ 0 + t := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun s => (hθ s).continuousAt
  -- the function is negative at the beginning
  have hη : ∃ η > 0, ∀ s ∈ Ioo 0 η, f s < 0 := by
    rcases h0.lt_or_eq with h0 | h0
    · obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (hfc.continuousAt.eventually_lt_const h0)
      exact ⟨η, hη, fun s hs => h (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
        exact hs.2)⟩
    · have h1 : θ 0 < Real.pi / 2 := lt_of_cos_pos (by linarith) (hcos 0 h0)
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |f s| < d ∧ 0 < a s ∧ 0 < r s ∧ θ s < Real.pi := by
        refine (hfc.abs.continuousAt.eventually_lt_const (by simpa [h0] using hd)).and
          ((hac.continuousAt.eventually_const_lt (ha 0 h0.le)).and
          ((hrc.continuousAt.eventually_const_lt (by rw [hr 0 h0.le]; exact one_pos)).and
          (hθc.continuousAt.eventually_lt_const (by linarith))))
      obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 h2
      have h' : ∀ s ∈ Ico 0 η, |f s| < d ∧ 0 < a s ∧ 0 < r s ∧ θ s < Real.pi := fun s hs =>
        h (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)
      have hθm : StrictMonoOn θ (Ico 0 η) := strictMonoOn_of_deriv_pos (convex_Ico _ _)
        hθc.continuousOn fun s hs => by
          rw [(hθ s).deriv]
          exact (h' s (interior_subset hs)).2.2.1
      have hfm : StrictAntiOn f (Ico 0 η) := strictAntiOn_of_deriv_neg (convex_Ico _ _)
        hfc.continuousOn fun s hs => by
          rw [interior_Ico] at hs
          obtain ⟨h3, h4, h5, h6⟩ := h' s ⟨hs.1.le, hs.2⟩
          rw [(hf s h3.le).deriv]
          have h7 := hθm ⟨le_rfl, hη⟩ ⟨hs.1.le, hs.2⟩ hs.1
          exact neg_neg_of_pos (mul_pos h4 (Real.sin_pos_of_pos_of_lt_pi (by linarith) h6))
      exact ⟨η, hη, fun s hs => by
        have := hfm ⟨le_rfl, hη⟩ ⟨hs.1.le, hs.2⟩ hs.1
        rwa [h0] at this⟩
  obtain ⟨η, hη, hneg⟩ := hη
  -- where it is not positive the angle grows at unit speed
  have hgrow : ∀ s, 0 ≤ s → (∀ q ∈ Icc 0 s, f q ≤ 0) → θ s = θ 0 + s := fun s hs h => by
    have h1 : ∀ q ∈ Ico 0 s, HasDerivWithinAt (fun q => θ q - q) 0 (Ici q) q := fun q hq => by
      have := ((hθ q).sub (hasDerivAt_id q)).hasDerivWithinAt (s := Ici q)
      rwa [hr q (h q ⟨hq.1, hq.2.le⟩), sub_self] at this
    have := constant_of_has_deriv_right_zero (hθc.sub continuous_id).continuousOn h1 s ⟨hs, le_rfl⟩
    simp only [Pi.sub_apply, id_eq, sub_zero] at this
    linarith
  suffices h : ∀ s ∈ Ioc 0 t, f s < 0 from ⟨h t ⟨ht, le_rfl⟩, hgrow t ht.le fun q hq => by
    rcases hq.1.eq_or_lt with rfl | h1
    exacts [h0, (h q ⟨h1, hq.2⟩).le]⟩
  by_contra! hex
  obtain ⟨s₀, hs₀, hfs₀⟩ := hex
  have hclosed : IsCompact (Icc η t ∩ f ⁻¹' Ici 0) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hfc)
  have hs₀η : η ≤ s₀ := by
    by_contra! h1
    exact (hneg s₀ ⟨hs₀.1, h1⟩).not_ge hfs₀
  obtain ⟨s₁, ⟨hs₁, hfs₁⟩, hmin⟩ := hclosed.exists_isMinOn ⟨s₀, ⟨hs₀η, hs₀.2⟩, hfs₀⟩
    continuousOn_id
  have hs₁0 : 0 < s₁ := hη.trans_le hs₁.1
  have hbefore : ∀ s ∈ Ioo 0 s₁, f s < 0 := fun s hs => by
    by_contra! h1
    have h2 : η ≤ s := by
      by_contra! h2
      exact (hneg s ⟨hs.1, h2⟩).not_ge h1
    exact (hmin (show s ∈ Icc η t ∩ f ⁻¹' Ici 0 from ⟨⟨h2, hs.2.le.trans hs₁.2⟩, h1⟩)).not_gt hs.2
  have hlim : f s₁ ≤ 0 := by
    have h1 : Tendsto f (𝓝[<] s₁) (𝓝 (f s₁)) := hfc.continuousAt.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hs₁0] with s hs using (hbefore s hs).le
  have hzero : f s₁ = 0 := hlim.antisymm hfs₁
  have hang := hgrow s₁ hs₁0.le fun q hq => by
    rcases hq.1.eq_or_lt with rfl | h1
    · exact h0
    rcases hq.2.eq_or_lt with rfl | h2
    exacts [hlim, (hbefore q ⟨h1, h2⟩).le]
  have h1 : θ s₁ < Real.pi / 2 := lt_of_cos_pos (by linarith [hs₁.2]) (hcos s₁ hzero)
  have h2 : 0 < Real.sin (θ s₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have h3 := hf s₁ (by rw [hzero, abs_zero]; exact hd.le)
  have h4 : 0 ≤ -(a s₁ * Real.sin (θ s₁)) := by
    have h5 : Tendsto (slope f s₁) (𝓝[<] s₁) (𝓝 (-(a s₁ * Real.sin (θ s₁)))) :=
      (hasDerivAt_iff_tendsto_slope.1 h3).mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
    refine ge_of_tendsto h5 ?_
    filter_upwards [Ioo_mem_nhdsLT hs₁0] with s hs
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonneg_of_nonpos (hbefore s hs).le (by linarith [hs.2])
  linarith [mul_pos (ha s₁ hlim) h2]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {X : N → EuclideanSpace ℝ (Fin 3)} {h : N → ℝ} {E : N → ℂ} {d : ℝ}

/-- The derivative of a function along a curve of the field. -/
theorem hasDerivAt_of_isMIntegralCurve {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {γ : ℝ → N} (hγ : IsMIntegralCurve (I := 𝓡 3) γ fun y => X y) (t : ℝ) :
    HasDerivAt (fun t => f (γ t)) (rateAlong X f (γ t)) t := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ t)
  have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f (γ t) D := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have h : HasFDerivAt (fun t => f (γ t)) (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) t :=
    (hD.comp t (hγ t)).hasFDerivAt
  have h1 : rateAlong X f (γ t) = D (X (γ t)) := rfl
  rw [h1]
  simpa using h.hasDerivAt

variable [IsManifold (𝓡 3) ∞ N]

/-- The turn rate along a smooth field is smooth. -/
theorem contMDiff_turnRate (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (turnRate X E) := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).re := reCLM.contDiff.contMDiff.comp hE
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im := imCLM.contDiff.contMDiff.comp hE
  exact (hre.mul (contMDiff_rateAlong him hX)).sub (him.mul (contMDiff_rateAlong hre hX))

/-- A map to the circle along a curve of the field. -/
theorem apply_eq_of_isMIntegralCurve (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    {γ : ℝ → N} (hγ : IsMIntegralCurve (I := 𝓡 3) γ fun y => X y) (t : ℝ) :
    E (γ t) = exp ((∫ s in (0 : ℝ)..t, turnRate X E (γ s) : ℝ) * I) * E (γ 0) := by
  have hc : Continuous fun s => turnRate X E (γ s) :=
    (continuous_turnRate hE hX).comp hγ.continuous
  have hJ : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, turnRate X E (γ s))
      (turnRate X E (γ t)) t := fun t => intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd : ∀ t, HasDerivAt (fun t => E (γ t)) (turnRate X E (γ t) * I * E (γ t)) t := fun t => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (γ t)
    have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) E (γ t) D :=
      (hE.mdifferentiableAt (by simp)).hasMFDerivAt
    have h : HasFDerivAt (fun t => E (γ t)) (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) t :=
      (hD.comp t (hγ t)).hasFDerivAt
    have h1 : D (X (γ t)) = turnRate X E (γ t) * I * E (γ t) :=
      complexRate_eq (hE.mdifferentiableAt (by simp)) (Eventually.of_forall hE1)
    rw [← h1]
    simpa using h.hasDerivAt
  set J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, turnRate X E (γ s)
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => exp (-(J t * I)) * E (γ t)) 0 t := fun t =>
    ((((hJ t).ofReal_comp.mul_const I).fun_neg.cexp).fun_mul (hd t)).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  have h0 : J 0 = 0 := intervalIntegral.integral_same
  simp only [h0, ofReal_zero, zero_mul, neg_zero, exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

variable [T2Space N] [CompactSpace N]

/-- **The lines.**  A field that turns `E` outside the side and crosses the edge with the sign
`-Im E` has lines, along which every map that the field turns outside the side turns. -/
theorem exists_hasLines (hd : 0 < d) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1) (hre : ∀ x, h x = 0 → (E x).re < 0)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hturn : ∀ x, h x ≤ d → 0 < turnRate X E x)
    (hrate : ∀ x, |h x| ≤ d → rateAlong X h x = (E x).im) :
    ∃ Θ, HasLines h E Θ ∧ ∀ G : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G → (∀ x, ‖G x‖ = 1) →
      (∀ x, h x < 0 → 0 < turnRate X G x) → ∃ J, IsTurnAngle h Θ G J := by
  -- the field with unit speed
  obtain ⟨a, ha, ha0, ha1⟩ : ∃ a : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a ∧ (∀ x, 0 ≤ a x) ∧
      ∀ x, h x ≤ 0 → a x * turnRate X E x = 1 := by
    obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
      (isClosed_le continuous_const hh.continuous : IsClosed {x | d ≤ h x})
      (isClosed_le hh.continuous continuous_const : IsClosed {x | h x ≤ 0})
      (disjoint_left.2 fun x (hx : d ≤ h x) (hx1 : h x ≤ 0) => by linarith)
    refine ⟨fun x => χ x * (turnRate X E x)⁻¹, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
    · rcases lt_or_ge (h x) d with hx | hx
      · exact (χ.contMDiff x).mul ((contDiffAt_inv ℝ (hturn x hx.le).ne').contMDiffAt.comp x
          (contMDiff_turnRate hE hX x))
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
        simp [hy]
    · rcases lt_or_ge (h x) d with hx | hx
      · exact mul_nonneg (hχ x).1 (inv_nonneg.2 (hturn x hx.le).le)
      · simp [(eventually_nhdsSet_iff_forall.1 hχ0 x hx).self_of_nhds]
    · simp [(eventually_nhdsSet_iff_forall.1 hχ1 x hx).self_of_nhds,
        (hturn x (hx.trans hd.le)).ne']
  set Y : N → EuclideanSpace ℝ (Fin 3) := fun x => a x • X x
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N) :=
    ha.smul_section hX
  have hrY : ∀ (f : N → ℝ) x, rateAlong Y f x = a x * rateAlong X f x := fun f x => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
    exact D.map_smul (a x) (X x)
  have htY : ∀ (F : N → ℂ) x, turnRate Y F x = a x * turnRate X F x := fun F x => by
    simp only [turnRate, hrY]
    ring
  obtain ⟨Θ, hΘ, h0, hcurve, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow (I := 𝓡 3) hY
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => absurd (mem_univ x) hx
  have hΘc : Continuous fun p : ℝ × N => Θ p.1 p.2 := hΘ.continuous
  have hflow : ∀ {F : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F → (∀ x, ‖F x‖ = 1) → ∀ x t,
      F (Θ t x) = exp ((∫ s in (0 : ℝ)..t, turnRate Y F (Θ s x) : ℝ) * I) * F x :=
      fun hF hF1 x t => by
    rw [apply_eq_of_isMIntegralCurve hF hF1 hY (hcurve x) t, h0]
  have hct : Continuous (turnRate Y E) := continuous_turnRate hE hY
  have key : ∀ σ : ℝ, σ * σ = 1 → ∀ x, h x ≤ 0 → ∀ u t : ℝ, 0 ≤ u → 0 < t →
      u + t < 3 * Real.pi / 2 → E x = -exp (σ * u * I) →
      h (Θ (σ * t) x) < 0 ∧ E (Θ (σ * t) x) = -exp (σ * (u + t : ℝ) * I) :=
      fun σ hσ x hx u t hu ht hut hEx => by
    have hc : Continuous fun s => Θ (σ * s) x :=
      hΘc.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
    set θ : ℝ → ℝ := fun s => u + σ * ∫ r in (0 : ℝ)..σ * s, turnRate Y E (Θ r x)
    have hEθ : ∀ s, E (Θ (σ * s) x) = -exp (σ * θ s * I) := fun s => by
      rw [hflow hE hE1, hEx, mul_neg, ← exp_add]
      congr 2
      simp only [θ]
      push_cast
      have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
      linear_combination -(((∫ r in (0 : ℝ)..σ * s, turnRate Y E (Θ r x) : ℝ) : ℂ) * I) * hσ'
    have hre' : ∀ s, (E (Θ (σ * s) x)).re = -Real.cos (σ * θ s) ∧
        (E (Θ (σ * s) x)).im = -Real.sin (σ * θ s) := fun s => by
      rw [hEθ, ← ofReal_mul, neg_re, neg_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      exact ⟨rfl, rfl⟩
    have hσ1 : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 hσ
    have hcs : ∀ r, Real.cos (σ * r) = Real.cos r ∧ σ * Real.sin (σ * r) = Real.sin r := fun r => by
      rcases hσ1 with rfl | rfl <;> simp
    have hcF : Continuous fun r => turnRate Y E (Θ r x) :=
      hct.comp (hΘc.comp (continuous_id.prodMk continuous_const))
    have h1 := angle_stays (f := fun s => h (Θ (σ * s) x)) (θ := θ) (a := fun s => a (Θ (σ * s) x))
      (r := fun s => turnRate Y E (Θ (σ * s) x)) hd (hh.continuous.comp hc) (fun s hs => by
        have h2 := (hasDerivAt_of_isMIntegralCurve hh (hcurve x) (σ * s)).comp s
          ((hasDerivAt_id s).const_mul σ)
        refine h2.congr_deriv ?_
        rw [hrY, hrate _ hs, (hre' s).2, ← (hcs (θ s)).2]
        ring) (ha.continuous.comp hc) (fun s hs => by
        have h2 := ha1 _ hs
        refine (ha0 _).lt_of_ne fun h3 => ?_
        rw [← h3, zero_mul] at h2
        exact zero_ne_one h2) (hct.comp hc) (fun s => by
        have h2 : HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, turnRate Y E (Θ r x))
            (turnRate Y E (Θ (σ * s) x)) (σ * s) := intervalIntegral.integral_hasDerivAt_right
          (hcF.intervalIntegrable _ _) (hcF.stronglyMeasurableAtFilter _ _) hcF.continuousAt
        refine (((h2.comp s
          ((hasDerivAt_id s).const_mul σ)).const_mul σ).const_add u).congr_deriv ?_
        linear_combination turnRate Y E (Θ (σ * s) x) * hσ) (fun s hs => by
        rw [htY, ha1 _ hs]) (fun s hs => by
        have h2 := hre _ hs
        rw [(hre' s).1, (hcs _).1] at h2
        linarith) (by simpa [h0] using hx) (by simpa [θ] using hu) ht (by simpa [θ] using hut)
    refine ⟨h1.1, ?_⟩
    rw [hEθ, h1.2]
    simp [θ]
  refine ⟨Θ, ⟨hΘc, h0, hadd, fun x t ht hx => ?_, fun x hx u t hu ht hut hEx => ?_,
    fun x hx u t hu ht hut hEx => ?_⟩, fun G hG hG1 hGt => ?_⟩
  · have h1 : ∫ s in (0 : ℝ)..t, turnRate Y E (Θ s x) = t := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
      · simp
      · rw [uIcc_of_le ht] at hs
        exact (htY E _).trans (ha1 _ (hx s hs))
    rw [hflow hE hE1, h1]
  · have := key 1 (by norm_num) x hx u t hu ht hut (by simpa using hEx)
    simpa using this
  · have := key (-1) (by norm_num) x hx u t hu ht hut (by simpa using hEx)
    rw [neg_one_mul] at this
    refine ⟨this.1, this.2.trans ?_⟩
    push_cast
    ring_nf
  · refine ⟨fun x t => ∫ s in (0 : ℝ)..t, turnRate Y G (Θ s x), ?_, fun x =>
      intervalIntegral.integral_same, hflow hG hG1, fun x b c hbc => ?_⟩
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : N × ℝ) s => turnRate Y G (Θ s p.1))
        ((continuous_turnRate hG hY).comp (hΘc.comp (continuous_snd.prodMk
          (continuous_fst.comp continuous_fst)))) continuous_snd
    · have hcG : Continuous fun r => turnRate Y G (Θ r x) :=
        (continuous_turnRate hG hY).comp (hΘc.comp (continuous_id.prodMk continuous_const))
      have h1 : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, turnRate Y G (Θ s x))
          (turnRate Y G (Θ t x)) t := fun t => intervalIntegral.integral_hasDerivAt_right
        (hcG.intervalIntegrable _ _) (hcG.stronglyMeasurableAtFilter _ _) hcG.continuousAt
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt).continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      have h2 := hbc t ht
      rw [(h1 t).deriv, htY]
      refine mul_pos ((ha0 _).lt_of_ne fun h3 => ?_) (hGt _ h2)
      have h4 := ha1 _ h2.le
      rw [← h3, zero_mul] at h4
      exact zero_ne_one h4

end FurtherProofs.PropertyP

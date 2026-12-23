/-
Coordinates at the crossings brought to a linear normal form.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Crossings

/-!
# The normal form at the crossings

Coordinates of negative determinant at the crossings are moved in narrow windows, with the middles
fixed, to affine ones, then to ones whose normal plane lies over the row, then to the standard
ones: the phase follows the imaginary part of the normal coordinate, the abscissa the real part
turned by a sign, the ordinate the parameter with a slope of the same sign.

## Main definitions

* `HandleCalculus.Calculus.normalPoint`.

## Main results

* `HandleCalculus.Calculus.HasCrossings.exists_affinePath`,
  `HandleCalculus.Calculus.HasCrossings.exists_normal`.
-/

noncomputable section

open Set Metric Function Module Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d n : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {η : ℝ} {D : CrossingData k d n} {K : Fin d → ℝ × ℂ → Y.carrier}

/-- The standard coordinates at a crossing with middle `p`, sign `e` and slope `κ`. -/
def normalPoint (p : ℝ × ℂ) (e κ : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + q.2.im, ⟨p.2.re + e * q.2.re, p.2.im + e * κ * q.1⟩)

/-- The middle of a window. -/
theorem zero_mem_windowBox {η : ℝ} (hη : 0 < η) : (0 : ℝ × ℂ) ∈ windowBox η :=
  ⟨by simpa using hη, by simpa using hη⟩

/-- Distinct crossings are distinct points. -/
theorem HasCrossings.middle_ne (hK : HasCrossings k A ψ β j η D K) {c c' : Fin n} (hc : c ≠ c') :
    levelPoint k A ψ β (D.point c 0) ≠ levelPoint k A ψ β (D.point c' 0) := fun e => by
  have h1 := (hK.eq_point c 0 (zero_mem_windowBox hK.eta_pos)).2
  have h2 := (hK.eq_point c' 0 (zero_mem_windowBox hK.eta_pos)).2
  rw [← h1, ← h2] at e
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at e
  obtain ⟨hi, z, hz⟩ := hK.isCores.injective _ _ _ _ e
  exact hc (hK.separated c c' z hi (by rw [hz, sub_self, abs_zero]; linarith [hK.eta_pos])).1

/-- The slope of the cut-off of a window along the middle line. -/
theorem exists_windowCutoff_slope : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ t : ℝ, |t| ≤ 2 * ρ →
    ∃ a : ℝ, |a| ≤ C / ρ ∧
      HasFDerivAt (Cerf.windowCutoff ρ) (a • ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (Cerf.contDiff_bump.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun ρ hρ t ht => ⟨deriv Cerf.bump (t / ρ) * ρ⁻¹, ?_, ?_⟩⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 hρ), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ((hC (t / ρ) ?_).trans (le_max_left _ _)) hρ.le
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    constructor
    · rw [le_div_iff₀ hρ]
      linarith
    · rw [div_le_iff₀ hρ]
      linarith
  · have hd : HasFDerivAt (fun q : ℝ × ℂ => Cerf.bump (q.1 * ρ⁻¹))
        ((deriv Cerf.bump (t / ρ) * ρ⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) := by
      have h1 := (Cerf.contDiff_bump.differentiable (by simp) (t / ρ)).hasDerivAt
      have h2 : HasFDerivAt (fun q : ℝ × ℂ => q.1 * ρ⁻¹) (ρ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ)
          (t, (0 : ℂ)) := hasFDerivAt_fst.mul_const _
      rw [← smul_smul]
      exact HasDerivAt.comp_hasFDerivAt (h₂ := Cerf.bump) (f := fun q : ℝ × ℂ => q.1 * ρ⁻¹) _
        (by rwa [← div_eq_mul_inv]) h2
    refine hd.congr_of_eventuallyEq ?_
    have hw : ∀ᶠ q : ℝ × ℂ in 𝓝 (t, 0), ‖q.2‖ < ρ :=
      (isOpen_lt (continuous_snd.norm) continuous_const).mem_nhds (by simpa using hρ)
    filter_upwards [hw] with q hq
    rw [Cerf.windowCutoff, Cerf.bump_eq_one (x := ‖q.2‖ ^ 2 / ρ ^ 2) (by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hq.le 2), mul_one, div_eq_mul_inv]

/-- **Affine coordinates move along a path of linear maps.** -/
theorem HasCrossings.exists_affinePath (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m) (p : Fin n → ℝ × ℂ)
    (M : Fin n → ℝ → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (hM : ∀ c, ContDiff ℝ ∞ (M c))
    (hpoint : ∀ c, ∀ q ∈ windowBox η, D.point c q = p c + M c 0 q)
    (hgood : ∀ c, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      Bijective (M c v + x • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv (M c) v (1, 0))) ∧
        ((M c v + x • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv (M c) v (1, 0))) (1, 0)).2.im
          ≠ 0) :
    ∃ η' > (0 : ℝ), ∃ K',
      HasCrossings k A ψ β j η' { D with point := fun c q => p c + M c 1 q } K' ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        IsLeftIsotopic k (pairCentre k) j (Cerf.shrink r K) (Cerf.shrink r K') := by
  have hp : ∀ c, D.point c 0 = p c := fun c => by
    rw [hpoint c 0 (zero_mem_windowBox hK.eta_pos), map_zero, add_zero]
  obtain ⟨C, hC0, hC⟩ := exists_windowCutoff_slope
  refine hK.exists_deformed (γ := fun c u q => p c + M c u q) h
    (fun c => (contDiff_const.add (((hM c).comp contDiff_fst).clm_apply contDiff_snd)).contDiffOn)
    (fun c q hq => (hpoint c q hq).symm) (fun c u _ => ?_) (fun c c' hc u _ v _ => ?_) ?_
      |>.imp fun η' ⟨hη', K', hK', _, hg⟩ => ⟨hη', K', hK', hg⟩
  · simp only [map_zero, add_zero, ← hp c]
    exact ⟨(hK.eq_point c 0 (zero_mem_windowBox hK.eta_pos)).1, hK.point_zero c⟩
  · simp only [map_zero, add_zero, ← hp]
    exact hK.middle_ne hc
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ c u hu t ht
    obtain ⟨a, -, ha⟩ := hC ρ hρ t ht
    set v := u * Cerf.windowCutoff ρ (t, 0)
    have hv : v ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 (windowCutoff_mem ρ _).1,
      mul_le_one₀ hu.2 (windowCutoff_mem ρ _).1 (windowCutoff_mem ρ _).2⟩
    have h1 : HasFDerivAt (fun q => M c (u * Cerf.windowCutoff ρ q))
        ((u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv (M c) v)) (t, 0) := by
      have hMd := ((hM c).differentiable (by simp) v).hasDerivAt
      exact hMd.hasFDerivAt.comp (t, (0 : ℂ)) (ha.const_mul u)
    have h2 : HasFDerivAt (fun q => p c + M c (u * Cerf.windowCutoff ρ q) q)
        (M c v + (u * a * t) •
          (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv (M c) v (1, 0))) (t, 0) := by
      refine ((h1.clm_apply (hasFDerivAt_id (t, (0 : ℂ)))).const_add (p c)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun e => ?_
      have et : ((t, 0) : ℝ × ℂ) = t • ((1 : ℝ), (0 : ℂ)) := by simp
      have emap : deriv (M c) v (t, 0) = t • deriv (M c) v (1, 0) := by rw [et, map_smul]
      simp only [add_apply, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply, id, smul_eq_mul,
        ContinuousLinearMap.coe_fst', FunLike.coe_smul, Pi.smul_apply, emap, smul_smul, v]
      module
    rw [h2.fderiv]
    exact hgood c v hv _

/-- A continuous path of bijective linear maps keeps the sign of the determinant. -/
theorem det_neg_of_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ → E →L[ℝ] E} (hM : Continuous M) (hb : ∀ v ∈ Icc (0 : ℝ) 1, Bijective (M v))
    (h0 : (M 0).det < 0) : (M 1).det < 0 := by
  by_contra h1
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc zero_le_one
    (ContinuousLinearMap.continuous_det.comp hM).continuousOn ⟨h0.le, not_lt.1 h1⟩
  exact (LinearEquiv.ofBijective (M v).toLinearMap (hb v hv)).isUnit_det'.ne_zero e

/-- The determinant of the standard coordinates. -/
theorem det_standard {N : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)} {a e : ℝ}
    (hN : ∀ t w, N (t, w) = (w.im, ⟨e * w.re, a * t⟩)) : N.det = -(a * e) := by
  set b : Basis (Fin 3) ℝ (ℝ × ℂ) :=
    ((Basis.singleton (Fin 1) ℝ).prod Complex.basisOneI).reindex finSumFinEquiv
  have s0 : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have s1 : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := rfl
  have s2 : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := rfl
  have b0 : b 0 = (1, 0) := by simp [b, s0]
  have b1 : b 1 = (0, 1) := by simp [b, s1]
  have b2 : b 2 = (0, Complex.I) := by simp [b, s2]
  have r0 : ∀ p, b.repr p 0 = p.1 := fun p => by simp [b, s0]
  have r1 : ∀ p, b.repr p 1 = p.2.re := fun p => by simp [b, s1]
  have r2 : ∀ p, b.repr p 2 = p.2.im := fun p => by simp [b, s2]
  show LinearMap.det N.toLinearMap = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, b0, b1, b2, r0, r1, r2, ContinuousLinearMap.coe_coe, hN]
  simp
  ring

/-- An injective linear map of the plane is joined to a standard one by injective ones. -/
theorem exists_planePath (B : ℂ →L[ℝ] ℂ) (hB : Injective B) :
    ∃ (e : ℝ) (P : ℝ → ℂ →L[ℝ] ℂ), (e = 1 ∨ e = -1) ∧ ContDiff ℝ ∞ P ∧ P 0 = B ∧
      (∀ w, P 1 w = ⟨w.im, e * w.re⟩) ∧ ∀ v ∈ Icc (0 : ℝ) 1, Injective (P v) := by
  obtain ⟨a, b, hab⟩ := Cerf.exists_eq_mul_add_mul_conj B
  have hinj : Injective fun w => a * w + b * starRingEnd ℂ w := fun w w' e =>
    hB ((hab w).trans (e.trans (hab w').symm))
  -- a path for either handedness
  have key : ∀ (f : ℂ ≃L[ℝ] ℂ), (∀ w, ‖f w‖ = ‖w‖) → ∀ lam T r : ℂ, lam ≠ 0 → T ≠ 0 → ‖r‖ < 1 →
      ∃ P : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ P ∧
        (∀ w, P 0 w = lam * (f w + r * starRingEnd ℂ (f w))) ∧ (∀ w, P 1 w = T * f w) ∧
          ∀ v ∈ Icc (0 : ℝ) 1, Injective (P v) := by
    intro f hf lam T r hlam hT hr
    set E : ℝ → ℂ := fun v => Complex.exp ((1 - v) * Complex.log lam + v * Complex.log T)
    set P : ℝ → ℂ →L[ℝ] ℂ := fun v => E v • ((ContinuousLinearMap.id ℝ ℂ) +
      (((1 - v : ℝ) : ℂ) * r) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp (f : ℂ →L[ℝ] ℂ)
    have hP : ∀ v w, P v w = E v * (f w + (1 - v : ℝ) * r * starRingEnd ℂ (f w)) := fun v w => by
      simp [P, mul_add]
    refine ⟨P, ?_, fun w => ?_, fun w => ?_, fun v hv => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun v : ℝ => (v : ℂ) := Complex.ofRealCLM.contDiff
      have hE : ContDiff ℝ ∞ E := Complex.contDiff_exp.comp
        (((contDiff_const.sub h1).mul contDiff_const).add (h1.mul contDiff_const))
      exact hE.smul ((contDiff_const.add (((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub contDiff_id)).mul contDiff_const).smul contDiff_const)).clm_comp
          contDiff_const)
    · simp [hP, E, Complex.exp_log hlam]
    · simp [hP, E, Complex.exp_log hT]
    · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      rw [hP, mul_eq_zero, or_iff_right (show E v ≠ 0 from Complex.exp_ne_zero _)] at hw
      by_contra h0
      have h3 := congrArg norm (eq_neg_of_add_eq_zero_left hw)
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hv.2), hf] at h3
      have h4 : (1 - v) * ‖r‖ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg r) (by linarith [hv.1])) hr
      nlinarith [norm_pos_iff.2 h0]
  rcases lt_or_gt_of_ne (Cerf.norm_ne_norm_of_injective hinj) with hlt | hlt
  · have hb : b ≠ 0 := norm_pos_iff.1 ((norm_nonneg a).trans_lt hlt)
    obtain ⟨P, hP, h0, h1, hi⟩ := key Complex.conjCLE (fun w => by simp) b
      Complex.I (a / b) hb Complex.I_ne_zero
      (by rwa [norm_div, div_lt_one (norm_pos_iff.2 hb)])
    refine ⟨1, P, Or.inl rfl, hP, ContinuousLinearMap.ext fun w => ?_, fun w => ?_, hi⟩
    · rw [h0, hab, Complex.conjCLE_apply, Complex.conj_conj]
      field_simp
      ring
    · rw [h1, Complex.conjCLE_apply]
      apply Complex.ext <;> simp
  · have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt hlt)
    obtain ⟨P, hP, h0, h1, hi⟩ := key (ContinuousLinearEquiv.refl ℝ ℂ) (fun w => rfl) a
      (-Complex.I) (b / a) ha (neg_ne_zero.2 Complex.I_ne_zero)
      (by rwa [norm_div, div_lt_one (norm_pos_iff.2 ha)])
    refine ⟨-1, P, Or.inr rfl, hP, ContinuousLinearMap.ext fun w => ?_, fun w => ?_, hi⟩
    · rw [h0, hab, ContinuousLinearEquiv.refl_apply]
      field_simp
    · rw [h1, ContinuousLinearEquiv.refl_apply]
      apply Complex.ext <;> simp

/-- **Affine coordinates.**  The coordinates become their linear parts. -/
theorem HasCrossings.exists_linearised (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hdet : ∀ c, (fderiv ℝ (D.point c) 0).det < 0) :
    ∃ η' > (0 : ℝ), ∃ K', HasCrossings k A ψ β j η'
        { D with point := fun c q => D.point c 0 + fderiv ℝ (D.point c) 0 q } K' ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        IsLeftIsotopic k (pairCentre k) j (Cerf.shrink r K) (Cerf.shrink r K') := by
  have hη := hK.eta_pos
  have h0 := zero_mem_windowBox hη
  have hpt : ∀ c, ∀ q ∈ windowBox η, ContDiffAt ℝ ∞ (D.point c) q := fun c q hq =>
    (hK.contDiffOn_point c).contDiffAt ((isOpen_windowBox η).mem_nhds hq)
  set L := fun c => fderiv ℝ (D.point c) 0
  set R : Fin n → ℝ × ℂ → ℝ × ℂ := fun c q => D.point c 0 + L c q - D.point c q
  obtain ⟨C, hC0, hC⟩ := exists_windowCutoff_slope
  have hgood : ∀ c, ∀ᶠ E in 𝓝 (L c),
      Bijective (E : ℝ × ℂ →L[ℝ] ℝ × ℂ) ∧ (E (1, 0)).2.im ≠ 0 := fun c => by
    filter_upwards [ContinuousLinearMap.continuous_det.continuousAt.eventually_ne (hdet c).ne,
      (Complex.continuous_im.comp (continuous_snd.comp
        (ContinuousLinearMap.apply ℝ (ℝ × ℂ) ((1 : ℝ), (0 : ℂ))).continuous))
          |>.continuousAt.eventually_ne
        (hK.slope_ne_zero c)] with E hE hE'
    exact ⟨(LinearMap.equivOfDetNeZero E.toLinearMap hE).bijective, hE'⟩
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > (0 : ℝ), ∀ c E, ‖E - L c‖ < δ →
      Bijective (E : ℝ × ℂ →L[ℝ] ℝ × ℂ) ∧ (E (1, 0)).2.im ≠ 0 := by
    choose δ hδ hball using fun c => Metric.eventually_nhds_iff.1 (hgood c)
    obtain ⟨b, hb, hbδ⟩ : ∃ b > (0 : ℝ), ∀ c, b ≤ δ c := by
      have : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ c, b ≤ δ c := Filter.eventually_all.2 fun c => by
        filter_upwards [Ioo_mem_nhdsGT (hδ c)] with b hb
        exact hb.2.le
      obtain ⟨b, hb, hb'⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨b, hb', hb⟩
    exact ⟨b, hb, fun c E hE => hball c ((dist_eq_norm E (L c)).trans_lt (hE.trans_le (hbδ c)))⟩
  set ε := δ / (4 * (C + 1))
  have hε : 0 < ε := by positivity
  have hR : ∀ᶠ q in 𝓝 (0 : ℝ × ℂ), ∀ c, q ∈ windowBox η ∧
      ‖fderiv ℝ (D.point c) q - L c‖ ≤ ε ∧ ‖R c q‖ ≤ ε * ‖q‖ := Filter.eventually_all.2 fun c => by
    have h1 := ((hpt c 0 h0).fderiv_right (m := 0) (by simp)).continuousAt
    filter_upwards [(isOpen_windowBox η).mem_nhds h0,
      h1.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε),
      ((hpt c 0 h0).differentiableAt (by simp)).hasFDerivAt.isLittleO.def hε] with q hq hq1 hq2
    rw [sub_zero] at hq2
    refine ⟨hq, by rwa [mem_preimage, mem_closedBall, dist_eq_norm] at hq1, ?_⟩
    rwa [show R c q = -(D.point c q - D.point c 0 - L c q) by simp only [R]; abel, norm_neg]
  obtain ⟨r₀, hr₀, hR₀⟩ := Metric.eventually_nhds_iff.1 hR
  refine hK.exists_deformed (γ := fun c u q => if u = 1 then D.point c 0 + L c q
      else D.point c q + u • R c q) h ?_ ?_ ?_ ?_ ?_ |>.imp fun η' => fun ⟨hη', K', hK', _, hg⟩ =>
    ⟨hη', K', by simpa using hK', hg⟩
  all_goals
    have hform : ∀ (c : Fin n) (u : ℝ) (q : ℝ × ℂ),
        (if u = 1 then D.point c 0 + L c q else D.point c q + u • R c q) =
          D.point c q + u • R c q := fun c u q => by
      split_ifs with hu
      · subst hu
        rw [one_smul]
        simp only [R]
        abel
      · rfl
    simp only [hform]
  · intro c
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => D.point c p.2) (univ ×ˢ windowBox η) :=
      (hK.contDiffOn_point c).comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact h1.add (contDiff_fst.contDiffOn.smul
      ((contDiffOn_const.add ((L c).contDiff.comp contDiff_snd).contDiffOn).sub h1))
  · intro c q _
    simp
  · intro c u _
    rw [show D.point c 0 + u • R c 0 = D.point c 0 by simp [R]]
    exact ⟨(hK.eq_point c 0 h0).1, hK.point_zero c⟩
  · intro c c' hc u _ v _
    simpa [R] using hK.middle_ne hc
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r₀ / 4 by positivity)] with ρ hρ c u hu t ht
    obtain ⟨a, haC, ha⟩ := hC ρ hρ.1 t ht
    have hdist : dist ((t, 0) : ℝ × ℂ) 0 < r₀ := by
      rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, norm_zero]
      constructor <;> linarith [hρ.2]
    obtain ⟨hq, hDq, hRq⟩ := hR₀ hdist c
    set v := u * Cerf.windowCutoff ρ (t, 0)
    have hv0 : 0 ≤ v := mul_nonneg hu.1 (windowCutoff_mem ρ _).1
    have hv1 : v ≤ 1 := mul_le_one₀ hu.2 (windowCutoff_mem ρ _).1 (windowCutoff_mem ρ _).2
    set DS := fderiv ℝ (D.point c) (t, 0)
    have hS : HasFDerivAt (D.point c) DS (t, 0) :=
      ((hpt c _ hq).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt (fun q => D.point c q + (u * Cerf.windowCutoff ρ q) • R c q)
        (DS + (v • (L c - DS) +
          (u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (R c (t, 0)))) (t, 0) :=
      hS.add ((ha.const_mul u).smul ((((L c).hasFDerivAt).const_add _).sub hS))
    rw [hd.fderiv]
    refine hball c _ ?_
    have e : DS + (v • (L c - DS) +
        (u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (R c (t, 0))) - L c =
        (1 - v) • (DS - L c) +
          (u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (R c (t, 0)) := by
      module
    rw [e]
    have e1 : ‖(1 - v) • (DS - L c)‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hDq
    have e2 : ‖(u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (R c (t, 0))‖ ≤
        C / ρ * (ε * (2 * ρ)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      refine mul_le_mul ?_ (hRq.trans (mul_le_mul_of_nonneg_left ?_ hε.le)) (norm_nonneg _)
        (div_nonneg hC0 hρ.1.le)
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg hu.1, Real.norm_eq_abs, ← mul_assoc]
        calc u * |a| * ‖ContinuousLinearMap.fst ℝ ℝ ℂ‖ ≤ 1 * (C / ρ) * 1 :=
              mul_le_mul (mul_le_mul hu.2 haC (abs_nonneg a) zero_le_one)
                (ContinuousLinearMap.norm_fst_le ℝ ℝ ℂ) (norm_nonneg _)
                (by rw [one_mul]; exact div_nonneg hC0 hρ.1.le)
          _ = C / ρ := by ring
      · rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_le_iff]
        exact ⟨ht, by linarith [hρ.1]⟩
    have e3 : C / ρ * (ε * (2 * ρ)) = 2 * C * ε := by
      field_simp [hρ.1.ne']
    calc _ ≤ ε + 2 * C * ε := (norm_add_le _ _).trans (add_le_add e1 (e2.trans_eq e3))
      _ < δ := by
        rw [show ε + 2 * C * ε = δ * ((1 + 2 * C) / (4 * (C + 1))) by simp only [ε]; ring]
        refine mul_lt_of_lt_one_right hδ ?_
        rw [div_lt_one (by positivity)]
        linarith

/-- **The normal form.**  Coordinates of negative determinant become standard ones. -/
theorem HasCrossings.exists_normal (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hdet : ∀ c, (fderiv ℝ (D.point c) 0).det < 0) :
    ∃ η' > (0 : ℝ), ∃ (e κ : Fin n → ℝ) (K' : Fin d → ℝ × ℂ → Y.carrier),
      (∀ c, e c = 1 ∨ e c = -1) ∧ (∀ c, 0 < κ c) ∧
      HasCrossings k A ψ β j η'
        { D with point := fun c => normalPoint (D.point c 0) (e c) (κ c) } K' ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        IsLeftIsotopic k (pairCentre k) j (Cerf.shrink r K) (Cerf.shrink r K') := by
  obtain ⟨η₁, -, K₁, hK₁, hg₁⟩ := hK.exists_linearised h hdet
  set p := fun c => D.point c 0
  set L := fun c => fderiv ℝ (D.point c) 0
  set a : Fin n → ℝ := fun c => (L c (1, 0)).2.im
  have ha : ∀ c, a c ≠ 0 := hK.slope_ne_zero
  set fst' := ContinuousLinearMap.fst ℝ ℝ ℂ
  -- the normal plane onto the row
  set N : Fin n → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun c =>
    ((Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (L c))).comp
      ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).smulRight
        (((1 : ℝ), (0 : ℂ)))
  have hN : ∀ c q, N c q = ((L c (0, q.2)).2.im, (0 : ℂ)) := fun c q => by simp [N]
  set M : Fin n → ℝ → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun c u =>
    (L c).comp (ContinuousLinearMap.id ℝ _ - (u / a c) • N c)
  have hMc : ∀ c, ContDiff ℝ ∞ (M c) := fun c => contDiff_const.clm_comp
    (contDiff_const.sub ((contDiff_id.div_const _).smul contDiff_const))
  have hM1 : ∀ c u, M c u (1, 0) = L c (1, 0) := fun c u => by simp [M, hN, Prod.mk_zero_zero]
  have hM0 : ∀ c, M c 0 = L c := fun c =>
    ContinuousLinearMap.ext fun q => by simp [M]
  have hMb : ∀ c u, Bijective (M c u) := fun c u => by
    have hi : Injective (M c u) := (injective_iff_map_eq_zero _).2 fun q hq => by
      have hLi : Injective (L c) :=
        (LinearMap.equivOfDetNeZero (L c).toLinearMap (hdet c).ne).injective
      have : q - (u / a c) • N c q = 0 := hLi (hq.trans (map_zero _).symm)
      rw [hN] at this
      have hw : q.2 = 0 := by simpa using congrArg Prod.snd this
      have ht : q.1 = 0 := by
        have := congrArg Prod.fst this
        rw [hw] at this
        simpa [Prod.mk_zero_zero] using this
      exact Prod.ext ht hw
    exact ⟨hi, LinearMap.surjective_of_injective (f := (M c u).toLinearMap) hi⟩
  obtain ⟨η₂, -, K₂, hK₂, hg₂⟩ := hK₁.exists_affinePath h p M hMc
    (fun c q _ => by rw [hM0]) fun c v _ x => by
      have hd : deriv (M c) v (1, 0) = 0 := by
        have hdd : HasDerivAt (fun u => M c u (1, 0)) (deriv (M c) v (1, 0)) v :=
          (ContinuousLinearMap.apply ℝ (ℝ × ℂ) ((1 : ℝ), (0 : ℂ))).hasFDerivAt.comp_hasDerivAt v
            ((hMc c).differentiable (by simp) v).hasDerivAt
        simp only [hM1] at hdd
        exact hdd.unique (hasDerivAt_const v _)
      rw [hd, show M c v + x • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (0 : ℝ × ℂ) = M c v from
        ContinuousLinearMap.ext fun q => by simp, hM1]
      exact ⟨hMb c v, ha c⟩
  set L' := fun c => M c 1
  have hflat : ∀ c w, (L' c (0, w)).2.im = 0 := fun c w => by
    have e : ((0 : ℝ), w) - (1 / a c) • ((L c (0, w)).2.im, (0 : ℂ)) =
        ((0 : ℝ), w) - ((L c (0, w)).2.im / a c) • ((1 : ℝ), (0 : ℂ)) := by
      refine Prod.ext ?_ (by simp)
      simp
      ring
    simp only [L', M, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, hN, e]
    rw [map_sub, map_smul, Prod.snd_sub, Prod.smul_snd, Complex.sub_im, Complex.smul_im,
      smul_eq_mul]
    show _ - (L c (0, w)).2.im / a c * a c = 0
    rw [div_mul_cancel₀ _ (ha c), sub_self]
  have hdet' : ∀ c, (L' c).det < 0 := fun c => det_neg_of_path (hMc c).continuous
    (fun v _ => hMb c v) (by rw [hM0]; exact hdet c)
  -- the block of the normal plane
  set B : Fin n → ℂ →L[ℝ] ℂ := fun c =>
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).comp ((L' c).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))).prod
        (Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
          ((L' c).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)))))
  have hB : ∀ c w, B c w = ⟨(L' c (0, w)).1, (L' c (0, w)).2.re⟩ := fun c w => by
    apply Complex.ext <;> simp [B, Complex.equivRealProdCLM_symm_apply]
  choose e P he hP hP0 hP1 hPi using fun c => exists_planePath (B c)
    ((injective_iff_map_eq_zero _).2 fun w hw => by
      rw [hB, Complex.ext_iff] at hw
      have h0 : L' c (0, w) = 0 := Prod.ext hw.1 (Complex.ext hw.2 (hflat c w))
      exact congrArg Prod.snd ((hMb c 1).1 (h0.trans (map_zero _).symm)))
  set col : Fin n → ℝ → ℝ × ℂ := fun c u =>
    (1 - u) • L' c (1, 0) + u • ((0 : ℝ), (a c : ℂ) * Complex.I)
  set emb : ℂ →L[ℝ] ℝ × ℂ := Complex.reCLM.prod (Complex.ofRealCLM.comp Complex.imCLM)
  set M' : Fin n → ℝ → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun c u =>
    fst'.smulRight (col c u) + emb.comp ((P c u).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hM'c : ∀ c, ContDiff ℝ ∞ (M' c) := fun c => by
    have h1 : ContDiff ℝ ∞ (col c) := ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
    exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) (ℝ × ℂ) fst').contDiff.comp h1).add
      (contDiff_const.clm_comp ((hP c).clm_comp contDiff_const))
  have hcol : ∀ c u, (col c u).2.im = a c := fun c u => by
    simp only [col, L', hM1, Prod.snd_add, Prod.smul_snd, Complex.add_im, Complex.smul_im,
      smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
      mul_zero, add_zero]
    show (1 - u) * a c + u * a c = a c
    ring
  have hM'0 : ∀ c, M' c 0 = L' c := fun c => by
    refine ContinuousLinearMap.ext fun q => ?_
    have hq : q = q.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), q.2) := by simp
    conv_rhs => rw [hq, map_add, map_smul]
    simp only [M', col, fst', sub_zero, one_smul, zero_smul, add_zero, hP0, hB,
      add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    congr 1
    refine Prod.ext (by simp [emb]) (Complex.ext (by simp [emb]) ?_)
    simp [emb, hflat]
  have hgood : ∀ c, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      Bijective (M' c v + x • fst'.smulRight (deriv (M' c) v (1, 0))) ∧
        ((M' c v + x • fst'.smulRight (deriv (M' c) v (1, 0))) (1, 0)).2.im ≠ 0 := by
    intro c v hv x
    have hM'1 : ∀ u, M' c u (1, 0) = col c u := fun u => by simp [M', fst', emb]
    have hd : (deriv (M' c) v (1, 0)).2.im = 0 := by
      have hdd : HasDerivAt (fun u => (M' c u (1, 0)).2.im) (deriv (M' c) v (1, 0)).2.im v :=
        ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).comp
          (ContinuousLinearMap.apply ℝ (ℝ × ℂ) ((1 : ℝ), (0 : ℂ)))).hasFDerivAt.comp_hasDerivAt v
            ((hM'c c).differentiable (by simp) v).hasDerivAt
      simp only [hM'1, hcol] at hdd
      exact hdd.unique (hasDerivAt_const v _)
    set r := deriv (M' c) v (1, 0)
    have happ : ∀ q : ℝ × ℂ, (M' c v + x • fst'.smulRight r) q =
        q.1 • col c v + emb (P c v q.2) + (x * q.1) • r := fun q => by
      simp [M', fst', smul_smul]
    have him : ∀ q : ℝ × ℂ, ((M' c v + x • fst'.smulRight r) q).2.im = q.1 * a c := fun q => by
      rw [happ]
      simp only [Prod.snd_add, Prod.smul_snd, Complex.add_im, Complex.smul_im, smul_eq_mul, hd,
        mul_zero, add_zero, hcol]
      simp [emb]
    refine ⟨?_, by rw [him]; simpa using ha c⟩
    have hi : Injective (M' c v + x • fst'.smulRight r) :=
      (injective_iff_map_eq_zero _).2 fun q hq => by
        have ht : q.1 = 0 := by
          have := him q
          rw [hq] at this
          simpa [ha c] using this
        rw [happ, ht, zero_smul, mul_zero, zero_smul, zero_add, add_zero] at hq
        have hw : P c v q.2 = 0 := by
          apply Complex.ext
          · simpa [emb] using congrArg Prod.fst hq
          · simpa [emb] using congrArg (fun y : ℝ × ℂ => y.2.re) hq
        exact Prod.ext ht (hPi c v hv (hw.trans (map_zero _).symm))
    exact ⟨hi, LinearMap.surjective_of_injective
      (f := (M' c v + x • fst'.smulRight r).toLinearMap) hi⟩
  obtain ⟨η₃, hη₃, K₃, hK₃, hg₃⟩ := hK₂.exists_affinePath h p M' hM'c
    (fun c q _ => by rw [hM'0]) hgood
  have hM'1 : ∀ c t w, M' c 1 (t, w) = (w.im, ⟨e c * w.re, a c * t⟩) := fun c t w => by
    simp only [M', col, emb, fst', sub_self, zero_smul, one_smul, zero_add,
      add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, hP1]
    refine Prod.ext (by simp) (Complex.ext (by simp) (by simp [mul_comm]))
  have hsign : ∀ c, 0 < a c * e c := fun c => by
    have := det_neg_of_path (hM'c c).continuous
      (fun v hv => by simpa using (hgood c v hv 0).1) (by rw [hM'0]; exact hdet' c)
    rw [det_standard (hM'1 c)] at this
    linarith
  refine ⟨η₃, hη₃, e, fun c => a c * e c, K₃, he, hsign, ?_, ?_⟩
  · convert hK₃ using 4 with c q
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp only [hM'1, normalPoint, p] <;> simp
    rcases he c with e1 | e1 <;> simp [e1]
  · filter_upwards [hg₁, hg₂, hg₃] with r r1 r2 r3
    exact (r1.trans r2).trans r3

end HandleCalculus.Calculus

end

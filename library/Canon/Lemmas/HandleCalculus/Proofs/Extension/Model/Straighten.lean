/-
The cut domain is the disc with one hole fewer.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Rays
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# The cut domain

A diffeomorphism of the plane which moves every point along its ray carries the cut domain onto
the disc with the holes other than the one cut open.

## Main results

* `HandleCalculus.exists_diffeomorph_of_radial`: maps `p ↦ μ p • p` with `μ` positive and not
  decreasing along the rays.
* `HandleCalculus.IsCut.exists_straighten`
* `HandleCalculus.IsCut.exists_ambient`: the body of the cut domain is the one with a hole fewer.
-/

open Set Metric Filter Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- A radial map whose factor is at least one and does not decrease along the rays is a
diffeomorphism. -/
theorem exists_diffeomorph_of_radial {μ : Plane → ℝ} (hμ : ContDiff ℝ ∞ μ) (h1 : ∀ p, 1 ≤ μ p)
    (hd : ∀ p, 0 ≤ fderiv ℝ μ p p) :
    ∃ φ : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane, ∀ p, φ p = μ p • p := by
  let T : Plane → Plane := fun p => μ p • p
  have hT : ContDiff ℝ ∞ T := hμ.smul contDiff_id
  -- along a ray
  have hray : ∀ p : Plane, p ≠ 0 → StrictMonoOn (fun t : ℝ => μ (t • p) * t) (Ici 0) := by
    intro p _
    have hmono : ∀ t, 0 ≤ t → HasDerivAt (fun t : ℝ => μ (t • p) * t)
        (fderiv ℝ μ (t • p) (t • p) + μ (t • p)) t := fun t _ => by
      have hl : HasDerivAt (fun t : ℝ => t • p) p t := by
        simpa using (hasDerivAt_id t).smul_const p
      have h2 : HasDerivAt (fun t : ℝ => μ (t • p)) (fderiv ℝ μ (t • p) p) t :=
        ((hμ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • p)
          t hl
      refine (h2.mul (hasDerivAt_id t)).congr_deriv ?_
      simp only [id_eq, map_smul, smul_eq_mul]
      ring
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((hμ.continuous.comp (continuous_id.smul continuous_const)).mul continuous_id).continuousOn
      fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hmono t (le_of_lt ht)).deriv]
    linarith [h1 (t • p), hd (t • p)]
  have hbij : Bijective T := by
    constructor
    · intro p q hpq
      rcases eq_or_ne p 0 with rfl | hp
      · have h2 : μ q • q = 0 := by simpa [T] using hpq.symm
        exact ((smul_eq_zero.1 h2).resolve_left (by linarith [h1 q])).symm
      · have hq : q = (μ p / μ q) • p := by
          rw [div_eq_mul_inv, mul_comm, mul_smul, show μ p • p = μ q • q from hpq, smul_smul,
            inv_mul_cancel₀ (by linarith [h1 q]), one_smul]
        set t := μ p / μ q with ht
        have ht0 : 0 ≤ t := div_nonneg (by linarith [h1 p]) (by linarith [h1 q])
        have heq : μ (t • p) * t = μ ((1 : ℝ) • p) * 1 := by
          rw [one_smul, mul_one, ← hq, ht]
          exact mul_div_cancel₀ _ (by linarith [h1 q])
        rw [hq, (hray p hp).injOn (show t ∈ Ici 0 from ht0) (mem_Ici.2 (zero_le_one (α := ℝ)))
          heq, one_smul]
    · intro y
      have hc : Continuous fun t : ℝ => μ (t • y) * t :=
        (hμ.continuous.comp (continuous_id.smul continuous_const)).mul continuous_id
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        (show (1 : ℝ) ∈ Icc (μ ((0 : ℝ) • y) * 0) (μ ((1 : ℝ) • y) * 1) from
          ⟨by simp, by simpa using h1 y⟩)
      refine ⟨t • y, ?_⟩
      simp only [T, smul_smul]
      rw [show μ (t • y) * t = 1 from ht, one_smul]
  have hderiv : ∀ p, Bijective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) T p) := fun p => by
    rw [mfderiv_eq_fderiv]
    have hTd : HasFDerivAt T (μ p • ContinuousLinearMap.id ℝ Plane +
        (fderiv ℝ μ p).smulRight p) p :=
      ((hμ.differentiable (by simp)) p).hasFDerivAt.smul (hasFDerivAt_id p)
    rw [hTd.fderiv]
    set L : Plane →L[ℝ] Plane :=
      μ p • ContinuousLinearMap.id ℝ Plane + (fderiv ℝ μ p).smulRight p
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
      have hv' : μ p • v + fderiv ℝ μ p v • p = 0 := hv
      have h2 : μ p * fderiv ℝ μ p v + fderiv ℝ μ p v * fderiv ℝ μ p p = 0 := by
        simpa using congrArg (fderiv ℝ μ p) hv'
      rw [mul_comm (μ p), ← mul_add, mul_eq_zero] at h2
      have h3 := h2.resolve_right (by linarith [h1 p, hd p])
      rw [h3, zero_smul, add_zero] at hv'
      exact (smul_eq_zero.1 hv').resolve_left (by linarith [h1 p])
    exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hT.contMDiff hbij
    hderiv
  exact ⟨φ, fun p => congrFun hφ p⟩

open Classical in
/-- The distance to the end of the ray through a point in a cut domain. -/
def polarEnd (m : ℕ) (X : ℝ → ℝ) (p : Plane) : ℝ :=
  if 0 < p 0 ∧ |p 1| < 5 * stepRadius m * p 0 then
    X (p 1 / p 0) * Real.sqrt (1 + (p 1 / p 0) ^ 2)
  else 1

variable {m : ℕ} {g : Plane → ℝ} (hg : IsCut m g) {X : ℝ → ℝ}
  (hXs : ContDiffOn ℝ ∞ X (Ioo (-(5 * stepRadius m)) (5 * stepRadius m)))
  (hX : ∀ σ, |σ| ≤ 5 * stepRadius m → 1 / 4 < X σ ∧ X σ < 6 / 5 ∧ g (rayPoint (X σ) σ) = 0 ∧
    (∀ x, 1 / 4 ≤ x → x < X σ → g (rayPoint x σ) < 0) ∧ ∀ x, X σ < x → 0 < g (rayPoint x σ))

include hg hX in
/-- Near the sides of the wedge the rays end on the unit circle. -/
theorem rayEnd_mul_sqrt_eq_one {σ : ℝ} (h4 : 4 * stepRadius m < |σ|)
    (h5 : |σ| ≤ 5 * stepRadius m) : X σ * Real.sqrt (1 + σ ^ 2) = 1 := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  obtain ⟨hx1, -, hx0, -, -⟩ := hX σ h5
  have hf : stepFun m (rayPoint (X σ) σ) = 0 := by
    rw [← hg.eq_of _ (.inr ?_)]
    · exact hx0
    · rw [rayPoint_one, rayPoint_zero, abs_mul, abs_of_pos (by linarith : 0 < X σ)]
      nlinarith
  rcases mul_eq_zero.1 hf with h | h
  · rw [plane_norm_sq, rayPoint_zero, rayPoint_one, sub_eq_zero] at h
    rw [← Real.sqrt_sq (by linarith : 0 ≤ X σ), ← Real.sqrt_mul (sq_nonneg _)]
    rw [show X σ ^ 2 * (1 + σ ^ 2) = X σ ^ 2 + (X σ * σ) ^ 2 by ring, h, Real.sqrt_one]
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
    have hn : ‖rayPoint (X σ) σ - stepCentre m i‖ = stepRadius m :=
      (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (sub_eq_zero.1 hi)
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [plane_norm_sq, stepCentre_zero] at hi
      simp only [PiLp.sub_apply, rayPoint_zero, rayPoint_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero] at hi
      have h6 : stepRadius m < |X σ * σ| ∨ stepRadius m < |X σ - 1 / 2| := by
        rcases lt_or_ge (X σ) (2 / 5) with hc | hc
        · exact .inr (by rw [abs_of_neg (by linarith)]; linarith)
        · refine .inl ?_
          rw [abs_mul, abs_of_pos (by linarith : 0 < X σ)]
          nlinarith
      rcases h6 with h6 | h6 <;> nlinarith [sq_abs (X σ * σ), sq_abs (X σ - 1 / 2),
        sq_nonneg (X σ * σ), sq_nonneg (X σ - 1 / 2)]
    · exact (lt_norm_sub_stepCentre (by rw [rayPoint_zero]; linarith) hi0).ne' hn

include hg hX in
/-- The ends of the rays are in the closed disc, outside the disc of radius a quarter. -/
theorem polarEnd_bounds (p : Plane) : 1 / 4 < polarEnd m X p ∧ polarEnd m X p ≤ 1 := by
  unfold polarEnd
  split_ifs with h
  · have hσ : |p 1 / p 0| ≤ 5 * stepRadius m := by
      rw [abs_div, abs_of_pos h.1, div_le_iff₀ h.1]
      exact h.2.le
    obtain ⟨hx1, -, hx0, -, -⟩ := hX _ hσ
    refine ⟨lt_of_lt_of_le hx1 (le_mul_of_one_le_right (by linarith)
      (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _)))), ?_⟩
    have h1 := ((isRound_step m).roundFun_nonpos_iff.1 ((hg.le _).trans hx0.le)).1
    have h2 := pow_le_one₀ (n := 2) (norm_nonneg _) h1
    rw [plane_norm_sq, rayPoint_zero, rayPoint_one] at h2
    rw [← Real.sqrt_sq (by linarith : 0 ≤ X (p 1 / p 0)), ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_le_one]
    linarith
  · norm_num

include hg hXs hX in
/-- The distance to the end of the ray is smooth off the origin. -/
theorem contDiffAt_polarEnd {p : Plane} (hp : p ≠ 0) : ContDiffAt ℝ ∞ (polarEnd m X) p := by
  have hr := stepRadius_pos m
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  by_cases h : 0 < p 0 ∧ |p 1| < 5 * stepRadius m * p 0
  · have hσ : p 1 / p 0 ∈ Ioo (-(5 * stepRadius m)) (5 * stepRadius m) := by
      refine abs_lt.1 ?_
      rw [abs_div, abs_of_pos h.1, div_lt_iff₀ h.1]
      exact h.2
    have hq : ContDiffAt ℝ ∞ (fun q : Plane => q 1 / q 0) p :=
      (hc 1).contDiffAt.div (hc 0).contDiffAt h.1.ne'
    have hformula : ContDiffAt ℝ ∞ (fun q : Plane => X (q 1 / q 0) *
        Real.sqrt (1 + (q 1 / q 0) ^ 2)) p :=
      (((hXs.contDiffAt (Ioo_mem_nhds hσ.1 hσ.2))).comp p hq).mul
        ((contDiffAt_const.add (hq.pow 2)).sqrt (by positivity))
    refine hformula.congr_of_eventuallyEq ?_
    filter_upwards [(hc 0).continuous.continuousAt.eventually_const_lt h.1,
      (hc 1).continuous.abs.continuousAt.eventually_lt
        (continuous_const.mul (hc 0).continuous).continuousAt h.2] with q h1 h2
    rw [polarEnd, if_pos ⟨h1, h2⟩]
  · have hout : p 0 < 0 ∨ 4 * stepRadius m * p 0 < |p 1| := by
      rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
      · exact .inl h0
      · refine .inr ?_
        rw [h0, mul_zero, abs_pos]
        intro h1
        apply hp
        ext i
        fin_cases i <;> simp [h0, h1]
      · have h1 : 5 * stepRadius m * p 0 ≤ |p 1| := not_lt.1 fun h1 => h ⟨h0, h1⟩
        exact .inr (by nlinarith)
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q in 𝓝 p, q 0 < 0 ∨ 4 * stepRadius m * q 0 < |q 1| := by
      rcases hout with h0 | h0
      · exact ((hc 0).continuous.continuousAt.eventually_lt_const h0).mono fun q hq => .inl hq
      · exact ((continuous_const.mul (hc 0).continuous).continuousAt.eventually_lt
          (hc 1).continuous.abs.continuousAt h0).mono fun q hq => .inr hq
    filter_upwards [hev] with q hq
    unfold polarEnd
    split_ifs with h2
    · have h3 : 4 * stepRadius m < |q 1 / q 0| := by
        rw [abs_div, abs_of_pos h2.1, lt_div_iff₀ h2.1]
        exact hq.resolve_left (by linarith [h2.1])
      exact rayEnd_mul_sqrt_eq_one hg hX h3 (by
        rw [abs_div, abs_of_pos h2.1, div_le_iff₀ h2.1]
        exact h2.2.le)
    · rfl

/-- The distance to the end of the ray is constant along the rays. -/
theorem polarEnd_smul {t : ℝ} (ht : 0 < t) (p : Plane) :
    polarEnd m X (t • p) = polarEnd m X p := by
  have e : 0 < t * p 0 ∧ |t * p 1| < 5 * stepRadius m * (t * p 0) ↔
      0 < p 0 ∧ |p 1| < 5 * stepRadius m * p 0 := by
    rw [mul_pos_iff_of_pos_left ht, abs_mul, abs_of_pos ht, mul_left_comm,
      mul_lt_mul_iff_right₀ ht]
  simp only [polarEnd, PiLp.smul_apply, smul_eq_mul, e, mul_div_mul_left _ _ ht.ne']

include hg in
/-- **The cut domain is the disc with one hole fewer.** -/
theorem IsCut.exists_straighten :
    ∃ φ : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane, ∀ p, g p ≤ 0 ↔
      roundFun (fun i : Fin m => stepCentre m i.succ) (stepRadius m) (φ p) ≤ 0 := by
  obtain ⟨X, hXs, hX⟩ := hg.exists_rayEnd
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have hbd := polarEnd_bounds hg hX
  let s : ℝ → ℝ := fun t => Real.smoothTransition ((t - 1 / 5) / (1 / 25))
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hs0 : ∀ t, t ≤ 1 / 5 → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have hs1 : ∀ t, 1 / 4 ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  let μ : Plane → ℝ := fun p => 1 + s ‖p‖ * ((polarEnd m X p)⁻¹ - 1)
  have hc : ∀ p, 0 ≤ (polarEnd m X p)⁻¹ - 1 := fun p =>
    sub_nonneg.2 (one_le_inv_iff₀.2 ⟨by linarith [(hbd p).1], (hbd p).2⟩)
  have hμ1 : ∀ p, 1 ≤ μ p := fun p =>
    le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (hc p))
  have hμs : ContDiff ℝ ∞ μ := contDiff_iff_contDiffAt.2 fun p => by
    rcases eq_or_ne p 0 with rfl | hp
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : Plane) (by norm_num : (0 : ℝ) < 1 / 5)] with q hq
      simp [μ, hs0 ‖q‖ (mem_ball_zero_iff.1 hq).le]
    · exact contDiffAt_const.add ((hs.contDiffAt.comp p (contDiffAt_norm ℝ hp)).mul
        (((contDiffAt_polarEnd hg hXs hX hp).inv (by linarith [(hbd p).1])).sub contDiffAt_const))
  have hμd : ∀ p, 0 ≤ fderiv ℝ μ p p := fun p => by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have hl : HasDerivAt (fun t : ℝ => t * ‖p‖) (1 * ‖p‖) 1 := (hasDerivAt_id 1).mul_const _
    have h2 : HasDerivAt (fun t : ℝ => 1 + s (t * ‖p‖) * ((polarEnd m X p)⁻¹ - 1))
        (deriv s (1 * ‖p‖) * (1 * ‖p‖) * ((polarEnd m X p)⁻¹ - 1)) 1 :=
      (((hs.differentiable (by simp) _).hasDerivAt.comp 1 hl).mul_const _).const_add 1
    have he : (fun t : ℝ => μ (t • p)) =ᶠ[𝓝 1]
        fun t => 1 + s (t * ‖p‖) * ((polarEnd m X p)⁻¹ - 1) := by
      filter_upwards [lt_mem_nhds one_pos] with t ht
      simp only [μ, polarEnd_smul ht, norm_smul, Real.norm_of_nonneg ht.le]
    rw [(hasDerivAt_smul_line (hμs.differentiable (by simp) p)).unique
      (h2.congr_of_eventuallyEq he)]
    refine mul_nonneg (mul_nonneg ?_ (by positivity)) (hc p)
    have hmono : Monotone s := fun a b hab => Real.smoothTransition.monotone (by gcongr)
    exact hmono.deriv_nonneg
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_radial hμs hμ1 hμd
  refine ⟨φ, fun p => ?_⟩
  have hR' : IsRound (fun i : Fin m => stepCentre m i.succ) (stepRadius m) :=
    ⟨hr, fun i => (isRound_step m).norm_add_lt _, fun i j hij =>
      (isRound_step m).two_mul_lt _ _ fun h => hij (Fin.succ_injective _ h)⟩
  rw [hR'.roundFun_nonpos_iff]
  -- the outer end
  have hA : g p ≤ 0 ↔ ‖p‖ ≤ polarEnd m X p ∧
      ∀ i : Fin m, stepRadius m ≤ ‖p - stepCentre m i.succ‖ := by
    by_cases h : 0 < p 0 ∧ |p 1| < 5 * stepRadius m * p 0
    · have hσ : |p 1 / p 0| ≤ 5 * stepRadius m := by
        rw [abs_div, abs_of_pos h.1, div_le_iff₀ h.1]
        exact h.2.le
      obtain ⟨hx1, -, hx0, hlt, hgt⟩ := hX _ hσ
      have hn : ‖p‖ = p 0 * Real.sqrt (1 + (p 1 / p 0) ^ 2) := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg h.1.le (Real.sqrt_nonneg _)), mul_pow,
          Real.sq_sqrt (by positivity), plane_norm_sq]
        have hne := h.1.ne'
        field_simp
      rw [polarEnd, if_pos h, hn,
        mul_le_mul_iff_left₀ (Real.sqrt_pos.2 (by positivity))]
      rcases lt_or_ge (p 0) (1 / 4) with hp4 | hp4
      · rw [hg.eq_of p (.inl (by linarith)), stepFun, (isRound_step m).roundFun_nonpos_iff]
        constructor
        · exact fun h' => ⟨by linarith, fun i => h'.2 _⟩
        · rintro ⟨-, h'⟩
          refine ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 ?_, fun i => ?_⟩
          · rw [plane_norm_sq]
            have h2 : |p 1| ≤ 1 / 4 := by nlinarith
            nlinarith [abs_le.1 h2]
          · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
              rw [plane_norm_sq, stepCentre_zero]
              simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
              nlinarith [sq_nonneg (p 1 - 0)]
            · exact h' j
      · have e : g p ≤ 0 ↔ p 0 ≤ X (p 1 / p 0) := by
          conv_lhs => rw [← rayPoint_eta h.1.ne']
          constructor
          · exact fun h' => not_lt.1 fun h'' => h'.not_gt (hgt _ h'')
          · exact fun h' => h'.lt_or_eq.elim (fun h'' => (hlt _ hp4 h'').le)
              (fun h'' => (h''.symm ▸ hx0).le)
        rw [e]
        exact ⟨fun h' => ⟨h', fun i => (lt_norm_sub_stepCentre hp4 (Fin.succ_ne_zero i)).le⟩,
          And.left⟩
    · have hcase : p 0 ≤ 0 ∨ 5 * stepRadius m * p 0 ≤ |p 1| := by
        by_contra h'
        push Not at h'
        exact h ⟨h'.1, h'.2⟩
      rw [hg.eq_of p, polarEnd, if_neg h, stepFun, (isRound_step m).roundFun_nonpos_iff]
      · refine and_congr_right fun _ => ⟨fun h' i => h' _, fun h' i => ?_⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
          rw [plane_norm_sq, stepCentre_zero]
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
          rcases hcase with h0 | h0
          · nlinarith [sq_nonneg (p 1)]
          · rcases le_or_gt (p 0) (2 / 5) with h1 | h1
            · nlinarith [sq_nonneg (p 1)]
            · have h2 : stepRadius m ≤ |p 1| := by nlinarith
              nlinarith [sq_abs (p 1), sq_nonneg (p 0 - 1 / 2)]
        · exact h' j
      · rcases hcase with h0 | h0
        · exact .inl (by linarith)
        · by_cases h1 : 0 ≤ p 0
          · exact .inr (by nlinarith)
          · exact .inl (by linarith)
  have hB : ‖φ p‖ ≤ 1 ↔ ‖p‖ ≤ polarEnd m X p := by
    have hρ := hbd p
    rw [hφ, norm_smul, Real.norm_of_nonneg (by linarith [hμ1 p])]
    rcases lt_or_ge ‖p‖ (1 / 4) with h | h
    · refine iff_of_true ?_ (by linarith)
      have h2 : μ p ≤ (polarEnd m X p)⁻¹ := by
        have := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one
          ((‖p‖ - 1 / 5) / (1 / 25))) (hc p)
        simp only [μ, s]
        linarith
      calc μ p * ‖p‖ ≤ (polarEnd m X p)⁻¹ * polarEnd m X p :=
            mul_le_mul h2 (by linarith) (norm_nonneg _) (inv_nonneg.2 (by linarith))
        _ = 1 := inv_mul_cancel₀ (by linarith)
    · simp only [μ, hs1 _ h, one_mul, add_sub_cancel]
      rw [inv_mul_le_one₀ (by linarith)]
  have hC : ∀ i : Fin m, stepRadius m ≤ ‖φ p - stepCentre m i.succ‖ ↔
      stepRadius m ≤ ‖p - stepCentre m i.succ‖ := fun i => by
    by_cases h : s ‖p‖ = 0 ∨ polarEnd m X p = 1
    · rw [hφ, show μ p = 1 by rcases h with h | h <;> simp [μ, h], one_smul]
    · push Not at h
      have h0 : 0 < p 0 ∧ |p 1| < 5 * stepRadius m * p 0 := by
        by_contra h0
        exact h.2 (if_neg h0)
      have hn : 1 / 5 < ‖p‖ := not_le.1 fun h1 => h.1 (hs0 _ h1)
      have h19 : 19 / 100 ≤ p 0 := by
        by_contra h19
        have h2 := pow_lt_pow_left₀ hn (by norm_num) two_ne_zero
        rw [plane_norm_sq] at h2
        have h3 : |p 1| ≤ 1 / 1000 := by nlinarith [h0.1, h0.2]
        nlinarith [abs_le.1 h3, not_le.1 h19, h0.1]
      have far : ∀ q : Plane, 19 / 100 ≤ q 0 →
          stepRadius m ≤ ‖q - stepCentre m i.succ‖ := fun q hq => by
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        rw [plane_norm_sq]
        simp only [PiLp.sub_apply]
        nlinarith [(stepCentre_bound (Fin.succ_ne_zero i)).1,
          sq_nonneg (p 1), sq_nonneg (q 1 - stepCentre m i.succ 1)]
      refine iff_of_true (far _ ?_) (far _ h19)
      rw [hφ, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hμ1 p]
  rw [hA, hB]
  exact and_congr_right fun _ => forall_congr' fun i => (hC i).symm

include hg in
/-- **The body of the cut domain is the body of the disc with one hole fewer.** -/
theorem IsCut.exists_ambient {c : Fin m → Plane} {r : ℝ} (hc : IsRound c r) :
    ∃ A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient,
      ∀ q, ∃ u : ℝ, 0 < u ∧ spinFun (roundFun c r) (A q) = u * spinFun g q := by
  have hR' : IsRound (fun i : Fin m => stepCentre m i.succ) (stepRadius m) :=
    ⟨stepRadius_pos m, fun i => (isRound_step m).norm_add_lt _, fun i j hij =>
      (isRound_step m).two_mul_lt _ _ fun h => hij (Fin.succ_injective _ h)⟩
  obtain ⟨φ, hφ⟩ := hg.exists_straighten
  obtain ⟨A, hA, -⟩ := exists_lift hg.isDefining hR'.isDefining φ hφ
  obtain ⟨B, hB⟩ := hR'.exists_ambient hc
  refine ⟨A.trans B, fun q => ?_⟩
  obtain ⟨u, hu, hA'⟩ := hA q
  obtain ⟨v, hv, hB'⟩ := hB (A q)
  exact ⟨v * u, mul_pos hv hu, by rw [Diffeomorph.coe_trans, comp_apply, hB', hA', mul_assoc]⟩

end HandleCalculus

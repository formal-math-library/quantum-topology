/-
A surface of space which meets the unit ball in a disc is flat outside a slightly different ball.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.PushedBall
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.Straighten

/-!
# A ball outside which a surface is flat

The zeros of a function `k` meet the closed unit ball of space in a smooth disc and `k'` has the
same signs outside the ball.  In the coordinates of a diffeomorphism both functions have the sign of
the third coordinate on and just outside the unit sphere, and the unit ball meets the zeros of `k`
in the same disc.

## Main results

* `FloerNaturality.FlatBall.IsCutInDisc.exists_flat`.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Metric Module Function Filter

noncomputable section

namespace FloerNaturality.FlatBall

/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function without zeros on an interval has one sign there. -/
theorem sign_eq_of_forall_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Icc a b, f t ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have ha := h0 a (left_mem_Icc.2 hab)
  have hb := h0 b (right_mem_Icc.2 hab)
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · obtain ⟨t, ht, h⟩ := intermediate_value_Icc hab hf ⟨ha.le, hb.le⟩
    exact absurd h (h0 t ht)
  · obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hab hf ⟨hb.le, ha.le⟩
    exact absurd h (h0 t ht)
  · rw [sign_pos ha, sign_pos hb]

/-- A function which is not larger before a point than at it does not decrease there. -/
theorem nonneg_of_eventually_le {m : ℝ → ℝ} {m' a : ℝ} (hm : HasDerivAt m m' a)
    (hle : ∀ᶠ s in 𝓝[<] a, m s ≤ m a) : 0 ≤ m' := by
  have h1 : Tendsto (slope m a) (𝓝[<] a) (𝓝 m') :=
    (hasDerivAt_iff_tendsto_slope.1 hm).mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
  refine ge_of_tendsto h1 ?_
  filter_upwards [hle, self_mem_nhdsWithin] with s hs (hsa : s < a)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith)

namespace IsCutInDisc

variable {T : Set (EuclideanSpace ℝ (Fin 3))} {k k' : EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ}
  {d : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The two functions have the same sign outside the pushed ball. -/
theorem sign_eq_of_pushed (h : IsCutInDisc T k k' r d)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦd : ∀ z, ‖z‖ ≤ 1 → ‖Φ (d z)‖ ≤ 1)
    (hΦ' : ∀ y, ‖y‖ ≤ 1 → k' y = 0 → ‖Φ y‖ ≤ 1)
    (hray : ∀ y, 1 ≤ ‖Φ y‖ → y ≠ 0 ∧ ∀ t : ℝ, 1 < t → 1 < ‖Φ (t • y)‖)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : 1 ≤ ‖Φ y‖) (hy1 : ‖y‖ ≤ 1)
    (hk : k y ≠ 0) (hk' : k' y ≠ 0) : SignType.sign (k y) = SignType.sign (k' y) := by
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 (hray y hy).1
  have h1 : 1 ≤ ‖y‖⁻¹ := one_le_inv₀ hyp |>.2 hy1
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖t • y‖ = t * ‖y‖ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht]
  have hin : ∀ t ∈ Icc 1 ‖y‖⁻¹, ‖t • y‖ ≤ 1 := fun t ht => by
    rw [hnorm t (by linarith [ht.1])]
    calc t * ‖y‖ ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 hyp.le
      _ = 1 := inv_mul_cancel₀ hyp.ne'
  have hTin : ∀ t ∈ Icc 1 ‖y‖⁻¹, t • y ∈ T := fun t ht =>
    h.closedBall_subset (mem_closedBall_zero_iff.2 (hin t ht))
  have key : ∀ f : E3 → ℝ, ContDiffOn ℝ ∞ f T → f y ≠ 0 →
      (∀ v, ‖v‖ ≤ 1 → f v = 0 → ‖Φ v‖ ≤ 1) →
      SignType.sign (f y) = SignType.sign (f (‖y‖⁻¹ • y)) ∧ f (‖y‖⁻¹ • y) ≠ 0 := by
    intro f hf hfy hf0
    have h2 : ∀ t ∈ Icc 1 ‖y‖⁻¹, f (t • y) ≠ 0 := fun t ht h3 => by
      rcases ht.1.eq_or_lt with rfl | ht1
      · rw [one_smul] at h3
        exact hfy h3
      · exact (hf0 _ (hin t ht) h3).not_gt ((hray y hy).2 t ht1)
    have h3 := sign_eq_of_forall_ne_zero h1
      (hf.continuousOn.comp (f := fun t : ℝ => t • y) (by fun_prop) hTin) h2
    simp only [comp_apply, one_smul] at h3
    exact ⟨h3, h2 _ (right_mem_Icc.2 h1)⟩
  obtain ⟨e1, h2⟩ := key k h.contDiffOn_left hk fun v hv h0 => by
    obtain ⟨z, hz, rfl⟩ : v ∈ d '' closedBall 0 1 :=
      h.inter_eq ▸ ⟨mem_closedBall_zero_iff.2 hv, h0⟩
    exact hΦd z (mem_closedBall_zero_iff.1 hz)
  obtain ⟨e2, h3⟩ := key k' h.contDiffOn_right hk' hΦ'
  rw [e1, e2]
  -- the point of the sphere is a limit of points outside
  set x := ‖y‖⁻¹ • y
  have hx : ‖x‖ = 1 := by
    rw [hnorm _ (by positivity), inv_mul_cancel₀ hyp.ne']
  have hxT : T ∈ 𝓝 x := h.isOpen.mem_nhds (hTin _ (right_mem_Icc.2 h1))
  have hm : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    have h : ContinuousAt (fun t : ℝ => t • x) 1 := by fun_prop
    rw [ContinuousAt, one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hs : ∀ f : E3 → ℝ, ContDiffOn ℝ ∞ f T → f x ≠ 0 →
      ∀ᶠ t : ℝ in 𝓝[>] 1, SignType.sign (f (t • x)) = SignType.sign (f x) := fun f hf hfx => by
    have hc : Tendsto (fun t : ℝ => SignType.sign (f (t • x))) (𝓝[>] 1) (𝓝 (SignType.sign (f x))) :=
      (continuousAt_sign_of_ne_zero hfx).tendsto.comp
        ((hf.continuousOn.continuousAt hxT).tendsto.comp hm)
    exact hc.eventually_mem ((isOpen_discrete {SignType.sign (f x)}).mem_nhds rfl)
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ((hs k h.contDiffOn_left h2).and
    ((hs k' h.contDiffOn_right h3).and ((hm.eventually hxT).and self_mem_nhdsWithin))).exists
  rw [← ht1, ← ht2]
  refine h.sign_eq _ ht3 ?_
  have ht5 : (1 : ℝ) < t := ht4
  rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith)]
  exact ht5

/-- **A ball outside which the surface is flat.** -/
theorem exists_flat (h : IsCutInDisc T k k' r d) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsOpen O) (hBO : closedBall 0 1 ⊆ O) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), 1 < ρ ∧
      (∀ y, ‖G y‖ ≤ ρ → y ∈ O ∩ T) ∧
      (∀ y, 1 ≤ ‖G y‖ → ‖G y‖ ≤ ρ → SignType.sign (k y) = SignType.sign (G y 2) ∧
        SignType.sign (k' y) = SignType.sign (G y 2)) ∧
      (∀ y ∈ T, 1 < ‖G y‖ → SignType.sign (k y) = SignType.sign (k' y)) ∧
      (∀ y, ‖G y‖ ≤ 1 ∧ k y = 0 ↔ y ∈ d '' closedBall 0 1) ∧
      ∀ z, ‖z‖ ≤ 1 → (‖G (d z)‖ = 1 ↔ ‖z‖ = 1) := by
  obtain ⟨Φ, R, c, hR, hc, hΦO, hΦd, hΦ1, hΦk, hΦk', hray⟩ := h.exists_pushed hO hBO
  have hΦd' : ∀ z, ‖z‖ ≤ 1 → ‖Φ (d z)‖ ≤ 1 := fun z hz =>
    (hΦd z hz).trans (by have := mul_nonneg hc.le (sub_nonneg.2 hz); linarith)
  have hrim : ∀ z, ‖z‖ ≤ 1 → (1 ≤ ‖Φ (d z)‖ ↔ ‖z‖ = 1) := fun z hz => by
    refine ⟨fun h1 => ?_, fun h1 => (hΦ1 z h1).ge⟩
    by_contra h2
    have h3 := mul_pos hc (sub_pos.2 (lt_of_le_of_ne hz h2))
    linarith [hΦd z hz]
  -- zeros of the first function
  have hzero : ∀ y ∈ T, k y = 0 → ‖Φ y‖ ≤ 1 → ∃ z, ‖z‖ ≤ 1 ∧ d z = y := fun y hyT hy hΦy => by
    have h1 : ‖y‖ ≤ 1 := not_lt.1 fun h1 => (hΦk y hyT h1 hy).not_ge hΦy
    obtain ⟨z, hz, hzy⟩ : y ∈ d '' closedBall 0 1 :=
      h.inter_eq ▸ ⟨mem_closedBall_zero_iff.2 h1, hy⟩
    exact ⟨z, mem_closedBall_zero_iff.1 hz, hzy⟩
  -- a function on the whole space
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCT, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (A := Φ.symm '' closedBall 0 R) ((isCompact_closedBall 0 R).image Φ.symm.continuous) h.isOpen
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hΦO _ (by rw [Φ.apply_symm_apply]; exact mem_closedBall_zero_iff.1 hx)).2)
  set κ₀ : E3 → ℝ := fun y => χ y * k y
  have hκ₀v : ∀ y, κ₀ y = χ y * k y := fun _ => rfl
  have hκ₀ : ContDiff ℝ ∞ κ₀ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ T
    · exact hχ.contDiffAt.mul (h.contDiffOn_left.contDiffAt (h.isOpen.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h' => hy (hCT h')] with x hx
      rw [hκ₀v, hχ0 x hx, zero_mul]
  have hκk : ∀ y, ‖Φ y‖ ≤ R → κ₀ =ᶠ[𝓝 y] k := fun y hy => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 y
      ⟨Φ y, mem_closedBall_zero_iff.2 hy, Φ.symm_apply_apply y⟩] with x hx
    rw [hκ₀v, hx, one_mul]
  have hκd : ∀ z ∈ ball (0 : ℂ) r, κ₀ (d z) = 0 := fun z hz => by
    rw [hκ₀v, h.map_eq_zero z hz, mul_zero]
  set κ : E3 → ℝ := κ₀ ∘ Φ.symm with hκdef
  have hκΦ : ∀ y, κ (Φ y) = κ₀ y := fun y => by rw [hκdef, comp_apply, Φ.symm_apply_apply]
  have hκ : ContDiff ℝ ∞ κ := hκ₀.comp Φ.symm.contDiff
  have hκ0 : ∀ x, ‖x‖ = 1 → κ x = 0 → ∃ z, ‖z‖ = 1 ∧ Φ (d z) = x := fun x hx hκx => by
    have hyR : ‖Φ (Φ.symm x)‖ ≤ R := by rw [Φ.apply_symm_apply, hx]; exact hR.le
    obtain ⟨z, hz, hzy⟩ := hzero (Φ.symm x) (hΦO _ hyR).2
      ((hκk _ hyR).eq_of_nhds.symm.trans hκx) (by rw [Φ.apply_symm_apply, hx])
    have hzx : Φ (d z) = x := by rw [hzy, Φ.apply_symm_apply]
    exact ⟨z, (hrim z hz).1 (by rw [hzx, hx]), hzx⟩
  have hreg : ∀ x, ‖x‖ = 1 → κ x = 0 → ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ κ x v ≠ 0 := by
    intro x hx hκx
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, rfl⟩ := hκ0 x hx hκx
    have hzr : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (hz ▸ h.one_lt)
    have hproj : ∀ v, fderiv ℝ κ (Φ (d z)) v =
        ⟪Φ (d z), v⟫ * fderiv ℝ κ (Φ (d z)) (Φ (d z)) := fun v => by
      have h1 := hcon (v - ⟪Φ (d z), v⟫ • Φ (d z)) (by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
        ring)
      rw [map_sub, map_smul, smul_eq_mul] at h1
      linarith
    have hyR : ‖Φ (d z)‖ ≤ R := hx.trans_le hR.le
    have hLx : fderiv ℝ κ (Φ (d z)) (Φ (d z)) ≠ 0 := fun h0 => by
      have hL0 : fderiv ℝ κ (Φ (d z)) = 0 := ContinuousLinearMap.ext fun v => by
        rw [hproj, h0, mul_zero]
        rfl
      refine h.regular_left _ (h.mapsTo hzr) (h.map_eq_zero z hzr) ?_
      have e : k =ᶠ[𝓝 (d z)] κ ∘ Φ :=
        (hκk _ hyR).symm.trans (Eventually.of_forall fun u => (hκΦ u).symm)
      rw [e.fderiv_eq, fderiv_comp _ (hκ.differentiable (by simp) _)
        (Φ.contDiff.differentiable (by simp) _), hL0]
      exact ContinuousLinearMap.zero_comp _
    -- the disc crosses the sphere with positive speed
    set D : ℝ → E3 := fun s => Φ (d ((s : ℂ) * z))
    have hD1 : D 1 = Φ (d z) := by simp [D]
    have hsz : ∀ᶠ s : ℝ in 𝓝 1, (s : ℂ) * z ∈ ball (0 : ℂ) r := by
      have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * z) 1 := by fun_prop
      exact hc.eventually_mem (isOpen_ball.mem_nhds (by simpa using hzr))
    have hDd : HasDerivAt D (deriv D 1) 1 := by
      refine DifferentiableAt.hasDerivAt ?_
      refine (Φ.contDiff.differentiable (by simp) _).comp (1 : ℝ) (DifferentiableAt.comp (g := d) _
        ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hsz.self_of_nhds)).differentiableAt
          (by simp)) ?_)
      exact (Complex.ofRealCLM.differentiableAt).mul_const z
    have h2 : fderiv ℝ κ (Φ (d z)) (deriv D 1) = 0 := by
      have h3 : HasDerivAt (κ ∘ D) (fderiv ℝ κ (D 1) (deriv D 1)) 1 :=
        (hκ.differentiable (by simp) (D 1)).hasFDerivAt.comp_hasDerivAt 1 hDd
      have h4 : κ ∘ D =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [hsz] with s hs using (hκΦ _).trans (hκd _ hs)
      rw [← hD1, ← h3.deriv, h4.deriv_eq, deriv_const]
    rw [hproj, mul_eq_zero, or_iff_left hLx, ← hD1] at h2
    have h5 : HasDerivAt (fun s => ‖D s‖ ^ 2 - (1 - c * (1 - s)) ^ 2)
        (2 * ⟪D 1, deriv D 1⟫ - 2 * c) 1 := by
      have h6 : HasDerivAt (fun s : ℝ => (1 - c * (1 - s)) ^ 2) (2 * c) 1 := by
        have h7 : HasDerivAt (fun s : ℝ => 1 - c * (1 - s)) c 1 := by
          simpa using (((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul c).const_sub 1
        simpa using h7.fun_pow 2
      exact hDd.norm_sq.sub h6
    have h8 := nonneg_of_eventually_le h5 (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with s
        (hs : s < 1) (hs0 : 0 < s)
      have hn : ‖(s : ℂ) * z‖ = s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hz, mul_one]
      have h9 := hΦd ((s : ℂ) * z) (hn.trans_le hs.le)
      rw [hn] at h9
      have h10 := pow_le_pow_left₀ (norm_nonneg _) h9 2
      rw [hD1, hx]
      simp only [D]
      linarith)
    rw [h2] at h8
    linarith
  -- the curve in the sphere
  obtain ⟨A, δ, hδ, hA, hAκ⟩ := exists_diffeomorph_sign hκ hreg
    (γ := fun ζ : Circle => Φ (d ζ))
    (Φ.continuous.comp (h.contDiffOn.continuousOn.comp_continuous continuous_subtype_val fun ζ =>
      mem_ball_zero_iff.2 (by rw [Circle.norm_coe]; exact h.one_lt)))
    (fun ζ ξ e => Circle.ext (h.injOn
      (mem_ball_zero_iff.2 (by rw [Circle.norm_coe]; exact h.one_lt))
      (mem_ball_zero_iff.2 (by rw [Circle.norm_coe]; exact h.one_lt)) (Φ.injective e)))
    fun x => by
      constructor
      · rintro ⟨hx, hκx⟩
        obtain ⟨z, hz, hzx⟩ := hκ0 x hx hκx
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, hzx⟩
      · rintro ⟨ζ, rfl⟩
        refine ⟨hΦ1 _ (Circle.norm_coe ζ), (hκΦ _).trans (hκd _ (mem_ball_zero_iff.2 ?_))⟩
        rw [Circle.norm_coe]
        exact h.one_lt
  have hG : ∀ y, ‖Φ.trans A.symm y‖ = ‖Φ y‖ := fun y => by
    have h1 := hA (A.symm (Φ y))
    rw [A.apply_symm_apply] at h1
    exact h1.symm
  have hsign : ∀ y, 1 ≤ ‖Φ y‖ → ‖Φ y‖ ≤ min (1 + δ) R →
      SignType.sign (k y) = SignType.sign (Φ.trans A.symm y 2) := fun y h1 h2 => by
    have h3 := hAκ (Φ.trans A.symm y) (by rwa [hG]) (by rw [hG]; exact h2.trans (min_le_left _ _))
    have h4 : A (Φ.trans A.symm y) = Φ y := A.apply_symm_apply _
    rwa [h4, hκΦ, (hκk y (h2.trans (min_le_right _ _))).eq_of_nhds] at h3
  have hsign' : ∀ y ∈ T, 1 ≤ ‖Φ y‖ → SignType.sign (k y) = SignType.sign (k' y) := by
    intro y hyT h1
    rcases lt_or_ge 1 ‖y‖ with h2 | h2
    · exact h.sign_eq y hyT h2
    by_cases h3 : y ∈ d '' sphere 0 1
    · obtain ⟨z, hz, rfl⟩ := h3
      rw [mem_sphere_zero_iff_norm] at hz
      rw [h.map_eq_zero z (mem_ball_zero_iff.2 (hz ▸ h.one_lt)),
        h.right_eq_zero hz.ge (hz ▸ h.one_lt)]
    · refine h.sign_eq_of_pushed hΦd' (fun v hv hv0 => ?_) hray h1 h2 (fun h4 => ?_) fun h5 =>
        (hΦk' y h2 h5 h3).not_ge h1
      · by_cases hvd : v ∈ d '' sphere 0 1
        · obtain ⟨z, hz, rfl⟩ := hvd
          exact (hΦ1 z (mem_sphere_zero_iff_norm.1 hz)).le
        · exact (hΦk' v hv hv0 hvd).le
      · obtain ⟨z, hz, rfl⟩ : y ∈ d '' closedBall 0 1 :=
          h.inter_eq ▸ ⟨mem_closedBall_zero_iff.2 h2, h4⟩
        exact h3 ⟨z, mem_sphere_zero_iff_norm.2 ((hrim z (mem_closedBall_zero_iff.1 hz)).1 h1), rfl⟩
  refine ⟨Φ.trans A.symm, min (1 + δ) R, lt_min (by linarith) hR, fun y hy => ?_,
    fun y h1 h2 => ?_, fun y hyT hy => ?_, fun y => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩, fun z hz => ?_⟩
  · rw [hG] at hy
    exact hΦO y (hy.trans (min_le_right _ _))
  · rw [hG] at h1 h2
    exact ⟨hsign y h1 h2, (hsign' y (hΦO y (h2.trans (min_le_right _ _))).2 h1).symm.trans
      (hsign y h1 h2)⟩
  · rw [hG] at hy
    exact hsign' y hyT hy.le
  · rw [hG] at h1
    obtain ⟨z, hz, hzy⟩ := hzero y (hΦO y (h1.trans hR.le)).2 h2 h1
    exact ⟨z, mem_closedBall_zero_iff.2 hz, hzy⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    rw [hG]
    exact ⟨hΦd' z hz, h.map_eq_zero z (mem_ball_zero_iff.2 (hz.trans_lt h.one_lt))⟩
  · rw [hG]
    exact ⟨fun e => (hrim z hz).1 e.ge, hΦ1 z⟩

end IsCutInDisc

end FloerNaturality.FlatBall

end

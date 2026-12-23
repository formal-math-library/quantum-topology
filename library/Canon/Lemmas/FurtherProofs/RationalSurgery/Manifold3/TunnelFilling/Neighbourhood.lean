/-
A solid torus with tunnels in an oriented three-manifold is a smooth handlebody.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold3.TunnelFilling.Comparison
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.TunnelFilling.ReferencePlane

/-!
# Neighbourhoods of knots with tunnels are handlebodies

The reference configuration with `t` tunnels is the standard handlebody of genus `t + 1` after a
change of the planar coordinates and a rescaling of the third one.  So the closed tube of any
knot with `t` tunnels in an oriented three-manifold is a smooth handlebody of genus `t + 1`.

## Main results

* `Manifold3.TunnelFilling.isSmoothHandlebody_refBody`: the reference configuration.
* `Manifold3.TunnelFilling.isSmoothHandlebody_union_tunnels`: the general case.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3.TunnelFilling

open _root_.Manifold3 _root_.Manifold3.TunnelFilling

variable {t : ℕ}

/-- The slope of the defining function in the last variable. -/
def heightSlope (t : ℕ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ (refFn t) q (0, 0, 1)

/-- The slope is smooth. -/
theorem contDiff_heightSlope (t : ℕ) : ContDiff ℝ ∞ (heightSlope t) :=
  ((contDiff_refFn t).fderiv_right (by simp)).clm_apply contDiff_const

/-- The slope is the derivative in the last variable. -/
theorem hasDerivAt_refFn_height (t : ℕ) (x y u : ℝ) :
    HasDerivAt (fun v => refFn t (x, y, v)) (heightSlope t (x, y, u)) u :=
  HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (x, y, v)) u
    ((contDiff_refFn t).differentiable (by simp) _).hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const u x)
      (HasDerivAt.prodMk (hasDerivAt_const u y) (hasDerivAt_id' u)))

/-- The mean slope of the defining function between `0` and the last variable. -/
def meanSlope (t : ℕ) (q : ℝ × ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, heightSlope t (q.1, q.2.1, s * q.2.2)

/-- The mean slope is smooth. -/
theorem contDiff_meanSlope (t : ℕ) : ContDiff ℝ ∞ (meanSlope t) :=
  contDiff_intervalIntegral_of_contDiff ((contDiff_heightSlope t).comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))))

/-- The defining function in terms of its values on the plane and the mean slope. -/
theorem refFn_eq_add_mul (t : ℕ) (x y u : ℝ) :
    refFn t (x, y, u) = refPlane t (x, y) + u * meanSlope t (x, y, u) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => refFn t (x, y, s * u))
      (heightSlope t (x, y, s * u) * u) s := fun s _ =>
    HasDerivAt.comp (h := fun s => s * u) s (hasDerivAt_refFn_height t x y (s * u))
      (hasDerivAt_mul_const u)
  have hc : Continuous fun s : ℝ => heightSlope t (x, y, s * u) * u :=
    ((contDiff_heightSlope t).continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.mul continuous_const)))).mul continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const, one_mul, zero_mul] at h
  simp only [meanSlope, refPlane]
  linarith

/-- Below a nonnegative value over the closed disc the slope is negative. -/
theorem heightSlope_neg {x y u : ℝ} (hu : 0 ≤ u) (h : x ^ 2 + y ^ 2 ≤ 1)
    (hf : 0 ≤ refFn t (x, y, u)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    heightSlope t (x, y, s * u) < 0 := by
  have hanti : AntitoneOn (fun v => refFn t (x, y, v)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun v _ => (hasDerivAt_refFn_height t x y v).continuousAt.continuousWithinAt)
      (fun v _ => (hasDerivAt_refFn_height t x y v).differentiableAt.differentiableWithinAt)
      fun v hv => deriv_refFn_nonpos (interior_subset hv) h
  have hsu : 0 ≤ s * u := mul_nonneg hs.1 hu
  have hle : refFn t (x, y, u) ≤ refFn t (x, y, s * u) :=
    hanti hsu hu (mul_le_of_le_one_left hu hs.2)
  rw [← (hasDerivAt_refFn_height t x y (s * u)).deriv]
  exact deriv_refFn_neg hsu h (hf.trans hle)

/-- High above the plane the defining function is negative. -/
theorem refFn_one_neg {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : refFn t (x, y, 1) < 0 := by
  have hh : heightSq t ≤ 1 := by
    have := pow_le_one₀ (n := 2) (margin_pos t).le (margin_le_one t)
    unfold heightSq
    linarith [pow_pos (margin_pos t) 2]
  have hsum : coverSum t x 1 = 0 := by
    by_contra hne
    linarith [(abs_le_of_coverSum_ne_zero zero_le_one hne).2]
  have hT : torusFn t x (y ^ 2) < 1 := by
    unfold torusFn
    nlinarith [sq_nonneg (TunnelFilling.inner t), sq_nonneg x, sq_nonneg y]
  have hb := base_pos t x
  simp only [refFn, depth_eq zero_le_one, level, hsum, mul_zero, sub_zero,
    bendSq_one (one_lt_reach t)]
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero, sub_neg,
    div_lt_one (by linarith)]
  linarith

/-- **The reference configuration** with `t` tunnels is a smooth handlebody of genus `t + 1`. -/
theorem isSmoothHandlebody_refBody (t : ℕ) : IsSmoothHandlebody (t + 1) (refBody t) := by
  obtain ⟨O, g, k, hO, hdisc, hg, hgy, hginj, hk, hkpos, hke, hsurj⟩ := exists_planar_change t
  set π : E3 → ℝ × ℝ := fun q => (q 0, q 1)
  have hcc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hπ : ContDiff ℝ ∞ π := (hcc 0).prodMk (hcc 1)
  set Ω : Set E3 := {q | π q ∈ O ∧
    ∀ s ∈ Icc (0 : ℝ) 1, heightSlope t (q 0, q 1, s * q 2 ^ 2) < 0}
  have hΩ : IsOpen Ω := by
    refine (hO.preimage hπ.continuous).inter (isOpen_iff_eventually.2 fun q hq => ?_)
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : E3 × ℝ => heightSlope t (z.1 0, z.1 1, z.2 * z.1 2 ^ 2) :=
      (contDiff_heightSlope t).continuous.comp (((hcc 0).continuous.comp continuous_fst).prodMk
        (((hcc 1).continuous.comp continuous_fst).prodMk
          (continuous_snd.mul (((hcc 2).continuous.comp continuous_fst).pow 2))))
    exact hc.continuousAt.eventually (eventually_lt_nhds (hq s hs))
  set ms : E3 → ℝ := fun q => meanSlope t (q 0, q 1, q 2 ^ 2)
  have hms : ∀ q ∈ Ω, 0 < -(ms q) / k (π q) := fun q hq => by
    refine div_pos ?_ (hkpos _ hq.1)
    simp only [ms, meanSlope, ← intervalIntegral.integral_neg]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) zero_lt_one
    · exact ((contDiff_heightSlope t).continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk (continuous_id.mul continuous_const)))).neg.intervalIntegrable _ _
    · exact neg_pos.2 (hq.2 s (Ioo_subset_Icc_self hs))
  set F : E3 → ℝ := fun q => q 2 * √(-(ms q) / k (π q))
  have hF2 : ∀ q ∈ Ω, F q ^ 2 =
      (refPlane t (π q) - refFn t (q 0, q 1, q 2 ^ 2)) / k (π q) := fun q hq => by
    simp only [F, mul_pow, Real.sq_sqrt (hms q hq).le, refFn_eq_add_mul, ms, π]
    ring
  set Ψ : E3 → E3 := fun q => !₂[q 0, g (π q), F q]
  have hFs : ∀ q ∈ Ω, ContDiffAt ℝ ∞ F q := fun q hq =>
    (hcc 2).contDiffAt.mul (((((contDiff_meanSlope t).comp
      ((hcc 0).prodMk ((hcc 1).prodMk ((hcc 2).pow 2)))).contDiffAt.neg).div
        ((hk.contDiffAt (hO.mem_nhds hq.1)).comp q hπ.contDiffAt)
        (hkpos _ hq.1).ne').sqrt (hms q hq).ne')
  have hgs : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (fun q => g (π q)) q := fun q hq =>
    (hg.contDiffAt (hO.mem_nhds hq.1)).comp q hπ.contDiffAt
  have hΨs : ∀ q ∈ Ω, ContDiffAt ℝ ∞ Ψ q := fun q hq => by
    rw [contDiffAt_piLp]
    intro i
    fin_cases i <;> simp only [Ψ, Matrix.cons_val, Fin.reduceFinMk]
    exacts [(hcc 0).contDiffAt, hgs q hq, hFs q hq]
  have hinj : InjOn Ψ Ω := by
    intro a ha b hb hab
    have e0 := congrArg (· 0) hab
    have e1 := congrArg (· 1) hab
    have e2 := congrArg (· 2) hab
    simp only [Ψ, Matrix.cons_val] at e0 e1 e2
    have hπab : π a = π b := hginj ha.1 hb.1 (Prod.ext e0 e1)
    have h01 : a 1 = b 1 := congrArg Prod.snd hπab
    have hsq : refFn t (a 0, a 1, a 2 ^ 2) = refFn t (a 0, a 1, b 2 ^ 2) := by
      have h := congrArg (· ^ 2) e2
      simp only [hF2 a ha, hF2 b hb, hπab] at h
      rw [div_left_inj' (hkpos _ hb.1).ne', sub_right_inj] at h
      rw [h, e0, h01]
    have hmono : ∀ u : ℝ, 0 ≤ u → (∀ s ∈ Icc (0 : ℝ) 1, heightSlope t (a 0, a 1, s * u) < 0) →
        ∀ v ∈ Ico 0 u, refFn t (a 0, a 1, u) < refFn t (a 0, a 1, v) := by
      intro u hu hneg v hv
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 u)
        (fun w _ => (hasDerivAt_refFn_height t (a 0) (a 1) w).continuousAt.continuousWithinAt)
        (fun w hw => ?_) ⟨hv.1, hv.2.le⟩ ⟨hu, le_rfl⟩ hv.2
      rw [interior_Icc] at hw
      rw [(hasDerivAt_refFn_height t (a 0) (a 1) w).deriv]
      have hu0 : 0 < u := hw.1.trans hw.2
      have := hneg (w / u) ⟨div_nonneg hw.1.le hu0.le, (div_le_one hu0).2 hw.2.le⟩
      rwa [div_mul_cancel₀ _ hu0.ne'] at this
    have hz : a 2 ^ 2 = b 2 ^ 2 := by
      rcases lt_trichotomy (a 2 ^ 2) (b 2 ^ 2) with h | h | h
      · have hneg : ∀ s ∈ Icc (0 : ℝ) 1, heightSlope t (a 0, a 1, s * b 2 ^ 2) < 0 := by
          rw [e0, h01]
          exact hb.2
        exact absurd hsq (hmono _ (sq_nonneg _) hneg _ ⟨sq_nonneg _, h⟩).ne'
      · exact h
      · exact absurd hsq (hmono _ (sq_nonneg _) ha.2 _ ⟨sq_nonneg _, h⟩).ne
    have hr : -(ms a) / k (π a) = -(ms b) / k (π b) := by
      simp only [ms, hπab, e0, h01, hz]
    have hab2 : a 2 = b 2 := by
      simp only [F, hr] at e2
      exact mul_right_cancel₀ (Real.sqrt_pos.2 (hms b hb)).ne' e2
    ext i
    fin_cases i
    exacts [e0, h01, hab2]
  have hloc : ∀ q ∈ Ω, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ q := by
    intro q hq
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hΩ.mem_nhds hq] with p hp
      exact contMDiffAt_iff_contDiffAt.2 (hΨs p hp)
    rw [mfderiv_eq_fderiv]
    have hD := ((hΨs q hq).differentiableAt (by simp)).hasFDerivAt
    have hpr : ∀ (i : Fin 3) (v : E3), fderiv ℝ Ψ q v i = fderiv ℝ (fun p => Ψ p i) q v :=
      fun i v => (DFunLike.congr_fun
        (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hD).fderiv) v).symm
    have hinjd : Injective (fderiv ℝ Ψ q) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h0 := hpr 0 v
      have h1 := hpr 1 v
      have h2 := hpr 2 v
      simp only [hv, PiLp.zero_apply, Ψ, Matrix.cons_val] at h0 h1 h2
      have hv0 : v 0 = 0 := by
        rw [h0]
        exact (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          (x := q)).fderiv v).symm
      have hgd : HasFDerivAt (fun p => g (π p)) ((fderiv ℝ g (π q)).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) q :=
        ((hg.contDiffAt (hO.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt.comp q
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.prodMk
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt)
      have hv1 : v 1 = 0 := by
        rw [hgd.fderiv] at h1
        have h : fderiv ℝ g (π q) (v 0, v 1) = 0 := h1.symm
        rw [hv0, show ((0 : ℝ), v 1) = v 1 • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul,
          mul_eq_zero] at h
        exact h.resolve_right (hgy _ hq.1).ne'
      set e : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      have hve : v = v 2 • e := by
        ext i
        fin_cases i <;> simp [e, hv0, hv1]
      set γ : ℝ → E3 := fun r => q + r • e
      have hγ : ∀ r, γ r 0 = q 0 ∧ γ r 1 = q 1 ∧ γ r 2 = q 2 + r := fun r => by simp [γ, e]
      have hγd : HasDerivAt γ e 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
      have hγ0 : γ 0 = q := by simp [γ]
      have hline : HasDerivAt (fun r => F (γ r)) (fderiv ℝ F q e) 0 := by
        have hd : DifferentiableAt ℝ F (γ 0) := by
          rw [hγ0]
          exact (hFs q hq).differentiableAt (by simp)
        have h := hd.hasFDerivAt.comp_hasDerivAt 0 hγd
        rw [hγ0] at h
        exact h
      have hne : fderiv ℝ F q e ≠ 0 := by
        intro hzero
        rw [hzero] at hline
        by_cases hz : q 2 = 0
        · have hR : ContinuousAt (fun r => √(-(ms (γ r)) / k (π (γ r)))) 0 := by
            have hc : ContinuousAt (fun p => √(-(ms p) / k (π p))) (γ 0) := by
              rw [hγ0]
              exact (((((contDiff_meanSlope t).continuous.comp ((hcc 0).continuous.prodMk
                ((hcc 1).continuous.prodMk ((hcc 2).continuous.pow 2)))).continuousAt).neg).div₀
                  ((hk.continuousOn.continuousAt (hO.mem_nhds hq.1)).comp
                    hπ.continuous.continuousAt)
                  (hkpos _ hq.1).ne').sqrt
            exact hc.comp hγd.continuousAt
          have hmul : HasDerivAt (fun r : ℝ => r * √(-(ms (γ r)) / k (π (γ r))))
              √(-(ms q) / k (π q)) 0 := by
            rw [hasDerivAt_iff_tendsto_slope]
            have h := hR.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
            rw [hγ0] at h
            refine h.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with r hr
            rw [slope_def_field, sub_zero, zero_mul, sub_zero, mul_div_cancel_left₀ _ hr]
          have hFr : (fun r => F (γ r)) = fun r => r * √(-(ms (γ r)) / k (π (γ r))) := by
            funext r
            simp only [F, (hγ r).2.2, hz, zero_add]
          rw [hFr] at hline
          exact (Real.sqrt_pos.2 (hms q hq)).ne' (hmul.unique hline)
        · have hev : (fun r => F (γ r) ^ 2) =ᶠ[𝓝 0] fun r =>
              (refPlane t (π q) - refFn t (q 0, q 1, (q 2 + r) ^ 2)) / k (π q) := by
            have hc : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ Ω :=
              hγd.continuousAt.eventually_mem (by rw [hγ0]; exact hΩ.mem_nhds hq)
            filter_upwards [hc] with r hr
            rw [hF2 _ hr]
            simp only [π, (hγ r).1, (hγ r).2.1, (hγ r).2.2]
          have hsq : HasDerivAt (fun r : ℝ => (q 2 + r) ^ 2) (2 * q 2) 0 :=
            (((hasDerivAt_id' (0 : ℝ)).const_add (q 2)).fun_pow 2).congr_deriv (by simp)
          have hR : HasDerivAt (fun r =>
              (refPlane t (π q) - refFn t (q 0, q 1, (q 2 + r) ^ 2)) / k (π q))
              (-(heightSlope t (q 0, q 1, (q 2 + 0) ^ 2) * (2 * q 2)) / k (π q)) 0 :=
            (((hasDerivAt_refFn_height t (q 0) (q 1) _).comp 0 hsq).const_sub _).div_const _
          have hu := (hline.fun_pow 2).unique (hR.congr_of_eventuallyEq hev)
          have hneg := hq.2 1 (right_mem_Icc.2 zero_le_one)
          rw [one_mul] at hneg
          rw [add_zero, mul_zero, eq_comm, div_eq_zero_iff, or_iff_left (hkpos _ hq.1).ne',
            neg_eq_zero, mul_eq_zero] at hu
          rcases hu with hu | hu
          · exact hneg.ne hu
          · exact hz (by linarith)
      rw [hve, map_smul, smul_eq_mul, eq_comm, mul_eq_zero] at h2
      rw [hve, h2.resolve_right hne, zero_smul]
    exact ⟨hinjd, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ Ψ q : E3 →ₗ[ℝ] E3))).1 hinjd⟩
  have hmem : ∀ p, p ∈ smoothHandlebody (t + 1) ↔
      p 2 ^ 2 ≤ Surface.StandardModel.profile (t + 1) (p 0) (p 1) := fun p => Iff.rfl
  have hsub : refBody t ⊆ Ω := fun q hq =>
    ⟨hdisc hq.1, fun s hs => heightSlope_neg (sq_nonneg _) hq.1 hq.2 hs⟩
  have himg : Ψ '' refBody t = smoothHandlebody (t + 1) := by
    ext p
    rw [hmem]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hk0 := hkpos _ (hsub hq).1
      simp only [Ψ, Matrix.cons_val, hF2 q (hsub hq)]
      rw [div_le_iff₀ hk0, mul_comm, ← hke _ (hsub hq).1]
      exact sub_le_self _ hq.2
    · intro hp
      obtain ⟨y, hy, hgy'⟩ := hsurj (p 0) (p 1) ((sq_nonneg _).trans hp)
      have hplane := hke _ hy
      simp only [hgy'] at hplane
      have hk0 := hkpos _ hy
      have hle : p 2 ^ 2 * k (p 0, y) ≤ refPlane t (p 0, y) := by
        rw [hplane, mul_comm]
        exact mul_le_mul_of_nonneg_left hp hk0.le
      have hd : p 0 ^ 2 + y ^ 2 ≤ 1 := not_lt.1 fun h =>
        absurd (refPlane_neg (t := t) (p := (p 0, y)) h) (not_lt.2 ((by positivity : (0 : ℝ) ≤
          p 2 ^ 2 * k (p 0, y)).trans hle))
      have h0 : refFn t (p 0, y, 0) = refPlane t (p 0, y) := rfl
      have hprod := mul_nonneg (sq_nonneg (p 2)) hk0.le
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' zero_le_one
        (fun v _ => (hasDerivAt_refFn_height t (p 0) y v).continuousAt.continuousWithinAt)
        (show refPlane t (p 0, y) - p 2 ^ 2 * k (p 0, y) ∈
          Icc (refFn t (p 0, y, 1)) (refFn t (p 0, y, 0)) from
          ⟨by linarith [refFn_one_neg (t := t) hd], by rw [h0]; linarith⟩)
      set z : ℝ := if 0 ≤ p 2 then √u else -√u
      have hz2 : z ^ 2 = u := by
        simp only [z]
        split_ifs <;> simp [Real.sq_sqrt hu.1]
      set q : E3 := !₂[p 0, y, z]
      have hq0 : q 0 = p 0 := by simp [q]
      have hq1 : q 1 = y := by simp [q]
      have hq2 : q 2 = z := by simp [q]
      have hqb : q ∈ refBody t := by
        refine ⟨by rw [hq0, hq1]; exact hd, ?_⟩
        rw [hq0, hq1, hq2, hz2]
        simp only at hue
        rw [hue]
        linarith
      refine ⟨q, hqb, ?_⟩
      have hFz : F q ^ 2 = p 2 ^ 2 := by
        rw [hF2 q (hsub hqb)]
        simp only [π, hq0, hq1, hq2, hz2, hue]
        field_simp
        ring
      have hFq : F q = p 2 := by
        have hs := Real.sqrt_pos.2 (hms q (hsub hqb))
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hFz with h | h
        · exact h
        · have hFe : F q = z * √(-(ms q) / k (π q)) := by simp only [F, hq2]
          rcases le_or_gt 0 (p 2) with hp2 | hp2
          · have : 0 ≤ F q := by
              rw [hFe]
              simp only [z, if_pos hp2]
              positivity
            linarith
          · have : F q ≤ 0 := by
              rw [hFe]
              simp only [z, if_neg (not_le.2 hp2)]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.sqrt_nonneg _)) hs.le
            linarith
      ext i
      fin_cases i <;> simp only [Ψ, π, Matrix.cons_val, Fin.reduceFinMk]
      exacts [hq0, by rw [hq0, hq1, hgy'], hFq]
  refine ⟨invFunOn Ψ Ω, ?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq, rfl⟩ := himg ▸ hp
    exact Manifold.isLocalDiffeomorphAt_invFunOn hΩ hinj (hsub hq) (hloc q (hsub hq))
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := himg ▸ ha
    obtain ⟨y, hy, rfl⟩ := himg ▸ hb
    rw [hinj.leftInvOn_invFunOn (hsub hx), hinj.leftInvOn_invFunOn (hsub hy)] at hab
    rw [hab]
  · rw [← himg, image_image]
    exact (image_congr fun q hq => hinj.leftInvOn_invFunOn (hsub hq)).trans (image_id' _)

/-- **A knot with tunnels.**  In an oriented three-manifold the closed tube of a knot with `t`
tunnels is a smooth handlebody of genus `t + 1`. -/
theorem isSmoothHandlebody_union_tunnels {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [T2Space M] [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {t : ℕ}
    (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube K) {φ : Fin t → E3 → M}
    (hφ : IsTunnelCharts T.closedTube φ) :
    IsSmoothHandlebody (t + 1) (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) :=
  isSmoothHandlebody_of_tunnelCharts o oE T (refTube t) hφ (isTunnelCharts_refChart t)
    (refBody_eq t ▸ isSmoothHandlebody_refBody t)

end FurtherProofs.RationalSurgery.Manifold3.TunnelFilling

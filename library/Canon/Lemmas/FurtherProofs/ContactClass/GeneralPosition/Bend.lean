/-
Legendrian curves at the centre of a page are bent off the page.
-/
import Canon.Lemmas.Port.Manifold.LocalExtremum
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition

/-!
# Legendrian curves at the centre of a page

The height of a Legendrian curve is critical where the curve passes the centre of a page.  A contact
isotopy near the centre, which rests over the skeleton, makes these critical points isolated.

## Main results

* `ContactClass.eventually_eventually_ne_zero`: zeros of families of functions become isolated.
* `ContactClass.BandedPlane.IsLiouville.exists_isContactIsotopy_bend`: the isotopy.
-/

open Set Filter Complex Manifold3 FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- If the derivative is not zero near a point, then the zeros are isolated there. -/
theorem eventually_ne_zero_of_deriv {g : ℝ → ℝ} {t : ℝ} (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ g u)
    (h : ∀ᶠ u in 𝓝[≠] t, deriv g u ≠ 0) : ∀ᶠ u in 𝓝[≠] t, g u ≠ 0 := by
  by_cases h0 : g t = 0
  swap
  · exact eventually_nhdsWithin_of_eventually_nhds
      (hg.self_of_nhds.continuousAt.eventually_ne h0)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and (eventually_nhdsWithin_iff.1 h))
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff_ball.2
    ⟨ε, hε, fun u hu hut hu0 => ?_⟩)
  have hs : uIcc u t ⊆ Metric.ball t ε :=
    segment_eq_uIcc u t ▸ (convex_ball t ε).segment_subset hu (Metric.mem_ball_self hε)
  have hc : ContinuousOn g (uIcc u t) := fun v hv =>
    (hb v (hs hv)).1.continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hut with h1 | h1
  · rw [uIcc_of_lt h1] at hs hc
    obtain ⟨v, hv, hv0⟩ := exists_deriv_eq_zero h1 hc (hu0.trans h0.symm)
    exact (hb v (hs (Ioo_subset_Icc_self hv))).2 hv.2.ne hv0
  · rw [uIcc_of_gt h1] at hs hc
    obtain ⟨v, hv, hv0⟩ := exists_deriv_eq_zero h1 hc (h0.trans hu0.symm)
    exact (hb v (hs (Ioo_subset_Icc_self hv))).2 hv.1.ne' hv0

/-- The derivative of the speed with which the parameter moves the values. -/
theorem hasDerivAt_fderiv_fst {T : ℝ × ℝ → ℝ} {s t : ℝ} (hT : ContDiffAt ℝ 2 T (s, t)) :
    HasDerivAt (fun u => fderiv ℝ T (s, u) (1, 0))
      (fderiv ℝ (fun p => fderiv ℝ T p (0, 1)) (s, t) (1, 0)) t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ T) (s, t) :=
    (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : ∀ v w : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ T p v) (s, t) w =
      fderiv ℝ (fderiv ℝ T) (s, t) w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [h1, (hT.isSymmSndFDerivAt (by simp)).eq, ← h1]
  exact ((hd.clm_apply (differentiableAt_const _)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_right s t)).hasDerivAt

/-- A speed that is zero at the time `t` is small there if its derivative is. -/
theorem isLittleO_fderiv_fst {T : ℝ × ℝ → ℝ} {t : ℝ} {n : ℕ} (hT : ContDiffAt ℝ ∞ T (0, t))
    (h0 : fderiv ℝ T (0, t) (1, 0) = 0)
    (h : (fun u => fderiv ℝ (fun p => fderiv ℝ T p (0, 1)) (0, u) (1, 0)) =o[𝓝 t]
      fun u => (u - t) ^ n) :
    (fun u => fderiv ℝ T (0, u) (1, 0)) =o[𝓝 t] fun u => (u - t) ^ (n + 1) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((by fun_prop : ContinuousAt (fun u : ℝ => ((0 : ℝ), u)) t).eventually
      ((contDiffAt_infty.1 hT 2).eventually (by simp)))
  have h2 := (convex_ball t ε).isLittleO_pow_succ_real (n := n) (Metric.mem_ball_self hε)
    (fun u hu => (hasDerivAt_fderiv_fst (hb u hu)).hasDerivWithinAt) (h.mono nhdsWithin_le_nhds)
  simpa [h0, nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds t hε)] using h2

/-- **Isolated zeros.**  If the parameter of a family of functions moves the values near the time
`t` with a speed of finite order, then for small values of the parameter `t` is not a limit of
zeros. -/
theorem eventually_eventually_ne_zero {t : ℝ} {n : ℕ} {T : ℝ × ℝ → ℝ}
    (hT : ContDiffAt ℝ ∞ T (0, t))
    (h : ¬(fun u => fderiv ℝ T (0, u) (1, 0)) =o[𝓝 t] fun u => (u - t) ^ n) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᶠ u in 𝓝[≠] t, T (s, u) ≠ 0 := by
  have hd : ∀ {T : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ T (0, t) → ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᶠ u in 𝓝 t,
      HasDerivAt (fun u => T (s, u)) (fderiv ℝ T (s, u) (0, 1)) u := fun {T} hT => by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [(by fun_prop : ContinuousAt (fun s : ℝ => (s, t)) 0).eventually
      ((contDiffAt_infty.1 hT 1).eventually (by simp)).eventually_nhds] with s hs
    filter_upwards [(by fun_prop : ContinuousAt (fun u : ℝ => (s, u)) t).eventually hs] with u hu
    exact ((hu.differentiableAt (by simp)).hasFDerivAt.comp u
      (hasFDerivAt_prodMk_right s u)).hasDerivAt
  have base : ∀ {T : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ T (0, t) → fderiv ℝ T (0, t) (1, 0) ≠ 0 →
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᶠ u in 𝓝[≠] t, T (s, u) ≠ 0 := fun {T} hT h0 => by
    filter_upwards [eventually_fst_ne_zero (hT.differentiableAt (by simp)) fun _ => h0, hd hT]
      with s hs hs' using eventually_nhdsWithin_of_eventually_nhds
        (hs'.self_of_nhds.continuousAt.eventually_ne hs)
  induction n generalizing T with
  | zero =>
    refine base hT fun h0 => h ?_
    simpa [h0] using (hasDerivAt_fderiv_fst (contDiffAt_infty.1 hT 2)).continuousAt.tendsto
  | succ n ih =>
    by_cases h0 : fderiv ℝ T (0, t) (1, 0) = 0
    · have hT' : ContDiffAt ℝ ∞ (fun p => fderiv ℝ T p (0, 1)) (0, t) :=
        (hT.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiffAt_const
      filter_upwards [hd hT, ih hT' fun h1 => h (isLittleO_fderiv_fst hT h0 h1)] with s hs hs'
      refine eventually_ne_zero_of_deriv (hs.mono fun u hu => hu.differentiableAt) ?_
      filter_upwards [hs', eventually_nhdsWithin_of_eventually_nhds hs] with u hu hu'
      exact hu'.deriv.trans_ne hu
    · exact base hT h0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {τ : M → ℝ}

/-- **Bending at the centre.**  The contact flow of a homogeneous function of the plane moves a
Legendrian curve that passes the centre in a direction where the function is not zero so that the
critical points of the height do not accumulate at the centre. -/
theorem IsLegendrianFamily.eventually_isolated {ψ : M → ℂ} {e : (x : M) → TangentSpace (𝓡 3) x}
    {f m : M → ℝ} {σ : ℝ × ℝ → M} {t : ℝ} (hσ : IsLegendrianFamily α e σ)
    (h : IsSlabReading α C 2 τ ψ (fun z => -z.im) (fun z => z.re) (σ (0, t))) (hC : C ≠ 0)
    (hα : IsContactForm o α) (he : IsContactField α f m e) {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F)
    {n : ℕ} (hn : 2 ≤ n) (hFn : ∀ (r : ℝ) z, F (r * z) = r ^ (n + 1) * F z)
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = F (ψ x)) (h0 : ψ (σ (0, t)) = 0)
    (h1 : F (fderiv ℝ (ψ ∘ σ) (0, t) (0, 1)) ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᶠ u in 𝓝[≠] t, deriv (fun u => τ (σ (s, u))) u ≠ 0 := by
  have hFz : ∀ z, fderiv ℝ F z z = (n + 1) * F z := fun z => by
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z
    have h3 : HasFDerivAt F (fderiv ℝ F z) (((1 : ℝ) : ℂ) * z) := by
      rw [ofReal_one, one_mul]
      exact (hF.differentiable (by simp) z).hasFDerivAt
    have h4 := (h3.comp_hasDerivAt (1 : ℝ) h2).congr_of_eventuallyEq
      (Eventually.of_forall fun r => (hFn r z).symm)
    simpa using h4.unique ((hasDerivAt_pow (n + 1) (1 : ℝ)).mul_const (F z))
  have hT := hσ.contDiffAt_fst h
  have hspeed : ∀ᶠ u in 𝓝 t, fderiv ℝ (τ ∘ σ) (0, u) (1, 0) =
      (1 - n) / (2 * C) * F (ψ (σ (0, u))) := by
    filter_upwards [hσ.eventually_contactField h hα he (Eventually.of_forall
      (hF.differentiable (by simp))) hf] with u hu
    have h2 := hu.1 (ψ (σ (0, u)))
    rw [hFz] at h2
    field_simp
    linear_combination 2 * hu.2 + h2
  have hF0 : F 0 = 0 := by simpa using hFn 0 0
  have hc : HasDerivAt (fun u => ψ (σ (0, u))) (fderiv ℝ (ψ ∘ σ) (0, t) (0, 1)) t :=
    (((hσ.contDiffAt_snd h).differentiableAt (by simp)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_right 0 t)).hasDerivAt
  have key : ¬(fun u => fderiv ℝ (τ ∘ σ) (0, u) (1, 0)) =o[𝓝 t] fun u => (u - t) ^ (n + 1) :=
    fun h2 => by
      have h3 := (h2.mono nhdsWithin_le_nhds : _ =o[𝓝[≠] t] _).tendsto_div_nhds_zero
      have h4 := ((hF.continuous.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 hc)).const_mul
        ((1 - n) / (2 * C))
      refine mul_ne_zero (div_ne_zero ?_ (mul_ne_zero two_ne_zero hC)) h1
        (tendsto_nhds_unique (h4.congr' ?_) h3)
      · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds hspeed, self_mem_nhdsWithin]
          with u hu hut
        have h5 : u - t ≠ 0 := sub_ne_zero.2 hut
        have h6 := hFn (u - t) (slope (fun u => ψ (σ (0, u))) t u)
        rw [← real_smul, sub_smul_slope, vsub_eq_sub, h0, sub_zero] at h6
        rw [hu, h6, Function.comp_apply]
        field_simp
  filter_upwards [eventually_eventually_ne_zero (n := n)
    ((hT.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiffAt_const) fun h2 =>
      key (isLittleO_fderiv_fst hT (hspeed.self_of_nhds.trans (by rw [h0, hF0, mul_zero])) h2),
    eventually_nhdsWithin_of_eventually_nhds ((by fun_prop : ContinuousAt (fun s : ℝ => (s, t))
      0).eventually (eventually_deriv_eq (contDiffAt_infty.1 hT 2)).eventually_nhds)] with s hs hs'
  filter_upwards [hs, eventually_nhdsWithin_of_eventually_nhds
    ((by fun_prop : ContinuousAt (fun u : ℝ => (s, u)) t).eventually hs')] with u hu hu'
  exact hu'.1.trans_ne hu

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}

omit [IsManifold (𝓡 2) ∞ Y] in
/-- A homogeneous function of the plane that is positive off the radii of the skeleton and zero on
them. -/
theorem BandedPlane.exists_homogeneous (B : BandedPlane e Y) : ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧
    (∀ z, 0 ≤ F z) ∧ (∀ (r : ℝ) z, F (r * z) = r ^ (2 * d + 3 + 1) * F z) ∧
    (∀ z, normSq z < 5 → B.disc z ∈ B.skeleton → F z = 0) ∧
    ∀ z, F z = 0 → z = 0 ∨
      ∃ (j : Fin (2 * d)) (r : ℝ), z = r * exp ((Real.pi * j / d : ℝ) * I) := by
  have hF : ∀ (r : ℝ) (z : ℂ), normSq (r * z) ^ 2 * (normSq (r * z) ^ d - lobes d (r * z)) =
      r ^ (2 * d + 3 + 1) * (normSq z ^ 2 * (normSq z ^ d - lobes d z)) := fun r z => by
    rw [← real_smul, normSq_real_smul, lobes_real_smul]
    ring
  refine ⟨fun z => normSq z ^ 2 * (normSq z ^ d - lobes d z),
    (contDiff_normSq.pow 2).mul ((contDiff_normSq.pow d).sub (contDiff_lobes d)), fun z =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (le_of_abs_le (abs_lobes_le z))), hF, fun z hz h => ?_,
    fun z h => ?_⟩
  · obtain ⟨V, hV₁, hV₂⟩ := B.exists_growth
    have h1 := (hV₁ z hz).symm.trans (B.growth_eq_zero hV₁ hV₂ h)
    have h2 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by linarith))
    beta_reduce
    linear_combination normSq z * h2
  · refine or_iff_not_imp_left.2 fun h0 => ?_
    have hz := norm_ne_zero_iff.2 h0
    have h1 : ‖((‖z‖⁻¹ : ℝ) * z : ℂ)‖ = 1 := by
      rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hz]
    have h2 : normSq ((‖z‖⁻¹ : ℝ) * z) = 1 := by rw [normSq_eq_norm_sq, h1, one_pow]
    have h3 := hF ‖z‖⁻¹ z
    beta_reduce at h
    rw [h, mul_zero, h2, one_pow, one_mul] at h3
    rcases eq_zero_or_exists_of_discGrowth_nonpos (d := d) (ζ := (‖z‖⁻¹ : ℝ) * z) (by
      rw [h2]; norm_num) (by rw [discGrowth, h2, h3, mul_zero, mul_zero]) with h4 | ⟨j, hj⟩
    · exact absurd (h4 ▸ h1) (by simp)
    · refine ⟨j, ‖z‖, ?_⟩
      rw [h1, ofReal_one, one_mul] at hj
      rw [← hj, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hz, ofReal_one, one_mul]

variable [CompactSpace M] {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M}
  {q : M → Y}

/-- **Legendrian curves at the centre of a page are bent.**  A contact isotopy near the point `w`
over the centre of the disc, which keeps the points over the skeleton, makes the height of finitely
many Legendrian curves at `w` regular near `w`, if they leave `w` off the radii of the skeleton. -/
theorem BandedPlane.IsLiouville.exists_isContactIsotopy_bend (hB : B.IsLiouville lam)
    (hW : B.IsSlabChart lam α C W τ q) (hα : IsContactForm o α) {κ : Type*} [Finite κ]
    {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k)) {w : M} (hw : w ∈ W)
    (hqw : q w = B.disc 0) (hγw : ∀ k, γ k 0 = w)
    (hdir : ∀ k (i : Fin (2 * d)) (r : ℝ),
      (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ k) 0 (1 : ℝ)) ≠
        r • (show EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0 (exp ((Real.pi * i / d : ℝ) * I))))
    {U : Set M} (hU : U ∈ 𝓝 w) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ x ∉ U, ∀ t, Φ t x = x) ∧
      (∀ x ∈ W, q x ∈ B.skeleton → ∀ t, Φ t x = x) ∧
      ∀ k, ∀ᶠ r in 𝓝[≠] (0 : ℝ), deriv (fun u => τ (Φ 1 (γ k u))) r ≠ 0 := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), normSq z < 9 / 2 :=
    (isOpen_lt continuous_normSq continuous_const).mem_nhds (by simp)
  obtain ⟨ψ, hψ0, hψ, h⟩ := hW.exists_isSlabReading hB.isSmoothForm hw
    (B.isLocalDiffeomorphAt_disc 0 (by simp)) hqw.symm (a := fun z => -z.im) (b := fun z => z.re)
    (κ := 2) (hev.mono fun z hz v => (hB.apply_disc z hz.le v).trans (by ring))
    (hev.mono fun z hz u v => hB.extDeriv_disc hz u v)
  obtain ⟨F, hF, hF0, hFn, hFs, hFr⟩ := B.exists_homogeneous
  obtain ⟨V, hV, hVo, hwV⟩ := eventually_nhds_iff.1 (((h.contMDiffAt_snd.and hψ).and
    (h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually (hψ0 ▸ hev))).and hU)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hVo.isClosed_compl (isClosed_singleton (x := w)) (disjoint_compl_left_iff_subset.2
      (singleton_subset_iff.2 hwV))
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => χ x * F (ψ x) := fun x => by
    by_cases hx : x ∈ V
    · exact (χ.contMDiff x).mul (hF.contMDiff.contMDiffAt.comp x (hV x hx).1.1.1)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
      rw [hy, zero_mul]
  obtain ⟨m, v, hv⟩ := exists_isContactField hα hf
  obtain ⟨Φ, hΦ, hΦf, hΦγ⟩ := hv.exists_isContactIsotopy hα
  have hrest : ∀ x, χ x * F (ψ x) = 0 → ∀ t, Φ t x = x := fun x hx =>
    hΦf x hx (IsLocalMin.mfderiv_eq_zero' (Eventually.of_forall fun y =>
      hx.trans_le (mul_nonneg (hχ y).1 (hF0 _))))
  have hbend : ∀ k, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      deriv (fun u => τ (Φ s (γ k u))) r ≠ 0 := fun k => by
    have hσ0 : Φ 0 (γ k 0) = w := (hΦ.zero_apply _).trans (hγw k)
    have hσ := hΦγ _ (hγ k)
    refine hσ.eventually_isolated (ψ := ψ) (hσ0.symm ▸ h) hW.pos.ne' hα hv hF (n := 2 * d + 3)
      (by omega) hFn (hσ0.symm ▸ ?_) ((congrArg ψ hσ0).trans hψ0) fun h1 => ?_
    · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 w rfl] with x hx
      rw [hx, one_mul]
    · rcases hFr _ h1 with h1 | ⟨j, r, hr⟩
      · exact hσ.fderiv_snd_ne_zero (hσ0.symm ▸ h) hα h1
      have h2 : HasDerivAt (ψ ∘ γ k) (r * exp ((Real.pi * j / d : ℝ) * I)) 0 := by
        refine (hr ▸ (((hσ.contDiffAt_snd (t := 0) (hσ0.symm ▸ h)).differentiableAt
          (by simp)).hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_right (0 : ℝ)
            (0 : ℝ))).hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        exact congrArg ψ (hΦ.zero_apply _).symm
      have h3 : ∀ z, z = 0 →
          HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) B.disc z (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0) := by
        rintro _ rfl
        exact ((B.isLocalDiffeomorphAt_disc 0 (by simp)).contMDiffAt.mdifferentiableAt
          (by simp)).hasMFDerivAt
      have h4 : B.disc ∘ ψ ∘ γ k =ᶠ[𝓝 0] q ∘ γ k :=
        (hγw k ▸ (hγ k).contMDiff.continuous.continuousAt.tendsto).eventually hψ
      have h5 := ((h3 _ ((congrArg ψ (hγw k)).trans hψ0)).comp (0 : ℝ)
        h2.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h4.symm
      let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
      refine hdir k j r ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
        h5.mfderiv).trans (Eq.trans (congrArg D ?_) (map_smul D r _)))
      exact (one_smul ℝ _).trans real_smul.symm
  obtain ⟨s, hs⟩ := (eventually_all.2 hbend).exists
  refine ⟨_, hΦ.comp_mul s, fun x hx t => hrest x ?_ _, fun x hx hxs t => hrest x ?_ _, fun k => ?_⟩
  · rw [(eventually_nhdsSet_iff_forall.1 hχ0 x fun h1 => hx (hV x h1).2).self_of_nhds, zero_mul]
  · by_cases h1 : x ∈ V
    · rw [hFs _ (by linarith [(hV x h1).1.2]) ((hV x h1).1.1.2.symm ▸ hxs), mul_zero]
    · rw [(eventually_nhdsSet_iff_forall.1 hχ0 x h1).self_of_nhds, zero_mul]
  · simpa only [mul_one] using hs k

end ContactClass

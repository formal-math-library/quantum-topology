/-
A link at a crossing made straight near the crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.NormalForm

/-!
# A straight link near its crossing

When the derivative of a link at its crossing is straight in the normal directions, the link is
pushed, in a window shrinking to the crossing, onto the straight position.  The family of pushes
keeps the cores embedded and keeps the crossing the only one, since the tangent of the core in
the normal plane stays near `1`; so on either side of the crossing the links stay joined.

## Main results

* `HandleCalculus.Cerf.exists_straight`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}

/-- A linear map with straight normal part, up to a small error, and tangent near `1` in the
normal plane is bijective. -/
theorem bijective_of_near_straight {E : ℝ × ℂ →L[ℝ] ℝ × ℂ} {e ε Θ : ℝ} (he : e = 1 ∨ e = -1)
    (hθ : |(E (1, 0)).1| ≤ Θ) (hz : ‖(E (1, 0)).2 - 1‖ ≤ ε)
    (hw : ∀ w, ‖E (0, w) - straightMap e (0, w)‖ ≤ ε * ‖w‖) (hε : ε * (4 * Θ + 8) < 1) :
    Bijective E := by
  have hi : Injective E := (injective_iff_map_eq_zero _).2 fun p hp => by
    obtain ⟨σ, w⟩ := p
    set a := E (1, 0)
    set r := E (0, w) - straightMap e (0, w)
    have hsum : σ • a + (straightMap e (0, w) + r) = 0 := by
      simp only [a, r, add_sub_cancel, ← map_smul, ← map_add]
      simpa using hp
    rw [straightMap_apply, Prod.ext_iff] at hsum
    obtain ⟨h1, h2⟩ := hsum
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul, Complex.real_smul] at h1 h2
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp at hre him
    have hr := hw w
    have hΘ : 0 ≤ Θ := (abs_nonneg _).trans hθ
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hz
    have hr1 : |r.1| ≤ ε * ‖w‖ := (norm_fst_le r).trans hr
    have hr2 : |r.2.re| ≤ ε * ‖w‖ := ((Complex.abs_re_le_norm _).trans (norm_snd_le r)).trans hr
    have hr3 : |r.2.im| ≤ ε * ‖w‖ := ((Complex.abs_im_le_norm _).trans (norm_snd_le r)).trans hr
    have ha1 : |a.2.re - 1| ≤ ε := by
      refine le_trans ?_ hz
      simpa using Complex.abs_re_le_norm (a.2 - 1)
    have ha2 : |a.2.im| ≤ ε := by
      refine le_trans ?_ hz
      simpa using Complex.abs_im_le_norm (a.2 - 1)
    have hε8 : ε ≤ 1 / 8 := by nlinarith
    have hσ : |σ| ≤ 2 * (ε * ‖w‖) := by
      have h : |σ * a.2.re| ≤ ε * ‖w‖ := by
        rw [show σ * a.2.re = -r.2.re by linarith, abs_neg]
        exact hr2
      rw [abs_mul, abs_of_pos (show 0 < a.2.re by linarith [(abs_le.1 ha1).1])] at h
      nlinarith [(abs_le.1 ha1).1, abs_nonneg σ]
    have hσw : |σ| ≤ ‖w‖ := hσ.trans (by nlinarith [norm_nonneg w])
    have hwre : |w.re| ≤ 2 * (ε * ‖w‖) := by
      have h : |σ * a.2.im| ≤ ε * ‖w‖ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul ha2 hσw (abs_nonneg _) hε0
      rw [show w.re = -(σ * a.2.im + r.2.im) by linarith, abs_neg]
      linarith [abs_add_le (σ * a.2.im) r.2.im]
    have hwim : |w.im| ≤ 2 * (ε * ‖w‖) * Θ + ε * ‖w‖ := by
      have h : |e * w.im| ≤ 2 * (ε * ‖w‖) * Θ + ε * ‖w‖ := by
        rw [show e * w.im = -(σ * a.1 + r.1) by linarith, abs_neg]
        refine (abs_add_le _ _).trans (add_le_add ?_ hr1)
        rw [abs_mul]
        exact mul_le_mul hσ hθ (abs_nonneg _) (by positivity)
      rcases he with rfl | rfl <;> simpa using h
    have hw0 : w = 0 := by
      by_contra h0
      nlinarith [Complex.norm_le_abs_re_add_abs_im w, norm_pos_iff.2 h0]
    rw [hw0, norm_zero, mul_zero, mul_zero, abs_nonpos_iff] at hσ
    rw [hw0, hσ]
    rfl
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := E.toLinearMap)).1 hi⟩

/-- The cut-off of the window of size `η` about the crossing. -/
def windowCutoff (η : ℝ) (q : ℝ × ℂ) : ℝ := bump (q.1 / η) * bump (‖q.2‖ ^ 2 / η ^ 2)

/-- Coordinates close to their derivative at the crossing, moved in the window towards the straight
position, keep bijective derivatives along the core and tangents to one side. -/
theorem exists_hasFDerivAt_straightening {Γ : ℝ × ℂ → ℝ × ℂ} {D : ℝ × ℂ →L[ℝ] ℝ × ℂ}
    {e ε C η s v : ℝ} (he : e = 1 ∨ e = -1) (hη : 0 < η) (hv : v ∈ Icc (0 : ℝ) 1)
    (hC : ∀ x, |x * deriv bump x| ≤ C) (hC0 : 0 ≤ C) (hn : ∀ w, D (0, w) = straightMap e (0, w))
    (hs : (D (1, 0)).2 = 1) (hε : 0 ≤ ε)
    (hεC : ε * (1 + C) * (4 * ((‖D‖ + 1) * (1 + C)) + 8) < 1)
    (h1 : ContDiffAt ℝ ∞ Γ (s, 0)) (h4 : ‖fderiv ℝ Γ (s, 0) - D‖ ≤ ε)
    (h5 : ‖Γ (s, 0) - D (s, 0)‖ ≤ ε * ‖((s, 0) : ℝ × ℂ)‖) :
    ∃ E : ℝ × ℂ →L[ℝ] ℝ × ℂ,
      HasFDerivAt (fun q => Γ q + v • (windowCutoff η q • (straightMap e q - Γ q))) E (s, 0) ∧
        Bijective E ∧ 1 / 2 ≤ (E (1, 0)).2.re := by
  set S := straightMap e
  set ρ := windowCutoff η
  set Θ := (‖D‖ + 1) * (1 + C) with hΘ
  have hn' : ‖((s, 0) : ℝ × ℂ)‖ = |s| := by simp
  have hε1 : ε * (1 + C) ≤ 1 / 8 := by nlinarith [show 0 ≤ Θ by positivity]
  have hεle : ε ≤ 1 / 8 := le_trans (by nlinarith) hε1
  have hρeq : ρ =ᶠ[𝓝 (s, 0)] fun q => bump (q.1 / η) := by
    filter_upwards [(continuous_snd.norm).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖((s, 0) : ℝ × ℂ).2‖ < η by simpa using hη))] with q hq
    have hq' : ‖q.2‖ < η := hq
    have : |‖q.2‖ ^ 2 / η ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [norm_nonneg q.2]
    simp [ρ, windowCutoff, bump_eq_one this]
  set b := bump (s / η)
  set c := deriv bump (s / η) / η
  have hρd' : HasFDerivAt ρ (c • ContinuousLinearMap.fst ℝ ℝ ℂ) ((s, 0) : ℝ × ℂ) := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hρeq
    have hbd : HasDerivAt (fun x : ℝ => bump (x / η)) c s := by
      have h := HasDerivAt.comp (h₂ := bump) s
        (contDiff_bump.differentiable (by simp) (s / η)).hasDerivAt ((hasDerivAt_id s).div_const η)
      exact h.congr_deriv (by simp only [c]; ring)
    have h := hbd.comp_hasFDerivAt (f := Prod.fst) ((s, 0) : ℝ × ℂ)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ))
    exact h
  have hΓd : HasFDerivAt Γ (fderiv ℝ Γ (s, 0)) ((s, 0) : ℝ × ℂ) :=
    (h1.differentiableAt (by simp)).hasFDerivAt
  have hγd := hΓd.add ((hρd'.smul (S.hasFDerivAt.sub hΓd)).const_smul v)
  have hρs : ρ (s, 0) = b := by
    simp only [ρ, windowCutoff, b, norm_zero]
    rw [zero_pow two_ne_zero, zero_div, bump_eq_one (x := 0) (by simp), mul_one]
  refine ⟨_, hγd, ?_⟩
  set E := fderiv ℝ Γ (s, 0) + v • (ρ (s, 0) • (S - fderiv ℝ Γ (s, 0)) +
    (c • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (S (s, 0) - Γ (s, 0)))
  have hb : 0 ≤ v * b ∧ v * b ≤ 1 :=
    ⟨mul_nonneg hv.1 (bump_mem_Icc _).1, mul_le_one₀ hv.2 (bump_mem_Icc _).1 (bump_mem_Icc _).2⟩
  have hEn : ∀ w, E (0, w) - S (0, w) = (1 - v * b) • (fderiv ℝ Γ (s, 0) - D) (0, w) := by
    intro w
    simp only [E, hρs, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', smul_zero, zero_smul, sub_apply, hn,
      sub_smul, one_smul, smul_sub, S]
    module
  have hEw : ∀ w, ‖E (0, w) - S (0, w)‖ ≤ ε * (1 + C) * ‖w‖ := fun w => by
    rw [hEn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hb.2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hb.1)).trans ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [show ‖((0, w) : ℝ × ℂ)‖ = ‖w‖ by simp]
    exact mul_le_mul_of_nonneg_right (h4.trans (le_mul_of_one_le_right hε (by linarith)))
      (norm_nonneg w)
  -- the tangent
  set u := fderiv ℝ Γ (s, 0) (1, 0) with hu
  have hE1 : E (1, 0) = (1 - v * b) • u + (v * b) • ((0 : ℝ), (1 : ℂ)) +
      (v * c) • (S (s, 0) - Γ (s, 0)) := by
    have hS1 : S (1, 0) = ((0 : ℝ), (1 : ℂ)) := by simp [S, straightMap_apply]
    simp only [E, hρs, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, sub_apply, hS1, ← hu, smul_add,
      smul_smul, smul_sub, sub_smul, one_smul]
    module
  have hD10 : D (1, 0) = ((D (1, 0)).1, 1) := Prod.ext rfl hs
  have hu1 : ‖u - D (1, 0)‖ ≤ ε := by
    have := (fderiv ℝ Γ (s, 0) - D).le_opNorm (1, 0)
    simp at this
    exact this.trans h4
  have hDs : D (s, 0) = s • D (1, 0) := by
    rw [← map_smul]
    simp
  have hSΓ1 : |(S (s, 0) - Γ (s, 0)).1| ≤ (‖D‖ + ε) * |s| := by
    have := (norm_fst_le (Γ (s, 0) - D (s, 0))).trans h5
    have h' := (norm_fst_le (D (s, 0))).trans (D.le_opNorm _)
    rw [hn', Real.norm_eq_abs] at this h'
    rw [Prod.fst_sub, show (S (s, 0)).1 = 0 by simp [S, straightMap_apply], zero_sub, abs_neg]
    rw [Prod.fst_sub] at this
    have := abs_sub_abs_le_abs_sub (Γ (s, 0)).1 (D (s, 0)).1
    linarith
  have hSΓ2 : ‖(S (s, 0) - Γ (s, 0)).2‖ ≤ ε * |s| := by
    have := (norm_snd_le (Γ (s, 0) - D (s, 0))).trans h5
    rw [hn'] at this
    refine le_of_eq_of_le ?_ this
    rw [Prod.snd_sub, Prod.snd_sub, hDs, Prod.smul_snd, hs, ← norm_neg]
    simp [S, straightMap_apply, Complex.real_smul]
  have hcs : |v * c| * |s| ≤ C := by
    refine le_trans ?_ (hC (s / η))
    simp only [c, abs_mul, abs_div, abs_of_pos hη, abs_of_nonneg hv.1]
    calc v * (|deriv bump (s / η)| / η) * |s|
        ≤ 1 * (|deriv bump (s / η)| / η) * |s| := by gcongr; exact hv.2
      _ = |s| / η * |deriv bump (s / η)| := by ring
  have hz2 : ‖(E (1, 0)).2 - 1‖ ≤ ε * (1 + C) := by
    have e2 : (E (1, 0)).2 - 1 =
        (1 - v * b) • (u - D (1, 0)).2 + (v * c) • (S (s, 0) - Γ (s, 0)).2 := by
      simp only [hE1, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, hs, Complex.real_smul]
      push_cast
      ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hb.2), mul_add, mul_one]
    refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hb.1)).trans
      ((norm_snd_le _).trans hu1)) ?_
    calc |v * c| * ‖(S (s, 0) - Γ (s, 0)).2‖ ≤ |v * c| * (ε * |s|) := by gcongr
      _ = ε * (|v * c| * |s|) := by ring
      _ ≤ ε * C := by gcongr
  have hz1 : |(E (1, 0)).1| ≤ Θ := by
    have e1 : (E (1, 0)).1 = (1 - v * b) * u.1 + (v * c) * (S (s, 0) - Γ (s, 0)).1 := by
      simp only [hE1, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hb.2)]
    have hu2 : |u.1| ≤ ‖D‖ + 1 := by
      have h' := (norm_fst_le u).trans (norm_le_insert' u (D (1, 0)))
      have h'' := D.le_opNorm ((1, 0) : ℝ × ℂ)
      simp at h' h''
      linarith
    calc (1 - v * b) * |u.1| + |v * c| * |(S (s, 0) - Γ (s, 0)).1|
        ≤ 1 * (‖D‖ + 1) + |v * c| * ((‖D‖ + 1) * |s|) := by
          gcongr
          · linarith [hb.1]
          · exact hSΓ1.trans (by gcongr; linarith)
      _ = (‖D‖ + 1) * (1 + |v * c| * |s|) := by ring
      _ ≤ Θ := by
          simp only [Θ]
          gcongr
  refine ⟨bijective_of_near_straight he hz1 hz2 hEw hεC, ?_⟩
  show 1 / 2 ≤ (E (1, 0)).2.re
  have := (Complex.abs_re_le_norm _).trans hz2
  simp at this
  linarith [(abs_le.1 this).1, hε1]

variable [T2Space N]

/-- A link with straight normal derivative at its crossing has a straight model: on either side
of the crossing the two are joined. -/
theorem exists_straight (hτ : IsTubes τ) {G : Fin m → ℝ × ℂ → N} (hG : IsCores G) {i : Fin m}
    {a : Fin k} {Γ : ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Γ q) (hΓ0 : Γ 0 = 0)
    (hev : ∀ᶠ q in 𝓝 0, τ a (Γ q) = G i q) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hn : ∀ w, fderiv ℝ Γ 0 (0, w) = straightMap e (0, w)) (hs : (fderiv ℝ Γ 0 (1, 0)).2 = 1)
    (honly : ∀ j b s t, G j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∃ (G' : Fin m → ℝ × ℂ → N) (η₀ : ℝ), IsCores G' ∧
      (∀ j b s t, G' j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) ∧ 0 < η₀ ∧
      (∀ (s : ℝ) (w : ℂ), |s| ≤ η₀ → ‖w‖ ≤ η₀ →
        G' i (s, w) = τ a (e * w.im, s + w.re * Complex.I)) ∧
      ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsGermJoined τ (fun j p => sidePush τ u (G j p))
        fun j p => sidePush τ u (G' j p) := by
  set D := fderiv ℝ Γ 0
  set S := straightMap e
  obtain ⟨C₀, hC₀⟩ := exists_bound_deriv_bump
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x * deriv bump x| ≤ C :=
    ⟨C₀, (abs_nonneg _).trans (hC₀ 0), hC₀⟩
  set Θ := (‖D‖ + 1) * (1 + C)
  set ε := 1 / (2 * ((1 + C) * (4 * Θ + 8)))
  have hε : 0 < ε := by positivity
  have hεC : ε * (1 + C) * (4 * Θ + 8) < 1 := by
    rw [mul_assoc, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < 1 + C) (by positivity : (0 : ℝ) < 4 * Θ + 8)]
  have hε1 : ε * (1 + C) ≤ 1 / 8 := by nlinarith [show 0 ≤ Θ by positivity]
  have hεle : ε ≤ 1 / 8 := le_trans (by nlinarith) hε1
  -- the ball on which the coordinates are close to their derivative
  obtain ⟨R, hR, hball⟩ : ∃ R, 0 < R ∧ ∀ q : ℝ × ℂ, ‖q‖ < R → ContDiffAt ℝ ∞ Γ q ∧
      τ a (Γ q) = G i q ∧ ‖(Γ q).2‖ ≤ 1 ∧ ‖fderiv ℝ Γ q - D‖ ≤ ε ∧ ‖Γ q - D q‖ ≤ ε * ‖q‖ ∧
      ‖q‖ < π := by
    have h1 : ∀ᶠ q in 𝓝 0, ‖(Γ q).2‖ ≤ 1 :=
      hΓ.self_of_nhds.continuousAt.snd.norm.eventually_le_const (by simp [hΓ0])
    have h2 : ∀ᶠ q in 𝓝 0, ‖fderiv ℝ Γ q - D‖ ≤ ε :=
      (((hΓ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.sub
        continuousAt_const).norm).eventually_le_const (by simp [hε])
    have h3 : ∀ᶠ q in 𝓝 0, ‖Γ q - D q‖ ≤ ε * ‖q‖ := by
      simpa [hΓ0, D] using
        (hΓ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.isLittleO.def hε
    have h4 : ∀ᶠ q : ℝ × ℂ in 𝓝 0, ‖q‖ < π :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp [pi_pos])
    obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.1
      (hΓ.and (hev.and (h1.and (h2.and (h3.and h4)))))
    exact ⟨R, hR, fun q hq => h (by simpa [dist_eq_norm] using hq)⟩
  set R₀ := R / 2 with hR₀e
  have hR₀ : 0 < R₀ := by positivity
  -- the part of the link away from the window
  set Kout := ⋃ j, (fun s : ℝ => G j (s, 0)) '' (Icc (-π) π ∩ {s | j = i → R₀ ≤ |s|})
  have hKout : IsCompact Kout := isCompact_iUnion fun j =>
    (isCompact_Icc.inter_right (isClosed_imp isOpen_const (isClosed_le continuous_const
      continuous_abs))).image ((hG.contMDiff j).continuous.comp
        (continuous_id.prodMk continuous_const))
  have hint : ∀ n : ℤ, |(n : ℝ) * (2 * π)| ≤ π → n = 0 := fun n h => by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [abs_mul, abs_of_pos two_pi_pos] at h
    nlinarith [pi_pos]
  have hp : τ a 0 ∉ Kout := fun h => by
    obtain ⟨j, s, ⟨hs', himp⟩, he'⟩ := mem_iUnion.1 h |>.imp fun j hj => hj
    obtain ⟨rfl, n, rfl⟩ := honly j a s 0 he'
    have := himp rfl
    rw [hint n (abs_le.2 hs'), Int.cast_zero, zero_mul, abs_zero] at this
    linarith
  obtain ⟨ρ₀, hρ₀, hρ₀K⟩ := Metric.mem_nhds_iff.1 ((hτ.contMDiff a).continuous.continuousAt
    |>.preimage_mem_nhds (hKout.isClosed.isOpen_compl.mem_nhds hp))
  obtain ⟨η, hη, hηR, hηρ⟩ : ∃ η, 0 < η ∧ 2 * η < R₀ ∧ (‖D‖ + 2) * (2 * η) < ρ₀ := by
    refine ⟨min (R₀ / 3) (ρ₀ / (3 * (‖D‖ + 2))), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · linarith [min_le_left (R₀ / 3) (ρ₀ / (3 * (‖D‖ + 2))), show 0 < R₀ by positivity]
    · have h := min_le_right (R₀ / 3) (ρ₀ / (3 * (‖D‖ + 2)))
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [norm_nonneg D]
  -- the displacement
  set ρ := windowCutoff η
  have hρd : ContDiff ℝ ∞ ρ := (contDiff_bump.comp (contDiff_fst.div_const η)).mul
    (contDiff_bump.comp (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const _))
  have hρsupp : ∀ q : ℝ × ℂ, 2 * η ≤ ‖q‖ → ρ q = 0 := fun q hq => by
    rcases le_max_iff.1 (Prod.norm_def q ▸ hq) with h | h
    · have : 3 / 2 ≤ |q.1 / η| := by
        rw [abs_div, abs_of_pos hη, le_div_iff₀ hη]
        rw [Real.norm_eq_abs] at h
        linarith
      simp [ρ, windowCutoff, bump_eq_zero this]
    · have : 3 / 2 ≤ |‖q.2‖ ^ 2 / η ^ 2| := by
        rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
        nlinarith
      simp [ρ, windowCutoff, bump_eq_zero this]
  set δ₀ : ℝ × ℂ → ℝ × ℂ := fun q => ρ q • (S q - Γ q)
  have hδ₀ : ContDiff ℝ ∞ δ₀ := contDiff_iff_contDiffAt.2 fun q => by
    rcases lt_or_ge ‖q‖ R with hq | hq
    · exact hρd.contDiffAt.smul (S.contDiff.contDiffAt.sub (hball q hq).1)
    · refine (contDiffAt_const (c := (0 : ℝ × ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 2 * η < ‖q‖ by linarith))] with p hp'
      simp [δ₀, hρsupp p (le_of_lt hp')]
  have hηπ : 2 * η < π := by
    by_contra h
    have hπR : ‖((π, 0) : ℝ × ℂ)‖ < R := by
      simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos pi_pos,
        max_eq_left pi_pos.le]
      linarith [hR₀e, not_lt.1 h]
    have h' := (hball _ hπR).2.2.2.2.2
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos pi_pos,
      max_eq_left pi_pos.le, lt_irrefl] at h'
  have hδsupp : ∀ t w, 2 * η ≤ |t| → δ₀ (t, w) = 0 := fun t w ht => by
    simp [δ₀, hρsupp (t, w) (ht.trans (norm_fst_le (t, w)))]
  set Δ := periodize δ₀
  have hΔ : ContDiff ℝ ∞ Δ := contDiff_periodize hδ₀ hηπ hδsupp
  set K : ℝ → Fin m → ℝ × ℂ → N :=
    fun v j p => push τ unitCutoff (if j = i then v • Δ p else 0) (G j p)
  have hK : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 j q.2 := fun j => by
    refine contMDiff_push_comp hτ isTubeCutoff_unitCutoff
      (contMDiff_triple_of_contDiff ?_) ((hG.contMDiff j).comp contMDiff_snd)
    split_ifs
    · exact contDiff_fst.smul (hΔ.comp contDiff_snd)
    · exact contDiff_const
  have hKper : ∀ v j t w, K v j (t + 2 * π, w) = K v j (t, w) := fun v j t w => by
    simp only [K, hG.periodic]
    rw [show Δ (t + 2 * π, w) = Δ (t, w) from periodize_add δ₀ t w]
  have hKne : ∀ v j, j ≠ i → K v j = G j := fun v j hj => funext fun p => by
    simp only [K, if_neg hj]
    exact push_zero hτ isTubeCutoff_unitCutoff _
  -- the family in the window
  set γ : ℝ → ℝ × ℂ → ℝ × ℂ := fun v q => Γ q + v • δ₀ q
  have hwin : ∀ v q, ‖q‖ < R → K v i q = τ a (γ v q) := fun v q hq => by
    obtain ⟨t, w⟩ := q
    have ht : |t| ≤ ‖((t, w) : ℝ × ℂ)‖ := norm_fst_le (t, w)
    obtain ⟨-, hq1, hq2, -, -, hqπ⟩ := hball (t, w) hq
    have hΔq : Δ (t, w) = δ₀ (t, w) := by
      have := periodize_eq δ₀ (0 : ℤ) (t := t) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ w
      simpa using this
    show push τ unitCutoff (if i = i then v • Δ (t, w) else 0) (G i (t, w)) = _
    rw [if_pos rfl, hΔq, ← hq1, push_apply hτ isTubeCutoff_unitCutoff, unitCutoff_eq_one a hq2,
      one_smul]
  have hfar : ∀ v t w (n : ℤ), t ∈ Ioc (-π) π → 2 * η ≤ |t| →
      K v i (t + n * (2 * π), w) = G i (t + n * (2 * π), w) := fun v t w n ht ht' => by
    show push τ unitCutoff (if i = i then v • Δ _ else 0) _ = _
    rw [if_pos rfl, show Δ (t + n * (2 * π), w) = δ₀ (t, w) from periodize_eq δ₀ n ht w,
      hδsupp t w ht', smul_zero]
    exact push_zero hτ isTubeCutoff_unitCutoff _
  have hγbound : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| < R → ‖γ v (s, 0)‖ ≤ (‖D‖ + 2) * |s| := by
    intro v hv s hs'
    have hn' : ‖((s, 0) : ℝ × ℂ)‖ = |s| := by simp
    obtain ⟨-, -, -, -, h5, -⟩ := hball (s, 0) (hn'.trans_lt hs')
    have hb : 0 ≤ v * ρ (s, 0) ∧ v * ρ (s, 0) ≤ 1 :=
      ⟨mul_nonneg hv.1 (mul_nonneg (bump_mem_Icc _).1 (bump_mem_Icc _).1),
        mul_le_one₀ hv.2 (mul_nonneg (bump_mem_Icc _).1 (bump_mem_Icc _).1)
          (mul_le_one₀ (bump_mem_Icc _).2 (bump_mem_Icc _).1 (bump_mem_Icc _).2)⟩
    have hSs : ‖S (s, 0)‖ = |s| := by simp [S, straightMap_apply]
    have hΓs : ‖Γ (s, 0)‖ ≤ (‖D‖ + ε) * |s| := by
      have := norm_le_insert' (Γ (s, 0)) (D (s, 0))
      have := D.le_opNorm (s, 0)
      rw [hn'] at h5 this
      linarith
    have hexp : γ v (s, 0) = (1 - v * ρ (s, 0)) • Γ (s, 0) + (v * ρ (s, 0)) • S (s, 0) := by
      simp only [γ, δ₀, smul_smul, sub_smul, one_smul, smul_sub]
      abel
    rw [hexp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb.1,
      abs_of_nonneg (sub_nonneg.2 hb.2), hSs]
    nlinarith [abs_nonneg s, norm_nonneg D, norm_nonneg (Γ (s, 0)), hb.1, hb.2, hΓs, hεle]
  have hder : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| < R → ∃ E : ℝ × ℂ →L[ℝ] ℝ × ℂ,
      HasFDerivAt (γ v) E (s, 0) ∧ Bijective E ∧ 1 / 2 ≤ (E (1, 0)).2.re := by
    intro v hv s hs'
    obtain ⟨h1, -, -, h4, h5, -⟩ := hball (s, 0) (lt_of_eq_of_lt (by simp) hs')
    exact exists_hasFDerivAt_straightening he hη hv hC hC0 hn hs hε.le hεC h1 h4 h5
  have hmono : ∀ v ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun s : ℝ => (γ v (s, 0)).2.re) (Icc (-R₀) R₀) := by
    intro v hv
    have hd : ∀ s ∈ Icc (-R₀) R₀, ∃ d, 1 / 2 ≤ d ∧
        HasDerivAt (fun s : ℝ => (γ v (s, 0)).2.re) d s := fun s hs' => by
      obtain ⟨E, hE, -, hE2⟩ := hder v hv s (by
        rw [abs_lt]
        constructor <;> linarith [hs'.1, hs'.2, show R₀ = R / 2 from rfl])
      exact ⟨_, hE2, (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hE.snd.comp_hasDerivAt s
        (f := fun s : ℝ => ((s, 0) : ℝ × ℂ)) ((hasDerivAt_id s).prodMk (hasDerivAt_const s _))))⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs' => ?_) fun s hs' => ?_
    · obtain ⟨d, -, h⟩ := hd s hs'
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨d, hd2, h⟩ := hd s (interior_subset hs')
      rw [h.deriv]
      linarith
  have hzero : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ R₀ → (γ v (s, 0)).2.re = 0 → s = 0 := by
    intro v hv s hs' h
    refine (hmono v hv).injOn (abs_le.1 hs') ⟨by linarith, by linarith⟩ ?_
    have h0 : γ v (0, 0) = 0 := norm_le_zero_iff.1
      ((hγbound v hv 0 (by simpa using hR)).trans (by simp))
    simp [h, h0]
  have hcase : ∀ v j s, (j = i ∧ ∃ (t : ℝ) (n : ℤ), |t| ≤ R₀ ∧ s = t + n * (2 * π) ∧
      K v j (s, 0) = τ a (γ v (t, 0)) ∧ (2 * η ≤ |t| → K v j (s, 0) = G j (s, 0))) ∨
      (K v j (s, 0) = G j (s, 0) ∧ K v j (s, 0) ∈ Kout) := by
    intro v j s
    obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
    have hred : ∀ w, G j (t + n * (2 * π), w) = G j (t, w) := fun w =>
      apply_add_int (hG.periodic j) n t w
    have hmem : (j = i → R₀ ≤ |t|) → G j (t, 0) ∈ Kout := fun h =>
      mem_iUnion.2 ⟨j, t, ⟨Ioc_subset_Icc_self ht, h⟩, rfl⟩
    by_cases hj : j = i
    · subst hj
      by_cases htR : |t| ≤ R₀
      · refine Or.inl ⟨rfl, t, n, htR, rfl, ?_, fun h => hfar v t 0 n ht h⟩
        rw [apply_add_int (hKper v j), hwin v (t, 0) (by simp; linarith [show R₀ = R / 2 from rfl])]
      · have h := hfar v t 0 n ht (by linarith [lt_of_not_ge htR])
        exact Or.inr ⟨h, by rw [h, hred]; exact hmem fun _ => (lt_of_not_ge htR).le⟩
    · rw [hKne v j hj]
      exact Or.inr ⟨rfl, by rw [hred]; exact hmem fun h => absurd h hj⟩
  have honlyK : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j b s t, K v j (s, 0) = τ b (t, 0) →
      j = i ∧ ∃ n : ℤ, s = n * (2 * π) := by
    intro v hv j b s t h
    rcases hcase v j s with ⟨rfl, t', n, ht', rfl, hval, -⟩ | ⟨hval, -⟩
    · rw [hval] at h
      obtain ⟨-, hz, -⟩ := hτ.injective a b _ _ _ _ h
      exact ⟨rfl, n, by simp [hzero v hv t' ht' ((congrArg Complex.re hz).trans Complex.zero_re)]⟩
    · exact honly j b s t (hval ▸ h)
  have hcores : ∀ v ∈ Icc (0 : ℝ) 1, IsCores (K v) := by
    intro v hv
    have hKs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (K v j) := fun j =>
      (hK j).comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨hKs, hKper v, fun j s => ?_, fun j l s t h => ?_⟩
    · by_cases hj : j = i
      swap
      · rw [hKne v j hj]
        exact hG.mfderiv_bijective j s
      subst hj
      obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
      refine bijective_mfderiv_add_int (hKs j) (hKper v j) (n := -n) ?_
      rw [show t + n * (2 * π) + ((-n : ℤ) : ℝ) * (2 * π) = t by push_cast; ring]
      by_cases htR : |t| < R
      · obtain ⟨E, hE, hEb, -⟩ := hder v hv t htR
        have he' : K v j =ᶠ[𝓝 ((t, 0) : ℝ × ℂ)] τ a ∘ γ v := by
          filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show ‖((t, 0) : ℝ × ℂ)‖ < R by simpa using htR))] with q hq
          exact hwin v q hq
        have hEm : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (γ v) (t, 0) E := by
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact hE.hasMFDerivAt
        rw [he'.mfderiv_eq, mfderiv_comp _ ((hτ.contMDiff a).mdifferentiable (by simp) _)
          hEm.mdifferentiableAt, hEm.mfderiv]
        exact (hτ.mfderiv_bijective a _).comp hEb
      · have hcos : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), cos p.1 < cos (2 * η) := by
          refine (continuous_cos.comp continuous_fst).continuousAt.eventually_lt continuousAt_const ?_
          show cos t < cos (2 * η)
          rw [← cos_abs t]
          exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (abs_le.2 ⟨ht.1.le, ht.2⟩)
            (by linarith [show R₀ = R / 2 from rfl])
        have he' : K v j =ᶠ[𝓝 ((t, 0) : ℝ × ℂ)] G j := by
          filter_upwards [hcos] with p hp'
          obtain ⟨t', n', ht', hp''⟩ := exists_eq_add_int p.1
          rw [show p = (t' + n' * (2 * π), p.2) from Prod.ext hp'' rfl]
          refine hfar v t' p.2 n' ht' (not_lt.1 fun hlt => ?_)
          rw [hp'', cos_add_int_mul_two_pi, ← cos_abs t'] at hp'
          exact lt_irrefl _ (hp'.trans (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hlt))
        rw [he'.mfderiv_eq]
        exact hG.mfderiv_bijective j t
    · have hmoved : ∀ t', |t'| < 2 * η → τ a (γ v (t', 0)) ∉ Kout := fun t' ht' =>
        hρ₀K (mem_ball_zero_iff.2 ((hγbound v hv t' (by linarith [show R₀ = R / 2 from rfl])).trans_lt
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht'.le (by positivity)) hηρ)))
      rcases hcase v j s with ⟨rfl, t₁, n₁, ht₁, rfl, hv₁, hf₁⟩ | ⟨hv₁, hk₁⟩ <;>
        rcases hcase v l t with ⟨hl, t₂, n₂, ht₂, rfl, hv₂, hf₂⟩ | ⟨hv₂, hk₂⟩
      · subst hl
        rw [hv₁, hv₂] at h
        have hz := congrArg Complex.re (hτ.injective a a _ _ _ _ h).2.1
        have := (hmono v hv).injOn (abs_le.1 ht₁) (abs_le.1 ht₂) hz
        exact ⟨rfl, n₁ - n₂, by rw [this]; push_cast; ring⟩
      · rcases lt_or_ge |t₁| (2 * η) with h' | h'
        · exact absurd (hv₁ ▸ h ▸ hk₂) (hmoved t₁ h')
        · rw [hf₁ h', hv₂] at h
          exact hG.injective _ _ _ _ h
      · rcases lt_or_ge |t₂| (2 * η) with h' | h'
        · exact absurd (hv₂ ▸ h.symm ▸ hk₁) (hmoved t₂ h')
        · rw [hf₂ h', hv₁] at h
          exact hG.injective _ _ _ _ h
      · rw [hv₁, hv₂] at h
        exact hG.injective _ _ _ _ h
  refine ⟨K 1, η / 2, hcores 1 (right_mem_Icc.2 zero_le_one), honlyK 1 (right_mem_Icc.2 zero_le_one),
    by positivity, fun s w hs' hw => ?_, ?_⟩
  · have hq : ‖((s, w) : ℝ × ℂ)‖ < R := by
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
      constructor <;> linarith [show R₀ = R / 2 from rfl]
    have h1 : |s / η| ≤ 1 := by
      rw [abs_div, abs_of_pos hη, div_le_one hη]
      linarith
    have h2 : |‖w‖ ^ 2 / η ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [norm_nonneg w]
    rw [hwin 1 _ hq]
    simp [γ, δ₀, ρ, windowCutoff, bump_eq_one h1, bump_eq_one h2, S, straightMap_apply]
  · have hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × ℝ in 𝓝 (v, 0), q.1 ∈ Icc (0 : ℝ) 1 →
        ∃ ζ : ℝ × ℂ, τ a ζ = K q.1 i (q.2, 0) ∧ ‖ζ.2‖ ≤ 1 ∧ (ζ.2.re = 0 → ζ.2 = 0) := by
      intro v _
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (v, 0), |q.2| < min R₀ (1 / (‖D‖ + 2)) :=
        continuous_snd.abs.continuousAt.eventually_lt continuousAt_const
          (by simp only [abs_zero]; positivity)
      filter_upwards [h1] with q hq hv'
      have hqR : |q.2| ≤ R₀ := (hq.trans_le (min_le_left _ _)).le
      have hq1 := hq.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hq1
      refine ⟨γ q.1 (q.2, 0), (hwin q.1 (q.2, 0)
          (by simp; linarith [show R₀ = R / 2 from rfl])).symm,
        (norm_snd_le _).trans ((hγbound q.1 hv' q.2 (by linarith [show R₀ = R / 2 from rfl])).trans
          (by linarith)), fun h => ?_⟩
      rw [hzero q.1 hv' q.2 hqR h]
      exact congrArg Prod.snd (norm_le_zero_iff.1
        ((hγbound q.1 hv' 0 (by simpa using hR)).trans (by simp)))
    have hj := eventually_isGermJoined_pushFamily hτ hK hKper hcores honlyK hloc
    have h0 : K 0 = G := by
      funext j p
      by_cases hj' : j = i
      · simp [K, hj', push_zero hτ isTubeCutoff_unitCutoff]
      · rw [hKne 0 j hj']
    simpa [h0] using hj

end HandleCalculus.Cerf

end

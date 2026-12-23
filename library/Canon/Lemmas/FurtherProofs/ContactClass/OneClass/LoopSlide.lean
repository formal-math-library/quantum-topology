/-
Isotopies inside the pages of an open book that slide a curve of a page along itself.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageHomogeneity

/-!
# Slides along a curve of a page

A piece of an embedded curve in a page is moved along the curve to any other place by an isotopy
that keeps the pages and the curve and moves no point far from the curve.

## Main results

* `FurtherProofs.ContactClass.exists_pagePatch_of_curve`: coordinates of a page in which a curve
  is a line.
* `FurtherProofs.ContactClass.exists_isotopy_slide`: the slide.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Small translations along a line of the plane, cut off near a point. -/
theorem exists_supportedFamily_shift {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ a : ℝ, |a| ≤ ε → ∃ Θ : ℝ → ℝ × ℝ → ℝ × ℝ,
      Manifold.IsSupportedFamily (ball 0 r) Θ ∧ (∀ t p, (Θ t p).2 = p.2) ∧
        ∀ᶠ u : ℝ in 𝓝 0, Θ 1 (u, 0) = (u + a, 0) := by
  obtain ⟨ε, T, hε, hT, hT', hfix, htr, h0⟩ := BumpTranslation.exists_family (0 : ℝ)
    (r := r / 4) (by positivity)
  refine ⟨ε, hε, fun a ha => ?_⟩
  have hΦ : Manifold.IsSupportedFamily (ball 0 r) fun t u => T (t * a) u :=
    ⟨hT.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd), fun u => by simp [h0],
      ⟨fun t u => (T (t * a)).symm u, hT'.comp ((contDiff_fst.mul contDiff_const).prodMk
        contDiff_snd), fun t u => ⟨(T _).symm_apply_apply u, (T _).apply_symm_apply u⟩⟩,
      closedBall 0 (r / 2), isCompact_closedBall _ _, closedBall_subset_ball (half_lt_self hr),
      fun t u hu => hfix _ u fun hu' => hu (ball_subset_closedBall (by
        rwa [show 2 * (r / 4) = r / 2 by ring] at hu'))⟩
  let β : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have h := hΦ.fibre_fst (β := β) (V := ball (0 : ℝ) r) β.contDiff
    (isCompact_closedBall (0 : ℝ) (r / 2)) (closedBall_subset_ball (by linarith)) fun u hu =>
      β.zero_of_le_dist (not_le.1 hu).le
  refine ⟨_, h.mono (ball_prod_same (0 : ℝ) (0 : ℝ) r).le, fun t p => rfl, ?_⟩
  · filter_upwards [closedBall_mem_nhds (0 : ℝ) (show 0 < r / 4 by positivity)] with u hu
    have h1 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    exact Prod.ext (by simp only [h1, one_mul]; exact htr a ha u hu) rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {B : Set M} {π : M → ℂ}

/-- **Coordinates along a curve.**  Near each of its points, a curve of the page of angle `π` is a
line in coordinates of the page. -/
theorem exists_pagePatch_of_curve (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hpage : ∀ u, π (γ u) = -1 ∧ γ u ∉ B) {u₀ : ℝ}
    (hγ' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u₀ (1 : ℝ) ≠ 0) :
    ∃ (f : ℝ × ℝ → M) (r : ℝ), 0 < r ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f (ball 0 r) ∧
      (∀ p ∈ ball 0 r, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p)) ∧ InjOn f (ball 0 r) ∧
      (∀ p ∈ ball 0 r, π (f p) = -1 ∧ f p ∉ B) ∧ ∀ s ∈ Ioo (-r) r, f (s, 0) = γ (u₀ + s) := by
  let U : Set M := Bᶜ ∩ {x | (π x).re < 0}
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt) hB.isOpen_compl
      (isOpen_lt Complex.continuous_re continuous_const)
  have hγU : ∀ u, γ u ∈ U := fun u => ⟨(hpage u).2, by simp [(hpage u).1]⟩
  have hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (π x).im) U := fun x hx =>
    (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x (hsm x hx.1).1).contMDiffWithinAt
  have hx := (hγU u₀).1
  obtain ⟨φ, hφ, hxφ, hφU, hφ0⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hU (hγU u₀)
    hs (mfderiv_im_ne_zero ((hsm _ hx).1.mdifferentiableAt (by simp)) (eventually_of_mem
      (hB.isOpen_compl.mem_nhds hx) fun y hy => (hsm y hy).2.1) (hsm _ hx).2.2 (hpage u₀).1)
  have hφs := contMDiffOn_of_mem_maximalAtlas hφ
  have hφs' := contMDiffOn_symm_of_mem_maximalAtlas hφ
  have hφm : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hφs.mdifferentiableOn (by simp), hφs'.mdifferentiableOn (by simp)⟩
  -- the curve in the chart
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => φ (γ (u₀ + s))
  have hcs : ∀ᶠ s in 𝓝 (0 : ℝ), γ (u₀ + s) ∈ φ.source := by
    have h : ContinuousAt (fun s => γ (u₀ + s)) 0 := (hγ.continuous.comp (by fun_prop)).continuousAt
    exact h.eventually (φ.open_source.mem_nhds (by simpa using hxφ))
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ c s ∧ c s 0 = 0 := by
    filter_upwards [hcs] with s hs
    refine ⟨contMDiffAt_iff_contDiffAt.1 (((hφs.contMDiffAt (φ.open_source.mem_nhds hs)).comp s
      (hγ.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt)), ?_⟩
    exact (hφ0 _ hs).trans (by simp [(hpage _).1])
  obtain ⟨v, hv⟩ : ∃ v, v = deriv c 0 := ⟨_, rfl⟩
  have hcd : HasDerivAt c v 0 := by
    rw [hv]
    exact (hc.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
  have hv0 : v 0 = 0 := by
    have h1 : HasDerivAt (fun s => c s 0) (v 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hcd
    exact h1.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs => hs.2))
  have hvne : v ≠ 0 := fun h0 => by
    refine hγ' (hφm.mfderiv_injective hxφ ?_)
    have h1 := mfderiv_comp_apply (g := φ) (f := γ) u₀
      ((hφs.contMDiffAt (φ.open_source.mem_nhds hxφ)).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h1
    have h2 : deriv (φ ∘ γ) u₀ = 0 := by
      rw [← h0, hv, show c = fun s => (φ ∘ γ) (u₀ + s) from rfl, deriv_comp_const_add, add_zero]
    exact h1.symm.trans (h2.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) φ (γ u₀))).symm)
  let n : EuclideanSpace ℝ (Fin 3) := !₂[0, -v 2, v 1]
  let κ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => c p.1 + p.2 • n
  have hκs : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ κ p ∧ κ p 0 = 0 := by
    filter_upwards [continuousAt_fst.eventually hc] with p hp
    exact ⟨(hp.1.comp p contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const), by
      simp [κ, n, hp.2]⟩
  have hκd : HasFDerivAt κ ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n) 0 := by
    refine HasFDerivAt.add ?_ ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n).hasFDerivAt
    exact (HasFDerivAt.comp (g := c) (f := Prod.fst) (0 : ℝ × ℝ) hcd.hasFDerivAt
      hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
  have hκi : Injective (fderiv ℝ κ 0) := by
    rw [hκd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h1 : p.1 * v 1 - p.2 * v 2 = 0 := by simpa [n, sub_eq_add_neg] using congrArg (· 1) hp
    have h2 : p.1 * v 2 + p.2 * v 1 = 0 := by simpa [n] using congrArg (· 2) hp
    have h3 : v 1 ^ 2 + v 2 ^ 2 ≠ 0 := fun h3 => hvne (by
      ext i
      fin_cases i
      exacts [hv0, by simp; nlinarith, by simp; nlinarith])
    exact Prod.ext ((mul_eq_zero.1 (by linear_combination v 1 * h1 + v 2 * h2 :
      p.1 * (v 1 ^ 2 + v 2 ^ 2) = 0)).resolve_right h3) ((mul_eq_zero.1 (by
        linear_combination v 1 * h2 - v 2 * h1 :
          p.2 * (v 1 ^ 2 + v 2 ^ 2) = 0)).resolve_right h3)
  have hκi' : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Injective (fderiv ℝ κ p) :=
    (hκs.self_of_nhds.1.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds hκi)
  obtain ⟨V, hV, hVi⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
    (J := 𝓘(ℝ, ℝ × ℝ)) (I := 𝓡 3) (x := κ) (c := 0)
    (hκs.self_of_nhds.1.contMDiffAt.of_le (by simp)) (by rwa [mfderiv_eq_fderiv])
  have hκ0 : κ 0 = φ (γ u₀) := by simp [κ, c]
  have hκt : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), κ p ∈ φ.target :=
    hκs.self_of_nhds.1.continuousAt.eventually (φ.open_target.mem_nhds (by
      rw [hκ0]
      exact φ.map_source hxφ))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hκs.and (hκi'.and (hκt.and
    ((eventually_mem_set.2 hV).and (continuousAt_fst.eventually hcs)))))
  have hmem : ∀ p ∈ ball (0 : ℝ × ℝ) r, φ.symm (κ p) ∈ U := fun p hp =>
    hφU (φ.map_target (h p hp).2.2.1)
  have hfs : ∀ p ∈ ball (0 : ℝ × ℝ) r,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p => φ.symm (κ p)) p := fun p hp =>
    (hφs'.contMDiffAt (φ.open_target.mem_nhds (h p hp).2.2.1)).comp p (h p hp).1.1.contMDiffAt
  refine ⟨fun p => φ.symm (κ p), r, hr, fun p hp => (hfs p hp).contMDiffWithinAt, fun p hp => ?_,
    fun p hp q hq hpq => hVi (h p hp).2.2.2.1 (h q hq).2.2.2.1
      (φ.symm.injOn (h p hp).2.2.1 (h q hq).2.2.1 hpq), fun p hp => ?_, fun s hs => ?_⟩
  · have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (g := φ.symm) (f := κ) p
      ((hφs'.contMDiffAt (φ.open_target.mem_nhds (h p hp).2.2.1)).mdifferentiableAt (by simp))
      ((h p hp).1.1.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    refine (congrArg DFunLike.coe h1).symm ▸ ?_
    exact (hφm.symm.mfderiv_injective (h p hp).2.2.1).comp (h p hp).2.1
  · have h1 := hmem p hp
    have h2 : (π (φ.symm (κ p))).im = 0 := by
      rw [← hφ0 _ (φ.map_target (h p hp).2.2.1), φ.right_inv (h p hp).2.2.1]
      exact (h p hp).1.2
    refine ⟨Complex.ext ?_ (by simpa using h2), h1.1⟩
    have h3 := (hsm _ h1.1).2.1
    rw [← Complex.re_add_im (π (φ.symm (κ p))), h2, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg h1.2] at h3
    simp only [Complex.neg_re, Complex.one_re]
    exact le_antisymm (le_neg.2 h3.ge) (neg_le.2 h3.le)
  · have h1 : ((s, 0) : ℝ × ℝ) ∈ ball 0 r := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using abs_lt.2 hs, by simpa using hr⟩
    simp only [κ, zero_smul, add_zero]
    exact φ.left_inv (h _ h1).2.2.2.2

variable [T2Space M] [CompactSpace M]

/-- **Slides.**  A piece of an embedded curve in the page of angle `π` is moved along the curve to
another place by an isotopy that keeps the pages and rests far from the way. -/
theorem exists_isotopy_slide (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hγ' : ∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ) ≠ 0) (hpage : ∀ u, π (γ u) = -1 ∧ γ u ∉ B)
    (hinj : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ u = γ v → u = v) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) {N : Set M} (hN : IsOpen N)
    (hγN : ∀ u ∈ uIcc a b, γ u ∈ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N, ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧ ψ 1 '' (γ '' Icc 0 1) = γ '' Icc 0 1 ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), ψ 1 (γ (a + u)) = γ (b + u) := by
  refine isPreconnected_uIcc.induction₂' (s := uIcc a b) (fun a b => ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
    Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ∀ x ∉ N, ψ t x = x) ∧
      (∀ t, ∀ x ∈ B, ψ t x = x) ∧ (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧
      ψ 1 '' (γ '' Icc 0 1) = γ '' Icc 0 1 ∧ ∀ᶠ u in 𝓝 (0 : ℝ), ψ 1 (γ (a + u)) = γ (b + u))
    (fun x hx => ?_) ?_ left_mem_uIcc right_mem_uIcc
  · have hx1 : x ∈ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset ha hb hx
    obtain ⟨f, r₀, hr₀, hf, hf', hi, hfp, hfγ⟩ := exists_pagePatch_of_curve hB hsm hγ hpage (hγ' x)
    obtain ⟨r, ⟨hr, hrr⟩, hr0, hr1⟩ : ∃ r ∈ Ioo 0 r₀, r < x ∧ r < 1 - x := by
      obtain ⟨r, hr, h⟩ := exists_between (lt_min hr₀ (lt_min hx1.1 (sub_pos.2 hx1.2)))
      rw [lt_min_iff, lt_min_iff] at h
      exact ⟨r, ⟨hr, h.1⟩, h.2⟩
    -- near the point there is no other piece of the curve
    let N' : Set M := N ∩ (γ '' (Icc 0 1 \ Ioo (x - r) (x + r)))ᶜ
    have hN' : IsOpen N' := hN.inter
      ((isCompact_Icc.diff isOpen_Ioo).image hγ.continuous).isClosed.isOpen_compl
    have hxN' : f 0 ∈ N' := by
      rw [show f 0 = γ x from (hfγ 0 ⟨neg_neg_of_pos hr₀, hr₀⟩).trans (congrArg γ (add_zero x))]
      refine ⟨hγN x hx, ?_⟩
      rintro ⟨v, ⟨hv, hv'⟩, hvx⟩
      exact hv' (hinj x hx1 v hv hvx.symm ▸ ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩)
    have hfc : ContinuousAt f 0 := (hf.continuousOn.continuousAt (ball_mem_nhds 0 hr₀))
    obtain ⟨r', hr', hfr⟩ := Metric.eventually_nhds_iff_ball.1
      ((hfc.tendsto.eventually_mem (hN'.mem_nhds hxN')).and
        (eventually_mem_set.2 (ball_mem_nhds (0 : ℝ × ℝ) hr)))
    have hmem : ∀ s ∈ Ioo (-r) r, ((s, 0) : ℝ × ℝ) ∈ ball 0 r₀ ∧ f (s, 0) = γ (x + s) ∧
        x + s ∈ Icc (0 : ℝ) 1 := fun s hs => by
      have h1 : s ∈ Ioo (-r₀) r₀ := ⟨(neg_le_neg hrr.le).trans_lt hs.1, hs.2.trans_le hrr.le⟩
      refine ⟨?_, hfγ s h1, neg_le_iff_add_nonneg.1 ((neg_le.2 hs.1.le).trans hr0.le),
          le_sub_iff_add_le'.1 (hs.2.le.trans hr1.le)⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using abs_lt.2 h1, by simpa using hr₀⟩
    have hΓ : ∀ v ∈ Icc (0 : ℝ) 1, γ v ∈ N' → v - x ∈ Ioo (-r) r := fun v hv hvN => by
      by_contra h
      exact hvN.2 ⟨v, ⟨hv, fun h' => h ⟨lt_sub_iff_add_lt'.2 h'.1, sub_lt_iff_lt_add'.2 h'.2⟩⟩, rfl⟩
    have hline : ∀ {g : ℝ → ℝ × ℝ → ℝ × ℝ}, Manifold.IsSupportedFamily (ball 0 r') g →
        (∀ t p, (g t p).2 = p.2) → ∀ s ∈ Ioo (-r) r, ∃ s' ∈ Ioo (-r) r, g 1 (s, 0) = (s', 0) :=
      fun {g} hg hg2 s hs => by
        by_cases hp : ((s, 0) : ℝ × ℝ) ∈ ball 0 r'
        · have h1 := (hfr _ (hg.mapsTo 1 hp)).2
          rw [mem_ball, Prod.dist_eq, max_lt_iff] at h1
          exact ⟨_, abs_lt.1 (by simpa using h1.1), Prod.ext rfl (hg2 1 _)⟩
        · exact ⟨s, hs, hg.eq_of_notMem 1 hp⟩
    have key : ∀ {Θ : ℝ → ℝ × ℝ → ℝ × ℝ}, Manifold.IsSupportedFamily (ball 0 r') Θ →
        (∀ t p, (Θ t p).2 = p.2) → ∀ c ∈ Ioo (-r) r, ∀ d ∈ Ioo (-r) r,
        (∀ᶠ u : ℝ in 𝓝 0, Θ 1 (c + u, 0) = (d + u, 0)) → ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
          Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ∀ x ∉ N, ψ t x = x) ∧
          (∀ t, ∀ x ∈ B, ψ t x = x) ∧ (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧
          ψ 1 '' (γ '' Icc 0 1) = γ '' Icc 0 1 ∧
          ∀ᶠ u in 𝓝 (0 : ℝ), ψ 1 (γ (x + c + u)) = γ (x + d + u) := by
      intro Θ hΘ hΘ2 c hc d hd hcd
      obtain ⟨C, hC, hCr, hΘC⟩ := hΘ.2.2.2
      obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_isotopy_of_page hB hsm (ι := Unit)
        (f := fun _ => f) isOpen_ball (fun _ => hf) (fun _ => hf') (fun _ => hi) (fun _ => hfp)
        (fun i j h => absurd (Subsingleton.elim i j) h) hC
        (fun p hp => ball_subset_ball hrr.le (hfr p (hCr hp)).2) hΘ.1 hΘ.2.1 hΘ.bijective
        hΘ.bijective_fderiv hΘC hN' fun _ => image_subset_iff.2 fun p hp => (hfr p (hCr hp)).1
      obtain ⟨g, hg, hgΘ⟩ := hΘ.exists_inverse
      have hg2 : ∀ t p, (g t p).2 = p.2 := fun t p => by
        rw [← hΘ2 t, (hgΘ t p).2]
      refine ⟨ψ, h1, fun t x hx => h2 t x fun hx' => hx hx'.1, h3, h4, Subset.antisymm ?_ ?_, ?_⟩
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        by_cases hvN : γ v ∈ N'
        · have h6 := hΓ v hv hvN
          obtain ⟨s, hs, h7⟩ := hline hΘ hΘ2 _ h6
          refine ⟨x + s, (hmem s hs).2.2, ?_⟩
          rw [← (hmem s hs).2.1, ← h7, ← h5 () _ (hmem _ h6).1, (hmem _ h6).2.1, add_sub_cancel]
        · exact ⟨v, hv, (h2 1 _ hvN).symm⟩
      · rintro _ ⟨v, hv, rfl⟩
        by_cases hvN : γ v ∈ N'
        · have h6 := hΓ v hv hvN
          obtain ⟨s, hs, h7⟩ := hline hg hg2 _ h6
          refine ⟨_, ⟨x + s, (hmem s hs).2.2, rfl⟩, ?_⟩
          rw [← (hmem s hs).2.1, h5 () _ (hmem s hs).1, ← h7, (hgΘ 1 _).2, (hmem _ h6).2.1,
            add_sub_cancel]
        · exact ⟨_, ⟨v, hv, rfl⟩, h2 1 _ hvN⟩
      · have hcont : ∀ c ∈ Ioo (-r) r, ∀ᶠ u in 𝓝 (0 : ℝ), c + u ∈ Ioo (-r) r := fun c hc =>
          (continuous_const.add continuous_id).continuousAt.eventually
            (isOpen_Ioo.mem_nhds (by simpa using hc))
        filter_upwards [hcd, hcont c hc, hcont d hd] with u hu huc hud
        rw [add_assoc, ← (hmem _ huc).2.1, h5 () _ (hmem _ huc).1, hu, (hmem _ hud).2.1, add_assoc]
    obtain ⟨ε, hε, hshift⟩ := exists_supportedFamily_shift hr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hε),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy hyr
    rw [mem_ball, Real.dist_eq] at hyr
    obtain ⟨Θ, hΘ, hΘ2, hΘu⟩ := hshift (y - x) hy
    obtain ⟨g, hg, hgΘ⟩ := hΘ.exists_inverse
    constructor
    · simpa using key hΘ hΘ2 0 ⟨neg_neg_of_pos hr, hr⟩ (y - x) (abs_lt.1 hyr)
        (hΘu.mono fun u hu => by rw [zero_add, hu, add_comm])
    · simpa using key hg (fun t p => by rw [← hΘ2 t, (hgΘ t p).2]) (y - x) (abs_lt.1 hyr) 0
        ⟨neg_neg_of_pos hr, hr⟩ (hΘu.mono fun u hu => by
          rw [zero_add, add_comm, ← hu, (hgΘ 1 _).1])
  · rintro a b c - - - ⟨ψ, ⟨hψ, hψ0, -⟩, hψN, hψB, hψπ, hψΓ, hψγ⟩
      ⟨φ, ⟨hφ, hφ0, -⟩, hφN, hφB, hφπ, hφΓ, hφγ⟩
    refine ⟨fun t => (ψ t).trans (φ t), ⟨hφ.comp (contMDiff_fst.prodMk hψ), ?_, univ,
      isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x hx => ?_, fun t x hx => ?_,
      fun t x hx => ?_, ?_, ?_⟩
    · show (ψ 0).trans (φ 0) = _
      rw [hψ0, hφ0]
      rfl
    · simp [hψN t x hx, hφN t x hx]
    · simp [hψB t x hx, hφB t x hx]
    · obtain ⟨h1, h2⟩ := hψπ t x hx
      obtain ⟨h3, h4⟩ := hφπ t _ h1
      exact ⟨h3, h4.trans h2⟩
    · show (φ 1 ∘ ψ 1) '' _ = _
      rw [image_comp, hψΓ, hφΓ]
    · filter_upwards [hψγ, hφγ] with u hu hu'
      exact (congrArg (φ 1) hu).trans hu'

end FurtherProofs.ContactClass

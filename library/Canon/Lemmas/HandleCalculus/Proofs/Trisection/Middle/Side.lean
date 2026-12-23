/-
A side in a three-manifold with given germ near the cores of tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Surgery
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Level

/-!
# A side in normal form near the cores

For tubes in a connected closed oriented three-manifold and a factor `B` there are a number `A`
and a smooth function which is `B ‖squash w‖² - A` near the cores, has zero for a regular value
and off the cores only non-degenerate low critical points below it, and cuts out a good side of the
closed tubes of radius `3 / 4`; a compact connected set below zero holds the cores and these
points.

## Main results

* `HandleCalculus.IsTubeFun.exists_rotated`: the sum with the function of the rotated tubes.
* `HandleCalculus.Trisect.exists_prescribed_splitting`: a splitting by a Morse function.
* `HandleCalculus.Trisect.exists_tubedSide`: the side.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

namespace HandleCalculus

/-- The mean of a function of tubes and one of the tubes turned by a half turn does not depend on
the angle. -/
theorem IsTubeFun.exists_rotated {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {m : ℕ} {T : Fin m → ℝ × ℂ → N} {ρ : ℝ} {g : N → ℝ} (hT : IsTubes T)
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) (hg : IsTubeFun T ρ g) :
    ∃ G : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ (∀ x, 0 ≤ G x) ∧
      ∀ l s w, ‖w‖ < 1 → G (T l (s, w)) = ‖w‖ ^ 2 + 1 - coreProfile (‖w‖ ^ 2) := by
  set T' : Fin m → ℝ × ℂ → N := fun l p => T l (p.1 + π, p.2)
  have hT' : IsTubes T' := by
    refine ⟨fun l => ?_, fun l t w => ?_, fun l p => ?_, fun i j s t w w' e => ?_⟩
    · exact (hT.contMDiff l).comp (contMDiff_prod_of_contDiff
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))
    · show T l (t + 2 * π + π, w) = T l (t + π, w)
      rw [show t + 2 * π + π = t + π + 2 * π by ring, hT.periodic]
    · refine bijective_mfderiv_comp_prod (Ψ := fun p : ℝ × ℂ => (p.1 + π, p.2)) (hT.contMDiff l)
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd) (hT.mfderiv_bijective l _) ?_
      rw [show (fun p : ℝ × ℂ => (p.1 + π, p.2)) = fun p => p + ((π : ℝ), (0 : ℂ)) from
        funext fun p => by simp [Prod.ext_iff], fderiv_add_const, fderiv_fun_id]
      exact bijective_id
    · obtain ⟨h1, h2, k, hk⟩ := hT.injective _ _ _ _ _ _ e
      exact ⟨h1, h2, k, by linarith⟩
  obtain ⟨g', hg'⟩ := exists_isTubeFun hT' hρ
  have hcover : ∀ x, (∀ l s w, ‖w‖ < 1 → T l (s, w) ≠ x) → 0 < g' x := fun x h =>
    hg'.pos_outside x fun l s w hw => h l _ w hw
  have hgerm : ∀ l s w, ‖w‖ < 1 → g (T l (s, w)) + g' (T l (s, w)) =
      2 * (‖w‖ ^ 2 - ρ ^ 2 - coreProfile (‖w‖ ^ 2)) := fun l s w hw => by
    have e := hg'.eq_germ l (s - π) w hw
    rw [show T' l (s - π, w) = T l (s, w) by simp [T']] at e
    rw [hg.eq_germ l s w hw, e]
    simp only [tubeGerm, Real.cos_sub_pi]
    ring
  refine ⟨fun x => (g x + g' x) / 2 + ρ ^ 2 + 1,
    (((hg.contMDiff.add hg'.contMDiff).div_const 2).add contMDiff_const).add contMDiff_const,
    fun x => ?_, fun l s w hw => ?_⟩
  · by_cases h : ∃ l s w, ‖w‖ < 1 ∧ T l (s, w) = x
    · obtain ⟨l, s, w, hw, rfl⟩ := h
      have := hgerm l s w hw
      have : coreProfile (‖w‖ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
      nlinarith [sq_nonneg ‖w‖]
    · push Not at h
      have := hg.pos_outside x h
      have := hcover x h
      nlinarith [sq_nonneg ρ]
  · have := hgerm l s w hw
    linarith

namespace Trisect

variable {N : ClosedOrientedManifold 3}

/-- The second derivative of an affine change. -/
theorem chartHessian_affine {f g : N.carrier → ℝ} {p : N.carrier} {a c : ℝ}
    (hg : g =ᶠ[𝓝 p] fun x => a + c * f x) :
    chartHessian (𝓡 3) g p = c • chartHessian (𝓡 3) f p := by
  rw [chartHessian_congr_of_eventuallyEq hg, chartHessian, chartHessian]
  have e' : fderiv ℝ ((fun z => a + c * f z) ∘ (extChartAt (𝓡 3) p).symm) =
      c • fderiv ℝ (f ∘ (extChartAt (𝓡 3) p).symm) := by
    funext y
    rw [show (fun z => a + c * f z) ∘ (extChartAt (𝓡 3) p).symm =
      fun z => a + (c • (f ∘ (extChartAt (𝓡 3) p).symm)) z from rfl, fderiv_const_add]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) c) y
  rw [e']
  exact congrFun (fderiv_const_smul_field (f := fderiv ℝ (f ∘ (extChartAt (𝓡 3) p).symm)) c) _

/-- The cut of a splitting may be taken to be a Morse function with the same pseudo-gradient and
the same critical points, which are low where it is negative. -/
theorem exists_prescribed_splitting {f k : N.carrier → ℝ}
    {X : N.carrier → EuclideanSpace ℝ (Fin 3)} (hf : IsMorseFunction (𝓡 3) f)
    (hs : IsSplitting f X k) :
    ∃ g, IsMorseFunction (𝓡 3) g ∧ IsPseudoGradient g X ∧ IsSplitting f X g ∧
      (∀ p, IsCriticalPoint (𝓡 3) g p ↔ IsCriticalPoint (𝓡 3) f p) ∧
      ∀ p, IsCriticalPoint (𝓡 3) g p → g p < 0 → IsLowCritical g p := by
  have hX := hs.pseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  replace hR : ∀ x, |f x| ≤ R := fun x => hR x trivial
  set v : N.carrier → ℝ := fun p => if k p < 0 then f p - (R + 1) else f p + (R + 1)
  have hv : ∀ x a b, IsCriticalPoint (𝓡 3) f a → IsCriticalPoint (𝓡 3) f b → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → v a < v b := by
    intro x a b ha hb hab h1 h2
    have hnc : ¬IsCriticalPoint (𝓡 3) f x := fun hc => hab <| by
      have e : ∀ t, φ t x = x := fun t =>
        hφ.eq_self_of_field_eq_zero hX.contMDiff_field (hX.eq_zero x hc) t
      simp only [e, tendsto_const_nhds_iff] at h1 h2
      exact h1.symm.trans h2
    have hsm := hX.strictMono_height hφ hf.1 hnc
    have hlt : f a < f b := by
      have e1 : f a ≤ f (φ 0 x) := le_of_tendsto ((hf.1.continuous.tendsto a).comp h1)
        (by filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using hsm.monotone ht)
      have e2 : f (φ 1 x) ≤ f b := ge_of_tendsto ((hf.1.continuous.tendsto b).comp h2)
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using hsm.monotone ht)
      exact (e1.trans_lt (hsm one_pos)).trans_le e2
    simp only [v]
    split_ifs with ka kb kb
    · linarith
    · linarith [hR a, hR b, abs_nonneg (f a)]
    · exfalso
      have hkc := hs.cut.contMDiff.continuous
      have hka : 0 < k a := (hs.cut.ne_zero_of_field_eq_zero
        (hX.eq_zero a ha)).lt_or_gt.resolve_left ka
      obtain ⟨s, hs', hs0⟩ := ((((hkc.tendsto a).comp h1).eventually
        (eventually_gt_nhds hka)).and (eventually_lt_atBot 0)).exists
      obtain ⟨t, ht, ht0⟩ := ((((hkc.tendsto b).comp h2).eventually
        (eventually_lt_nhds kb)).and (eventually_gt_atTop 0)).exists
      exact lt_asymm ht (hs.cut.pos_of_lt hφ (le_of_lt hs') (hs0.trans ht0))
    · linarith
  obtain ⟨g, hg, hgX, hiff, ε, hε, hgerm⟩ := exists_prescribed_criticalValues hf hX hφ v hv
  have hvne : ∀ p, g p = v p → (g p < 0 ↔ k p < 0) ∧ g p ≠ 0 := fun p hp => by
    have := abs_le.1 (hR p)
    rw [hp]
    simp only [v]
    split_ifs with hk
    · exact ⟨iff_of_true (by linarith) hk, by linarith⟩
    · exact ⟨iff_of_false (by linarith) hk, by linarith⟩
  refine ⟨g, hg, hgX, ⟨hX, ⟨hg.1, fun x hx => hgX.pos x fun hc =>
    (hvne x (hgerm x ((hiff x).1 hc)).1).2 hx⟩,
    fun p hp => (hvne p (hgerm p hp).1).1.trans (hs.neg_iff p hp)⟩, hiff, fun p hp hneg => ?_⟩
  have hpf := (hiff p).1 hp
  obtain ⟨-, L, hL⟩ := (hs.neg_iff p hpf).1 ((hvne p (hgerm p hpf).1).1.1 hneg)
  refine ⟨hp, L, fun u hu => ?_⟩
  rw [chartHessian_affine (f := f) (a := v p - ε * f p) (c := ε)
    ((hgerm p hpf).2.trans (Eventually.of_forall fun x => by ring))]
  exact mul_pos hε (hL u hu)

variable [ConnectedSpace N.carrier] {m : ℕ} {T : Fin m → ℝ × ℂ → N.carrier} {g : N.carrier → ℝ}

/-- **A side in normal form near the cores**, cutting out a good side of the tubes, with regular
level zero and a compact connected set below it holding the cores and the critical points there. -/
theorem exists_tubedSide (hT : IsTubes T) (hg : IsTubeFun T (3 / 4) g) {B : ℝ} (hB : 0 < B) :
    ∃ (A : ℝ) (u : N.carrier → ℝ) (K : Set N.carrier), 0 < A ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      IsGoodSide g (tubeDomain T (3 / 4)) {q | u q < 0} ∧
      (∀ q, IsCriticalPoint (𝓡 3) u q → u q ≠ 0) ∧
      (∀ l s w, ‖w‖ ^ 2 ≤ 1 / 8 → u (T l (s, w)) = B * ‖squash w‖ ^ 2 - A) ∧
      (∀ q, IsCriticalPoint (𝓡 3) u q → u q < 0 → (∀ l s, T l (s, 0) ≠ q) →
        IsNondegenerateCriticalPoint (𝓡 3) u q ∧ IsLowCritical u q) ∧
      IsCompact K ∧ IsConnected K ∧ K ⊆ {q | u q < 0} ∧ (∀ l s, T l (s, 0) ∈ K) ∧
      ∀ q, IsCriticalPoint (𝓡 3) u q → u q < 0 → q ∈ K := by
  have hρ : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgd := hg.isGoodDomain hT hρ
  obtain ⟨f, hf, hfg⟩ := hgd.exists_isMorseFunction
  obtain ⟨-, X, k, hs₀, rfl⟩ := hf.exists_isSplittingSet
  obtain ⟨g₁, hg₁, hg₁X, hs₁, hiff, hlow₁⟩ := exists_prescribed_splitting hf hs₀
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs₁.pseudoGradient.contMDiff_field
  obtain ⟨s₀, hs, hN⟩ := hgd.exists_subset_low hf hfg hs₁ hφ
  have hfX := hs₁.pseudoGradient
  set ν : N.carrier → ℝ := fun x => g₁ (φ s₀ x)
  have hνs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ν := hs.cut.contMDiff
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ s₀) x := fun x =>
    hφ.isLocalDiffeomorph_time s₀ x
  have hfix : ∀ p, IsCriticalPoint (𝓡 3) f p → ∀ t, φ t p = p := fun p hp t =>
    hφ.eq_self_of_field_eq_zero hfX.contMDiff_field (hfX.eq_zero p hp) t
  have hνc : ∀ x, IsCriticalPoint (𝓡 3) ν x ↔ IsCriticalPoint (𝓡 3) f x := fun x => by
    show IsCriticalPoint (𝓡 3) (g₁ ∘ φ s₀) x ↔ _
    rw [isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hloc x)
      (hg₁.1.mdifferentiableAt (by simp)), hiff]
    refine ⟨fun h => ?_, fun h => by rwa [hfix x h]⟩
    have := hfix _ h (-s₀)
    rw [hφ.neg_apply] at this
    rwa [← this] at h
  have hνnd : ∀ x, IsCriticalPoint (𝓡 3) ν x → IsNondegenerateCriticalPoint (𝓡 3) ν x := by
    intro x hx
    have hc : IsCriticalPoint (𝓡 3) g₁ (φ s₀ x) :=
      (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hloc x)
        (hg₁.1.mdifferentiableAt (by simp))).1 hx
    obtain ⟨-, h2, -, hnd⟩ := hg₁.2 _ hc
    let e := (hloc x).mfderivToContinuousLinearEquiv (by simp)
    have he : ∀ v, e v = mfderiv (𝓡 3) (𝓡 3) (φ s₀) x v := fun v =>
      DFunLike.congr_fun
        (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hloc x) (by simp)) v
    refine ⟨BoundarylessManifold.isInteriorPoint, (hνs x).of_le (WithTop.coe_le_coe.2 le_top), hx,
      fun a ha => e.injective ((hnd _ fun b => ?_).trans e.map_zero.symm)⟩
    have hb := ha (e.symm b)
    replace hb := (chartHessian_comp_isLocalDiffeomorphAt (hloc x)
      BoundarylessManifold.isInteriorPoint h2 hc a (e.symm b)).symm.trans hb
    exact (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin 3) => chartHessian (𝓡 3) g₁ (φ s₀ x) p q)
      (he a) ((he (e.symm b)).symm.trans (e.apply_symm_apply b)).symm).trans hb
  obtain ⟨G, hG, hG0, hGe⟩ := hg.exists_rotated hT hρ
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hνs.continuous.continuousOn
  replace hR : ∀ x, |ν x| ≤ R := fun x => hR x trivial
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (Classical.arbitrary N.carrier))
  set A : ℝ := B + R + 1
  set P : N.carrier → ℝ := fun x => B * (G x / (1 + G x)) - A
  set χ : N.carrier → ℝ := fun x => Real.smoothTransition ((g x + (9 / 16 - 3 / 10)) * 5)
  have hPs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P :=
    (contMDiff_const.mul (hG.div₀ (contMDiff_const.add hG) fun x (h : 1 + G x = 0) => by
      linarith [hG0 x])).sub contMDiff_const
  have hχs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((hg.contMDiff.add contMDiff_const).mul contMDiff_const)
  have hPlt : ∀ x, P x < ν x ∧ P x < 0 := fun x => by
    have h1 : G x / (1 + G x) ≤ 1 := (div_le_one (by linarith [hG0 x])).2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    have := abs_le.1 (hR x)
    constructor <;> simp only [P, A] <;> linarith
  set u : N.carrier → ℝ := fun x => P x + χ x * (ν x - P x) with hu_def
  have hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hPs.add (hχs.mul (hνs.sub hPs))
  have hout : ∀ x, -(1 / 16) < g x → u =ᶠ[𝓝 x] ν := fun x hx => by
    filter_upwards [(hg.contMDiff.continuous.tendsto x).eventually (eventually_gt_nhds hx)]
      with y hy
    have : χ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [hu_def, this]
  have hsub : {q | u q < 0} = {q | ν q < 0} := by
    ext q
    show u q < 0 ↔ ν q < 0
    rcases le_or_gt (g q) 0 with hle | hgt
    · have hq : ν q < 0 := hN q (hgd.eq_sublevel.symm.subset hle)
      refine iff_of_true ?_ hq
      have h0 : 0 ≤ χ q := Real.smoothTransition.nonneg _
      have h1 : χ q ≤ 1 := Real.smoothTransition.le_one _
      have := (hPlt q).2
      show P q + χ q * (ν q - P q) < 0
      rcases h1.eq_or_lt with e | e
      · rw [e]; linarith
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 e) this,
          mul_nonpos_of_nonneg_of_nonpos h0 hq.le]
    · rw [(hout q (by linarith)).eq_of_nhds]
  -- off the cores there are no critical points deep in the tubes
  have hdeep : ∀ x, g x ≤ -(1 / 16) → IsCriticalPoint (𝓡 3) u x → ∃ l s, T l (s, 0) = x := by
    intro x hx hc
    have hxN : x ∈ tubeDomain T (3 / 4) := hgd.eq_sublevel.symm.subset (show g x ≤ 0 by linarith)
    obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxN
    have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hρ.2
    refine ⟨l, s, ?_⟩
    by_contra hne
    have hw0 : w ≠ 0 := fun e => hne (by rw [e])
    rcases lt_or_ge (‖w‖ ^ 2) (3 / 10) with hsmall | hbig
    · -- along the radius
      set γ : ℝ → N.carrier := fun r => T l (s, (1 + r) • w)
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 :=
        ((hT.contMDiff l).mdifferentiableAt (by simp)).comp (0 : ℝ)
          (mdifferentiableAt_const.prodMk ((by fun_prop :
            ContDiff ℝ ∞ fun r : ℝ => (1 + r) • w).contMDiff.mdifferentiableAt (by simp)))
      have hev : ∀ᶠ r : ℝ in 𝓝 0, u (γ r) =
          B * (((1 + r) ^ 2 * ‖w‖ ^ 2 + 1 - coreProfile ((1 + r) ^ 2 * ‖w‖ ^ 2)) /
            (1 + ((1 + r) ^ 2 * ‖w‖ ^ 2 + 1 - coreProfile ((1 + r) ^ 2 * ‖w‖ ^ 2)))) - A := by
        filter_upwards [((by fun_prop : Continuous fun r : ℝ => (1 + r) ^ 2 * ‖w‖ ^ 2).tendsto'
          0 (‖w‖ ^ 2) (by simp)).eventually (eventually_lt_nhds hsmall)] with r hr
        have e : ‖(1 + r) • w‖ ^ 2 = (1 + r) ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have hr1 : ‖(1 + r) • w‖ < 1 := by
          nlinarith [norm_nonneg ((1 + r) • w)]
        have hχ : χ (γ r) = 0 := by
          refine Real.smoothTransition.zero_of_nonpos ?_
          have := tubeGerm_le (3 / 4) (s, (1 + r) • w)
          rw [hg.eq_germ l s _ hr1]
          nlinarith
        simp only [hu_def, hχ, zero_mul, add_zero, P, γ, hGe l s _ hr1, e]
      have hzero : HasDerivAt (fun r => u (γ r)) 0 0 := by
        have h := (hus.mdifferentiableAt (by simp) (x := γ 0)).hasMFDerivAt
        have hγ0 : γ 0 = T l (s, w) := by simp [γ]
        rw [hγ0, hc.2, ← hγ0] at h
        have := (h.comp (0 : ℝ) hγ.hasMFDerivAt)
        rw [ContinuousLinearMap.zero_comp] at this
        have h' : HasFDerivAt (fun r => u (γ r)) (0 : ℝ →L[ℝ] ℝ) 0 :=
          hasMFDerivAt_iff_hasFDerivAt.1 this
        simpa using h'.hasDerivAt
      set V := ‖w‖ ^ 2
      have hv : HasDerivAt (fun r : ℝ => (1 + r) ^ 2 * V) (2 * V) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const V
      have hp : HasDerivAt (fun r : ℝ => coreProfile ((1 + r) ^ 2 * V))
          (deriv coreProfile V * (2 * V)) 0 :=
        ((contDiff_coreProfile.differentiable (by simp)) _).hasDerivAt.comp_of_eq 0 hv (by simp)
      have hp0 : deriv coreProfile V ≤ 0 :=
        (show Antitone coreProfile from fun a b hab =>
          Real.smoothTransition.monotone (by linarith)).deriv_nonpos
      have hW := (hv.add_const 1).fun_sub hp
      have hden : 1 + ((1 + 0) ^ 2 * V + 1 - coreProfile ((1 + 0) ^ 2 * V)) ≠ 0 := by
        have : coreProfile ((1 + 0) ^ 2 * V) ≤ 1 := Real.smoothTransition.le_one _
        nlinarith [sq_nonneg ‖w‖]
      have hd := ((hW.fun_div (hW.const_add 1) hden).const_mul B).sub_const A
      have := (hzero.congr_of_eventuallyEq (hev.mono fun r hr => hr.symm)).unique hd
      have hV : 0 < V := by positivity
      have hW' : 0 < 2 * V - deriv coreProfile V * (2 * V) := by nlinarith
      refine this.not_lt ?_
      refine mul_pos hB (div_pos ?_ (sq_pos_of_ne_zero hden))
      linarith
    · -- along the orbit
      have hgerm : ∀ᶠ p in 𝓝 (s, w), g (T l p) = tubeGerm (3 / 4) p + 0 :=
        eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hw1)
          fun p hp => by rw [add_zero, ← hg.eq_germ l p.1 p.2 hp]
      have hnc : ¬IsCriticalPoint (𝓡 3) f (T l (s, w)) := fun hcf => hw0
        (isNondegenerate_isLow_of_tubeGerm hT hg.contMDiff hgerm
          ((isCriticalPoint_iff_of_eventuallyEq (hfg _ hxN)).1 hcf)).1
      have hmain : ∀ᶠ y in 𝓝 (T l (s, w)), G y = g y + (9 / 16 + 1) := by
        rw [← map_nhds_tube hT l (s, w), eventually_map]
        filter_upwards [(continuous_snd.norm.tendsto (s, w)).eventually (eventually_lt_nhds hw1),
          ((continuous_snd.norm.pow 2).tendsto (s, w)).eventually (eventually_gt_nhds
            (show (1 / 4 : ℝ) < ‖w‖ ^ 2 by linarith))] with p hp hp4
        rw [hGe l p.1 p.2 hp, hg.eq_germ l p.1 p.2 hp, tubeGerm_eq (le_of_lt hp4)]
        have : coreProfile (‖p.2‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos (by
          simp only [Pi.pow_apply] at hp4; linarith)
        rw [this]
        ring
      set x := T l (s, w)
      have ha : HasDerivAt (fun r => g (φ r x)) (differential (𝓡 3) 𝓘(ℝ, ℝ) g x (X x)) 0 := by
        simpa [hφ.map_zero] using hφ.hasDerivAt_comp (hg.contMDiff.mdifferentiable (by simp)) x 0
      have hb : HasDerivAt (fun r => ν (φ r x)) (differential (𝓡 3) 𝓘(ℝ, ℝ) ν x (X x)) 0 := by
        simpa [hφ.map_zero] using hφ.hasDerivAt_comp (hνs.mdifferentiable (by simp)) x 0
      have hgpos : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (X x) := by
        rw [← show differential (𝓡 3) 𝓘(ℝ, ℝ) f x = differential (𝓡 3) 𝓘(ℝ, ℝ) g x from
          (hfg x hxN).mfderiv_eq]
        exact hfX.pos x hnc
      have hνpos : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) ν x (X x) := by
        have h1 := hφ.hasDerivAt_comp (hg₁.1.mdifferentiable (by simp)) x s₀
        have h2 : HasDerivAt (fun r => ν (φ r x))
            (differential (𝓡 3) 𝓘(ℝ, ℝ) g₁ (φ s₀ x) (X (φ s₀ x))) 0 := by
          have h3 := HasDerivAt.comp_of_eq (h₂ := fun r => g₁ (φ r x)) (0 : ℝ) h1
            ((hasDerivAt_id (0 : ℝ)).const_add s₀) (by simp)
          simpa [ν, comp_def, ← hφ.map_add] using h3
        rw [hb.unique h2]
        refine hg₁X.pos _ fun hc₁ => hnc ?_
        have hq := (hiff _).1 hc₁
        have := hfix _ hq (-s₀)
        rw [hφ.neg_apply] at this
        rwa [← this] at hq
      have hu := hφ.hasDerivAt_comp (hus.mdifferentiable (by simp)) x 0
      rw [hφ.map_zero, show differential (𝓡 3) 𝓘(ℝ, ℝ) u x = 0 from hc.2, zero_apply] at hu
      set S := fun r => Real.smoothTransition ((g (φ r x) + (9 / 16 - 3 / 10)) * 5)
      set Q := fun r => B * ((g (φ r x) + (9 / 16 + 1)) / (1 + (g (φ r x) + (9 / 16 + 1)))) - A
      have hev : (fun r => u (φ r x)) =ᶠ[𝓝 0] fun r => Q r + S r * (ν (φ r x) - Q r) := by
        filter_upwards [((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
          (hφ.map_zero x)).eventually hmain] with r hr
        simp only [hu_def, P, χ, S, Q, comp_apply, id] at hr ⊢
        rw [hr]
      have hden : 1 + (g (φ 0 x) + (9 / 16 + 1)) ≠ 0 := by
        rw [hφ.map_zero, ← hmain.self_of_nhds]
        linarith [hG0 x]
      have hQ : HasDerivAt Q _ 0 :=
        (((ha.add_const (9 / 16 + 1)).fun_div ((ha.add_const (9 / 16 + 1)).const_add 1)
          hden).const_mul B).sub_const A
      have hσ : HasDerivAt S _ 0 :=
        ((Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp))
          _).hasDerivAt.comp_of_eq 0 ((ha.add_const (9 / 16 - 3 / 10)).mul_const 5) rfl
      have e := (hu.congr_of_eventuallyEq hev.symm).unique
        (hQ.fun_add (hσ.fun_mul (hb.fun_sub hQ)))
      have hS0 : S 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hQν : Q 0 < ν (φ 0 x) := by
        have := (hPlt x).1
        simp only [P, hmain.self_of_nhds] at this
        simpa [Q, hφ.map_zero] using this
      have hS' : 0 ≤ deriv Real.smoothTransition ((g (φ 0 x) + (9 / 16 - 3 / 10)) * 5) :=
        Real.smoothTransition.monotone.deriv_nonneg
      set dS := deriv Real.smoothTransition ((g (φ 0 x) + (9 / 16 - 3 / 10)) * 5)
      set dg := differential (𝓡 3) 𝓘(ℝ, ℝ) g x (X x)
      set dν := differential (𝓡 3) 𝓘(ℝ, ℝ) ν x (X x)
      set D := 1 + (g (φ 0 x) + (9 / 16 + 1))
      have hdQ : 0 < B * ((dg * D - (g (φ 0 x) + (9 / 16 + 1)) * dg) / D ^ 2) :=
        mul_pos hB (div_pos (by simp only [D]; nlinarith) (sq_pos_of_ne_zero hden))
      have h1 : 0 ≤ dS * (dg * 5) * (ν (φ 0 x) - Q 0) :=
        mul_nonneg (mul_nonneg hS' (by linarith)) (by linarith)
      rcases hS0.1.eq_or_lt with e0 | e0
      · rw [← e0] at e
        nlinarith
      · nlinarith [mul_pos e0 hνpos, mul_nonneg (sub_nonneg.2 hS0.2) hdQ.le]
  have hreg : ∀ q, IsCriticalPoint (𝓡 3) u q → u q ≠ 0 := fun q hq h0 => by
    have hgq : 0 < g q := by
      by_contra! hle
      have : ν q < 0 := hN q (hgd.eq_sublevel.symm.subset hle)
      have : u q < 0 := (Set.ext_iff.1 hsub q).2 this
      exact this.ne h0
    have he := hout q (by linarith)
    refine hs.cut.ne_zero_of_field_eq_zero (hfX.eq_zero q ((hνc q).1
      ((isCriticalPoint_iff_of_eventuallyEq he).1 hq))) ?_
    rw [← he.eq_of_nhds, h0]
  have hgood : IsGoodSide g (tubeDomain T (3 / 4)) {q | u q < 0} :=
    ⟨f, hf, hfg, ⟨X, ν, hs, hsub.symm⟩, fun q hq => hsub.symm.subset (hN q hq)⟩
  have hgerm : ∀ l s w, ‖w‖ ^ 2 ≤ 1 / 8 → u (T l (s, w)) = B * ‖squash w‖ ^ 2 - A := by
    intro l s w hw
    have hw1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
    have hp : coreProfile (‖w‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hχ : χ (T l (s, w)) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have := tubeGerm_le (3 / 4) (s, w)
      rw [hg.eq_germ l s w hw1]
      nlinarith
    have hsq : ‖squash w‖ ^ 2 = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
      have := one_sub_norm_squash w
      field_simp at this ⊢
      linarith
    simp only [hu_def, hχ, zero_mul, add_zero, P, hGe l s w hw1, hp, hsq]
    ring_nf
  refine ⟨A, u, φ (-1) '' closure {q | ν q < 0} ∪ ⋃ l, T l '' (univ ×ˢ closedBall (0 : ℂ) 0),
    by linarith, hus, hgood, hreg, hgerm, fun q hq hneg hcore => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : u =ᶠ[𝓝 q] ν := hout q (lt_of_not_ge fun hle => by
      obtain ⟨l, s, e⟩ := hdeep q hle hq
      exact hcore l s e)
    have hqν := (isCriticalPoint_iff_of_eventuallyEq he).1 hq
    have hqf := (hνc q).1 hqν
    refine ⟨(hνnd q hqν).congr_of_eventuallyEq he, hq, ?_⟩
    obtain ⟨-, L, hL⟩ : IsLowCritical ν q := (isLowCritical_comp_iff (hloc q) hg₁.1).2 (by
      rw [hfix q hqf]
      refine hlow₁ q ((hiff q).2 hqf) ?_
      rw [he.eq_of_nhds] at hneg
      simpa [ν, hfix q hqf] using hneg)
    exact ⟨L, fun v hv => by rw [chartHessian_congr_of_eventuallyEq he]; exact hL v hv⟩
  · exact (isClosed_closure.isCompact.image (hφ.continuous.comp
      (continuous_const.prodMk continuous_id))).union
      (isCompact_iUnion fun l => isCompact_tube_image (hT.contMDiff l).continuous
        (hT.periodic l) 0)
  · obtain ⟨gH, hsplit⟩ :=
      exists_isSmoothHeegaardSplitting_of_isSplittingSet hf ⟨X, ν, hs, rfl⟩
    obtain ⟨e, he, -, hee⟩ := hsplit.isSmoothHandlebody_fst
    have hcl : IsConnected (closure {q | ν q < 0}) := hee ▸
      (Manifold3.isPathConnected_smoothHandlebody gH).isConnected.image _ fun x hx =>
        (he ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
    have hK₁ := hcl.image (φ (-1)) (hφ.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨x₀, hx₀⟩ := hK₁.nonempty
    refine ⟨⟨x₀, Or.inl hx₀⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact ⟨_, subset_union_left, hx₀, hy, hK₁.isPreconnected⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    have hcore : IsPreconnected (T l '' (univ ×ˢ closedBall (0 : ℂ) 0)) :=
      (isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 0).isPreconnected).image _
        (hT.contMDiff l).continuous.continuousOn
    -- the bottom of the core is a critical point below zero
    have hmem : T l (π, 0) ∈ φ (-1) '' closure {q | ν q < 0} := by
      have hcg : IsCriticalPoint (𝓡 3) g (T l (π, 0)) := by
        refine isCriticalPoint_of_isLocalExtr hg.contMDiff BoundarylessManifold.isInteriorPoint
          (Or.inl ?_)
        show ∀ᶠ y in 𝓝 (T l (π, 0)), g (T l (π, 0)) ≤ g y
        rw [← map_nhds_tube hT l (π, 0), eventually_map]
        filter_upwards [(continuous_snd.norm.tendsto' ((π : ℝ), (0 : ℂ)) 0 (by simp)).eventually
          (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with p hp
        rw [hg.eq_germ l π 0 (by simp), hg.eq_germ l p.1 p.2 hp]
        simp only [tubeGerm, Real.cos_pi, norm_zero]
        have h1 : coreProfile (0 ^ 2) = 1 :=
          Real.smoothTransition.one_of_one_le (by norm_num)
        have h0 := Real.smoothTransition.nonneg (2 - 8 * ‖p.2‖ ^ 2)
        have h2 := Real.smoothTransition.le_one (2 - 8 * ‖p.2‖ ^ 2)
        rw [h1, coreProfile]
        nlinarith [Real.neg_one_le_cos p.1, sq_nonneg ‖p.2‖]
      have hmemN : T l (π, 0) ∈ tubeDomain T (3 / 4) :=
        mem_iUnion.2 ⟨l, (π, 0), ⟨trivial, by simp; norm_num⟩, rfl⟩
      exact ⟨_, subset_closure (hN _ hmemN),
        hfix _ ((isCriticalPoint_iff_of_eventuallyEq (hfg _ hmemN)).2 hcg) (-1)⟩
    exact ⟨_, union_subset subset_union_left
      ((subset_iUnion (fun l => T l '' (univ ×ˢ closedBall (0 : ℂ) 0)) l).trans subset_union_right),
      Or.inl hx₀, Or.inr hl, hK₁.isPreconnected.union (T l (π, 0)) hmem
        ⟨(π, 0), ⟨trivial, by simp⟩, rfl⟩ hcore⟩
  · rw [hsub]
    rintro q (⟨y, hy, rfl⟩ | hq)
    · have hy' : ν y ≤ 0 := closure_lt_subset_le hνs.continuous continuous_const hy
      show ν (φ (-1) y) < 0
      by_contra hcon
      have := hs.cut.pos_of_lt hφ (not_lt.1 hcon) (show (-1 : ℝ) < 0 by norm_num)
      rw [hφ.map_zero] at this
      linarith
    · obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hq
      exact hN _ (mem_iUnion.2 ⟨l, (s, w), ⟨trivial, closedBall_subset_closedBall (by norm_num) hw⟩,
        rfl⟩)
  · exact fun l s => Or.inr (mem_iUnion.2 ⟨l, (s, 0), ⟨trivial, by simp⟩, rfl⟩)
  · intro q hq hneg
    rcases le_or_gt (g q) (-(1 / 16)) with hle | hgt
    · obtain ⟨l, s, e⟩ := hdeep q hle hq
      exact Or.inr (mem_iUnion.2 ⟨l, (s, 0), ⟨trivial, by simp⟩, e⟩)
    · have he := hout q hgt
      have hqf := (hνc q).1 ((isCriticalPoint_iff_of_eventuallyEq he).1 hq)
      rw [he.eq_of_nhds] at hneg
      exact Or.inl ⟨q, subset_closure hneg, hfix q hqf (-1)⟩

end Trisect

end HandleCalculus

end

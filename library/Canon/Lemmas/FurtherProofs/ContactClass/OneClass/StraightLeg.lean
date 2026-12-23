/-
Curves of a page that end straight in a strip.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.StraightEnds

/-!
# Curves that end straight in a strip

A curve that ends on a line of a strip, and reaches it from above, is changed near its end to run
there across the strip.  A new parameter makes its speed in the strip constant.

## Main results

* `FurtherProofs.ContactClass.exists_straight_leg`: the changed curve.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A curve followed by an immersion is smooth and immersed. -/
theorem immersed_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M} {γ : ℝ → E}
    {γ' : E} {s : ℝ} (hf : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ f (γ s))
    (hf' : Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) f (γ s))) (hγ : ContDiffAt ℝ ∞ γ s)
    (hγ' : HasDerivAt γ γ' s) (h0 : γ' ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => f (γ s)) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f (γ s)) s (1 : ℝ) ≠ 0 := by
  refine ⟨hf.comp s hγ.contMDiffAt, fun h => h0 ?_⟩
  have h2 := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hγ'.hasFDerivAt.hasMFDerivAt
  rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f (γ s)) s = _ from h2.mfderiv] at h
  have h1 : mfderiv 𝓘(ℝ, E) (𝓡 3) f (γ s) ((1 : ℝ) • γ') = 0 := h
  rw [one_smul] at h1
  exact hf' (h1.trans (map_zero _).symm)

/-- An immersed curve with a new parameter is smooth and immersed. -/
theorem immersed_reparam {c : ℝ → M} {φ : ℝ → ℝ} {v u : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (φ u) ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (φ u) (1 : ℝ) ≠ 0)
    (hφ : ContDiffAt ℝ ∞ φ u) (hφ' : HasDerivAt φ v u) (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u => c (φ u)) u ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => c (φ u)) u (1 : ℝ) ≠ 0 :=
  immersed_curve hc.1 (Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 3))
    fun h => hc.2 (by rw [h]; rfl)) hφ hφ' hv

/-- A continuous map into a vector space is smooth where an immersion makes it smooth. -/
theorem contDiffAt_of_immersion [IsManifold (𝓡 3) ∞ M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : E → M} {f : ℝ → E} {s : ℝ}
    (hP : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ P (f s))
    (hd : Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) P (f s))) (hf : ContinuousAt f s)
    (h : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => P (f s)) s) : ContDiffAt ℝ ∞ f s := by
  let χ := extChartAt (𝓡 3) (P (f s))
  have hχ : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ χ (P (f s)) := contMDiffAt_extChartAt
  have hG : ContDiffAt ℝ ∞ (fun u => χ (P u)) (f s) := (hχ.comp (f s) hP).contDiffAt
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ (fun u => χ (P u)) (f s)
  have hA : Injective A := by
    rw [(hP.mdifferentiableAt (by simp)).mfderiv] at hd
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ] at hd
    exact hd
  obtain ⟨B, hB⟩ := (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hA)
  let B' : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := LinearMap.toContinuousLinearMap B
  have hid : B'.comp A = ContinuousLinearEquiv.refl ℝ E :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  have hg : ContDiffAt ℝ ∞ (fun u => B' (χ (P u))) (f s) := B'.contDiff.contDiffAt.comp (f s) hG
  have hfd : HasFDerivAt (fun u => B' (χ (P u)))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (f s) :=
    hid ▸ B'.hasFDerivAt.comp (f s) (hG.differentiableAt (by simp)).hasFDerivAt
  have hψ := hg.to_localInverse hfd (by simp)
  refine ContDiffAt.congr_of_eventuallyEq (hψ.comp s
    (B'.contDiff.contDiffAt.comp s (hχ.comp s h).contDiffAt)) ?_
  filter_upwards [hf.eventually
    (hg.hasStrictFDerivAt' hfd (by simp)).eventually_left_inverse] with t ht
  exact ht.symm

/-- **A new parameter**, slow at first and of constant speed at the end. -/
theorem exists_legParameter {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ u, 0 < deriv φ u) ∧ (∀ u ≤ 1 / 8, φ u = u / √(1 + u ^ 2)) ∧
      ∀ u, 1 / 4 ≤ u → φ u = 1 + (u - 1 / 4) / k := by
  obtain ⟨hk0, hk1⟩ := hk
  have hr : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u => by positivity
  have hm : ContDiff ℝ ∞ fun u : ℝ => u / √(1 + u ^ 2) :=
    contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => (hr u).ne')
      fun u => (Real.sqrt_pos.2 (hr u)).ne'
  have hm' : ∀ u : ℝ, ∃ v > 0, HasDerivAt (fun u : ℝ => u / √(1 + u ^ 2)) v u := fun u => by
    have h1 := Real.sqrt_pos.2 (hr u)
    have h2 : HasDerivAt (fun u : ℝ => √(1 + u ^ 2)) (2 * u / (2 * √(1 + u ^ 2))) u :=
      (((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by simp)).sqrt (hr u).ne'
    refine ⟨_, ?_, (hasDerivAt_id u).div h2 h1.ne'⟩
    refine div_pos ?_ (by positivity)
    rw [id, one_mul, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc', sub_pos, div_lt_iff₀ h1,
      Real.mul_self_sqrt (hr u).le]
    nlinarith
  have hm4 : ∀ u ≤ 1 / 4, u / √(1 + u ^ 2) ≤ 1 / 4 := fun u hu => by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (hr u))]
    have h1 : 1 ≤ √(1 + u ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    linarith
  let χ : ℝ → ℝ := fun u => Real.smoothTransition ((u - (1 / 4 - k / 8)) / (k / 8))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχa : Monotone χ := fun s s' h => Real.smoothTransition.monotone (by gcongr)
  have hχ1 : ∀ u, 1 / 4 ≤ u → χ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]
    linarith)
  have hχ0 : ∀ u ≤ 1 / 4 - k / 8, χ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  refine ⟨fun u => (1 - χ u) * (u / √(1 + u ^ 2)) + χ u * (1 + (u - 1 / 4) / k),
    ((contDiff_const.sub hχ).mul hm).add (hχ.mul (by fun_prop)), fun u => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · obtain ⟨v, hv, hmv⟩ := hm' u
    have hχd : HasDerivAt χ (deriv χ u) u := (hχ.differentiable (by simp) u).hasDerivAt
    have hl : HasDerivAt (fun u : ℝ => 1 + (u - 1 / 4) / k) (1 / k) u :=
      (((hasDerivAt_id u).sub_const _).div_const k).const_add 1
    have h1 : HasDerivAt (fun u => (1 - χ u) * (u / √(1 + u ^ 2)) + χ u * (1 + (u - 1 / 4) / k))
        (deriv χ u * (1 + (u - 1 / 4) / k - u / √(1 + u ^ 2)) +
          ((1 - χ u) * v + χ u * (1 / k))) u :=
      (((hχd.const_sub 1).mul hmv).add (hχd.mul hl)).congr_deriv (by ring)
    rw [h1.deriv]
    have h2 : 0 ≤ deriv χ u * (1 + (u - 1 / 4) / k - u / √(1 + u ^ 2)) := by
      rcases lt_or_ge u (1 / 4 - k / 8) with h3 | h3
      · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (mem_of_superset (Iio_mem_nhds h3)
          fun s hs => hχ0 s (le_of_lt hs)), deriv_const, zero_mul]
      rcases lt_or_ge (1 / 4) u with h4 | h4
      · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (mem_of_superset (Ioi_mem_nhds h4)
          fun s hs => hχ1 s (le_of_lt hs)), deriv_const, zero_mul]
      refine mul_nonneg hχa.deriv_nonneg ?_
      have h5 : -(1 / 8) ≤ (u - 1 / 4) / k := by
        rw [le_div_iff₀ hk0]
        linarith
      linarith [hm4 u h4]
    have h3 : 0 ≤ χ u := Real.smoothTransition.nonneg _
    have h4 : χ u ≤ 1 := Real.smoothTransition.le_one _
    have h5 : 0 < 1 / k := by positivity
    rcases h3.eq_or_lt with h6 | h6
    · rw [← h6]
      linarith
    · nlinarith [mul_pos h6 h5, mul_nonneg (sub_nonneg.2 h4) hv.le]
  · simp [hχ0 u (by linarith)]
  · simp [hχ1 u hu]

/-- **A straight leg.**  The curve `β` reaches the line of height `1 / 2` of the strip `P` at its
middle, from above.  Near its end it is changed to run across the strip, there off the closed set
`O`. -/
theorem exists_straight_leg [T2Space M] [IsManifold (𝓡 3) ∞ M] {β : ℝ → M} {P : ℝ × ℝ → M}
    {O : Set M} (hβc : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1))
    (hβ : ∀ s ∈ Ioo (-1 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ β s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β s (1 : ℝ) ≠ 0)
    (hPc : ContinuousOn P (Icc 0 1 ×ˢ Icc (-1) 1)) (hPi : InjOn P (Icc 0 1 ×ˢ Icc (-1) 1))
    (hP : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ P p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) P p)) (h1 : β 1 = P (1 / 2, 1 / 2))
    (hβP : ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), β s ∈ P '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (habove : ∀ s ∈ Ico (0 : ℝ) 1, β s ∉ P '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)))
    (hO : IsClosed O) (h1O : β 1 ∉ O) :
    ∃ h : ℝ → M, (∀ u < 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ h u ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) h u (1 : ℝ) ≠ 0) ∧
      (∀ u ≤ 1 / 8, h u = β (u / √(1 + u ^ 2))) ∧
      (∀ u, 1 / 4 ≤ u → h u = P (1 / 2, 1 - 2 * u)) ∧ InjOn h (Icc 0 (1 / 4)) ∧
      ∀ u ∈ Ico (0 : ℝ) (1 / 4), (∃ s ∈ Ico (0 : ℝ) 1, h u = β s) ∨
        h u ∉ O ∧ ∃ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) 1, h u = P p := by
  set B := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hsubB : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ B :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- the coordinates of the strip
  let κ := invFunOn P B
  have hκ : ContinuousOn κ (P '' B) := Jordan.continuousOn_invFunOn hBc hPc hPi
  have hκP : ∀ p ∈ B, κ (P p) = p := fun p hp => hPi.leftInvOn_invFunOn hp
  have hPκ : ∀ x ∈ P '' B, P (κ x) = x := fun x hx => invFunOn_eq hx
  have hp₁ : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  have hκ1 : κ (β 1) = (1 / 2, 1 / 2) := by rw [h1, hκP _ (hsubB hp₁)]
  -- a part of the line off the closed set
  obtain ⟨ε, hε, hε4, hεO⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧
      ∀ t ∈ closedBall (1 / 2 : ℝ) ε, P (t, 1 / 2) ∉ O := by
    have hc : ContinuousAt (fun t : ℝ => P (t, 1 / 2)) (1 / 2) :=
      ContinuousAt.comp (f := fun t : ℝ => (t, (1 / 2 : ℝ))) (hP _ hp₁).1.continuousAt
        (by fun_prop)
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1
      (hc.preimage_mem_nhds (hO.isOpen_compl.mem_nhds (show P (1 / 2, 1 / 2) ∉ O from h1 ▸ h1O)))
    exact ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_right _ _, fun t ht =>
      h (closedBall_subset_closedBall (min_le_left _ _) ht)⟩
  have hεI : ∀ t ∈ closedBall (1 / 2 : ℝ) ε, t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht
    constructor <;> linarith [ht.1, ht.2]
  -- the end of the curve in the strip
  obtain ⟨s₀, hs₀, hs₀1, hs₀κ⟩ : ∃ s₀, 1 / 2 ≤ s₀ ∧ s₀ < 1 ∧ ∀ s ∈ Icc s₀ 1,
      β s ∈ P '' B ∧ (κ (β s)).1 ∈ closedBall (1 / 2) ε ∧ (κ (β s)).2 ∈ Ioo (0 : ℝ) 1 := by
    have h2 : ContinuousWithinAt (fun s => κ (β s)) (Icc 0 1) 1 := by
      have h3 : ContinuousOn (fun s => κ (β s)) (Icc 0 1 ∩ β ⁻¹' (P '' B)) :=
        hκ.comp (hβc.mono inter_subset_left) fun s hs => hs.2
      exact (h3 1 ⟨⟨zero_le_one, le_rfl⟩, _, hsubB hp₁, h1.symm⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hβP)
    have h4 : closedBall (1 / 2 : ℝ) ε ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 (κ (β 1)) := by
      rw [hκ1]
      exact prod_mem_nhds (closedBall_mem_nhds _ hε) (Ioo_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨e, he, h5⟩ := nhdsWithin_basis_ball.mem_iff.1 (hβP.and (h2.eventually_mem h4))
    refine ⟨max (1 / 2) (1 - e / 2), le_max_left _ _, max_lt (by norm_num) (by linarith),
      fun s hs => h5 ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right _ _).trans hs.1, hs.2]
    · exact ⟨by linarith [(le_max_left _ _).trans hs.1], hs.2⟩
  have hsub : Icc s₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  set t : ℝ → ℝ := fun s => (κ (β s)).1 with ht
  set q : ℝ → ℝ := fun s => (κ (β s)).2 - 1 / 2 with hq
  have hβ' : ∀ s ∈ Icc s₀ 1, P (t s, q s + 1 / 2) = β s := fun s hs => by
    simp only [ht, hq, sub_add_cancel]
    exact hPκ _ (hs₀κ s hs).1
  have hq1 : q 1 = 0 := by simp [hq, hκ1]
  have hq0 : ∀ s ∈ Ico s₀ 1, 0 < q s := fun s hs => by
    by_contra! h
    obtain ⟨h2, h3, h4⟩ := hs₀κ s (Ico_subset_Icc_self hs)
    exact habove s ⟨by linarith [hs.1], hs.2⟩ ⟨κ (β s), ⟨Ioo_subset_Icc_self (hεI _ h3),
      by linarith [h4.1], by linarith [show (κ (β s)).2 - 1 / 2 ≤ 0 from h]⟩, hPκ _ h2⟩
  have hκβ : ContinuousOn (fun s => κ (β s)) (Icc s₀ 1) :=
    hκ.comp (hβc.mono hsub) fun s hs => (hs₀κ s hs).1
  have hκs : ContDiffOn ℝ ∞ (fun s => κ (β s)) (Ioo s₀ 1) := fun s hs => by
    obtain ⟨-, h3, h4⟩ := hs₀κ s (Ioo_subset_Icc_self hs)
    obtain ⟨h5, h6⟩ := hP (κ (β s)) ⟨hεI _ h3, by linarith [h4.1], h4.2⟩
    refine (contDiffAt_of_immersion h5 h6 (hκβ.continuousAt (Icc_mem_nhds hs.1 hs.2))
      ((hβ s ⟨by linarith [hs.1], hs.2⟩).1.congr_of_eventuallyEq ?_)).contDiffWithinAt
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    exact hPκ _ (hs₀κ s' (Ioo_subset_Icc_self hs')).1
  -- a part of the strip off the closed set and off the rest of the curve
  obtain ⟨ρ, hρ, hρ1, hρO⟩ : ∃ ρ > 0, ρ ≤ 1 / 2 ∧ ∀ t ∈ closedBall (1 / 2 : ℝ) ε, ∀ v ∈ Ico 0 ρ,
      P (t, v + 1 / 2) ∉ O ∪ β '' Icc 0 s₀ := by
    set N := (closedBall (1 / 2 : ℝ) ε ×ˢ Icc (0 : ℝ) (1 / 2)) ∩
      (fun p => P (p.1, p.2 + 1 / 2)) ⁻¹' (O ∪ β '' Icc 0 s₀)
    have hN : IsCompact N := by
      have hc := (isCompact_closedBall (1 / 2 : ℝ) ε).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))
      refine hc.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ hc.isClosed
        (hO.union (isCompact_Icc.image_of_continuousOn (hβc.mono
          (Icc_subset_Icc_right hs₀1.le))).isClosed)) inter_subset_left
      exact hPc.comp (by fun_prop) fun p hp => ⟨Ioo_subset_Icc_self (hεI _ hp.1),
        by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have h0 : (0 : ℝ) ∉ Prod.snd '' N := by
      rintro ⟨⟨t, _⟩, ⟨⟨ht, -⟩, h2⟩, rfl⟩
      rw [mem_preimage, zero_add] at h2
      rcases h2 with h2 | ⟨s, hs, h2⟩
      · exact hεO t ht h2
      · exact habove s ⟨hs.1, hs.2.trans_lt hs₀1⟩ ⟨(t, 1 / 2),
          ⟨Ioo_subset_Icc_self (hεI _ ht), by norm_num, le_rfl⟩, h2.symm⟩
    obtain ⟨ρ, hρ, h2⟩ := Metric.isOpen_iff.1 (hN.image continuous_snd).isClosed.isOpen_compl 0 h0
    refine ⟨min ρ (1 / 2), lt_min hρ (by norm_num), min_le_right _ _, fun t ht v hv hv' => ?_⟩
    have hv1 := hv.2.trans_le (min_le_left _ _)
    refine h2 (a := v) ?_ ⟨(t, v), ⟨⟨ht, hv.1, (hv.2.trans_le (min_le_right _ _)).le⟩, hv'⟩, rfl⟩
    rwa [mem_ball_zero_iff, Real.norm_of_nonneg hv.1]
  obtain ⟨s₁, δ, k, τ, R, hs₁, hδ, hk, hτ, hR, heq, hfirst, hqρ, hRd, hend, hseg⟩ :=
    exists_linear_end (t := t) (r := q) (1 / 2) hs₀1 hρ (contDiff_fst.comp_contDiffOn hκs)
      ((contDiff_snd.comp_contDiffOn hκs).sub contDiffOn_const) (hκβ.snd.sub continuousOn_const)
      hq0 hq1
  -- the height falls
  have hRc : ContinuousOn R (Icc s₁ 1) := fun s hs => by
    rcases hs.2.eq_or_lt with rfl | h2
    · refine (ContinuousAt.congr (f := fun s => k * (1 - s)) (by fun_prop) ?_).continuousWithinAt
      exact mem_of_superset (Ioi_mem_nhds (sub_lt_self _ hδ)) fun s hs =>
        (hend s (le_of_lt hs)).2.symm
    · exact (hR.continuousOn.continuousAt
        (Ioo_mem_nhds (hs₁.1.trans_le hs.1) h2)).continuousWithinAt
  have hRa : StrictAntiOn R (Icc s₁ 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hRc fun s hs => by
      rw [interior_Icc] at hs
      exact hRd s ⟨hs.1.le, hs.2⟩
  have hR1 : R 1 = 0 := by simp [(hend 1 (by linarith)).2]
  have hR0 : ∀ s ∈ Icc s₁ 1, R s ∈ Ico 0 ρ := fun s hs =>
    ⟨hR1 ▸ hRa.antitoneOn hs ⟨hs₁.2.le, le_rfl⟩ hs.2,
      (hRa.antitoneOn ⟨le_rfl, hs₁.2.le⟩ hs hs.1).trans_lt ((heq s₁ le_rfl).2 ▸ hqρ)⟩
  have hτε : ∀ s ∈ Icc s₀ 1, τ s ∈ closedBall (1 / 2 : ℝ) ε := fun s hs =>
    (convex_closedBall (1 / 2 : ℝ) ε).segment_subset (mem_closedBall_self hε.le) (hs₀κ s hs).2.1
      (hseg s)
  -- the changed curve
  let c : ℝ → M := fun s => if s ≤ s₁ then β s else P (τ s, R s + 1 / 2)
  have hc₁ : ∀ s ≤ s₁, c s = β s := fun s hs => if_pos hs
  have hc₂ : ∀ s, s₀ ≤ s → c s = P (τ s, R s + 1 / 2) := fun s hs => by
    by_cases h2 : s ≤ s₁
    · rw [hc₁ s h2, (heq s h2).1, (heq s h2).2]
      exact (hβ' s ⟨hs, h2.trans hs₁.2.le⟩).symm
    · exact if_neg h2
  have hcO : ∀ s ∈ Icc s₁ 1, c s ∉ O ∪ β '' Icc 0 s₀ := fun s hs => by
    rw [hc₂ s (hs₁.1.le.trans hs.1)]
    exact hρO _ (hτε s ⟨hs₁.1.le.trans hs.1, hs.2⟩) _ (hR0 s hs)
  have hbox : ∀ s ∈ Ico s₁ (1 + 3 / 2 / k), ((τ s, R s + 1 / 2) : ℝ × ℝ) ∈
      Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun s hs => by
    rcases le_or_gt s 1 with h2 | h2
    · obtain ⟨h3, h4⟩ := hR0 s ⟨hs.1, h2⟩
      exact ⟨hεI _ (hτε s ⟨hs₁.1.le.trans hs.1, h2⟩), by linarith, by linarith⟩
    · have h3 : k * (s - 1) < 3 / 2 := by
        have := (lt_div_iff₀ hk.1).1 (sub_left_lt_of_lt_add hs.2)
        linarith
      obtain ⟨h4, h5⟩ := hend s (by linarith)
      rw [h4, h5]
      refine ⟨by constructor <;> norm_num, by linarith, ?_⟩
      nlinarith [mul_pos hk.1 (sub_pos.2 h2)]
  have hcs : ∀ s ∈ Ioo (-1 : ℝ) (1 + 3 / 2 / k), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s (1 : ℝ) ≠ 0 := fun s hs => by
    rcases lt_or_ge s s₁ with h2 | h2
    · obtain ⟨h3, h4⟩ := hβ s ⟨hs.1, h2.trans hs₁.2⟩
      have h5 : c =ᶠ[𝓝 s] β := mem_of_superset (Iio_mem_nhds h2) fun s hs => hc₁ s (le_of_lt hs)
      refine ⟨h3.congr_of_eventuallyEq h5, ?_⟩
      rw [h5.mfderiv_eq]
      exact h4
    · have h5 : c =ᶠ[𝓝 s] fun s => P (τ s, R s + 1 / 2) :=
        mem_of_superset (Ioi_mem_nhds (hs₁.1.trans_le h2)) fun s hs => hc₂ s (le_of_lt hs)
      obtain ⟨hm₁, hm₂⟩ := hP _ (hbox s ⟨h2, hs.2⟩)
      obtain ⟨v, hv, h6, h7⟩ : ∃ v : ℝ × ℝ, v ≠ 0 ∧ ContDiffAt ℝ ∞ (fun s => (τ s, R s + 1 / 2)) s ∧
          HasDerivAt (fun s => (τ s, R s + 1 / 2)) v s := by
        rcases lt_or_ge s 1 with h6 | h6
        · have h7 := hτ.contDiffAt (Ioo_mem_nhds (hs₁.1.trans_le h2) h6)
          have h8 := hR.contDiffAt (Ioo_mem_nhds (hs₁.1.trans_le h2) h6)
          exact ⟨(deriv τ s, deriv R s), fun h => (hRd s ⟨h2, h6⟩).ne (Prod.mk.inj h).2,
            h7.prodMk (h8.add contDiffAt_const), (h7.differentiableAt (by simp)).hasDerivAt.prodMk
              ((h8.differentiableAt (by simp)).hasDerivAt.add_const _)⟩
        · have h7 : (fun s => (τ s, R s + 1 / 2)) =ᶠ[𝓝 s] fun s => (1 / 2, k * (1 - s) + 1 / 2) :=
            mem_of_superset (Ioi_mem_nhds (show 1 - δ < s by linarith)) fun s hs => by
              simp only [mem_ofPred_eq, (hend s (le_of_lt hs)).1, (hend s (le_of_lt hs)).2]
          refine ⟨(0, -k), fun h => hk.1.ne' (neg_eq_zero.1 (Prod.mk.inj h).2),
            (contDiffAt_const.prodMk (by fun_prop)).congr_of_eventuallyEq h7,
            ((hasDerivAt_const s _).prodMk ((((hasDerivAt_id s).const_sub 1).const_mul k).add_const
              _)).congr_of_eventuallyEq h7 |>.congr_deriv (by simp)⟩
      have h8 := immersed_curve (γ := fun s => (τ s, R s + 1 / 2)) hm₁ hm₂ h6 h7 hv
      refine ⟨h8.1.congr_of_eventuallyEq h5, ?_⟩
      rw [h5.mfderiv_eq]
      exact h8.2
  have hci : InjOn c (Icc 0 1) := by
    intro s hs s' hs' he
    wlog h2 : s ≤ s' generalizing s s'
    · exact (this hs' hs he.symm (le_of_not_ge h2)).symm
    rcases le_total s' s₁ with h3 | h3
    · exact hβi hs hs' (by rwa [hc₁ s (h2.trans h3), hc₁ s' h3] at he)
    have h4 : s₀ ≤ s := by
      by_contra! h4
      refine hcO s' ⟨h3, hs'.2⟩ (Or.inr ⟨s, ⟨hs.1, h4.le⟩, ?_⟩)
      rw [← he, hc₁ s (h4.le.trans hs₁.1.le)]
    have h5 : ∀ u ∈ Icc s₀ 1, ((τ u, R u + 1 / 2) : ℝ × ℝ) ∈ B := fun u hu => by
      rcases le_total u s₁ with h5 | h5
      · obtain ⟨-, h6, h7⟩ := hs₀κ u hu
        rw [(heq u h5).1, (heq u h5).2]
        simp only [hq, sub_add_cancel]
        exact ⟨Ioo_subset_Icc_self (hεI _ h6), by linarith [h7.1], h7.2.le⟩
      · exact hsubB (hbox u ⟨h5, hu.2.trans_lt (by
          have := hk.1
          linarith [show 0 < 3 / 2 / k by positivity])⟩)
    rw [hc₂ s h4, hc₂ s' (h4.trans h2)] at he
    have h6 : R s = R s' := add_right_cancel (Prod.mk.inj (hPi (h5 s ⟨h4, hs.2⟩)
      (h5 s' ⟨h4.trans h2, hs'.2⟩) he)).2
    rcases lt_or_ge s s₁ with h7 | h7
    · have h8 := hfirst s ⟨h4, h7⟩
      have h9 := hRa.antitoneOn ⟨le_rfl, hs₁.2.le⟩ ⟨h3, hs'.2⟩ h3
      rw [← h6, (heq s h7.le).2, (heq s₁ le_rfl).2] at h9
      exact absurd h8 h9.not_gt
    · exact hRa.injOn ⟨h7, hs.2⟩ ⟨h3, hs'.2⟩ h6
  -- the new parameter
  obtain ⟨φ, hφ, hφ', hφ0, hφ1⟩ := exists_legParameter (k := k / 2)
    ⟨half_pos hk.1, (half_le_self hk.1.le).trans hk.2⟩
  have hφa : StrictMono φ := strictMono_of_deriv_pos hφ'
  have hφz : φ 0 = 0 := by simp [hφ0 0 (by norm_num)]
  have hφq : φ (1 / 4) = 1 := by rw [hφ1 _ le_rfl, sub_self, zero_div, add_zero]
  refine ⟨fun u => c (φ u), fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu v hv h => ?_,
    fun u hu => ?_⟩
  · have hlow : -1 < φ u := by
      rcases le_total u (1 / 8) with h2 | h2
      · have h3 : |u| < √(1 + u ^ 2) := (Real.lt_sqrt (abs_nonneg u)).2 (by simp)
        rw [hφ0 u h2, lt_div_iff₀ ((abs_nonneg u).trans_lt h3)]
        linarith [neg_abs_le u]
      · linarith [hφa.monotone (show (0 : ℝ) ≤ u by linarith)]
    have hup : φ u < 1 + 3 / 2 / k := (hφa hu).trans_eq (by
      rw [hφ1 1 (by norm_num), div_div_eq_mul_div]
      norm_num)
    exact immersed_reparam (hcs (φ u) ⟨hlow, hup⟩) hφ.contDiffAt
      (hφ.differentiable (by simp) u).hasDerivAt (hφ' u).ne'
  · show c (φ u) = _
    rw [hφ0 u hu]
    refine hc₁ _ (le_trans ?_ (hs₀.trans hs₁.1.le))
    have h2 : 1 ≤ √(1 + u ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have h2 : 1 ≤ φ u := hφq ▸ hφa.monotone hu
    obtain ⟨h3, h4⟩ := hend (φ u) (by linarith)
    show c (φ u) = _
    rw [hc₂ _ (by linarith), h3, h4, hφ1 u hu]
    congr 2
    have := hk.1.ne'
    field_simp
    ring
  · have h2 : ∀ u ∈ Icc (0 : ℝ) (1 / 4), φ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨hφz ▸ hφa.monotone hu.1, hφq ▸ hφa.monotone hu.2⟩
    exact hφa.injective (hci (h2 u hu) (h2 v hv) h)
  · have h2 : φ u ∈ Ico (0 : ℝ) 1 := ⟨hφz ▸ hφa.monotone hu.1, hφq ▸ hφa hu.2⟩
    rcases le_total (φ u) s₁ with h3 | h3
    · exact Or.inl ⟨φ u, h2, hc₁ _ h3⟩
    · have h4 := hRa ⟨h3, h2.2.le⟩ ⟨hs₁.2.le, le_rfl⟩ h2.2
      refine Or.inr ⟨fun h => hcO _ ⟨h3, h2.2.le⟩ (Or.inl h), _, ⟨hεI _ (hτε (φ u)
        ⟨hs₁.1.le.trans h3, h2.2.le⟩), ?_, ?_⟩, hc₂ _ (hs₁.1.le.trans h3)⟩
      · linarith
      · linarith [(hR0 _ ⟨h3, h2.2.le⟩).2]

end FurtherProofs.ContactClass

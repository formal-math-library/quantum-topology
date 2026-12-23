/-
Model pushes and pucks.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Sides
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph

/-!
# Model pushes and pucks

There are pucks and model pushes, and the vertical maps between two model pushes are model pushes.

## Main results

* `HandleCalculus.Gamma4.exists_isDiffeoPath`: a smooth family of bijections with injective
  differentials is a path of diffeomorphisms.
* `HandleCalculus.Gamma4.exists_isPuck`, `HandleCalculus.Gamma4.exists_isPushModel`
* `HandleCalculus.Gamma4.exists_verticalPath`: vertical increasing maps are joined by such maps
  where they agree.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm capProfile capFactor)

/-- A smooth family of bijections of space with injective differentials is a path of
diffeomorphisms. -/
theorem exists_isDiffeoPath {f : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hf : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => f q.1 q.2) (hbij : ∀ t, Bijective (f t))
    (hd : ∀ t p, Injective (fderiv ℝ (f t) p)) :
    ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧ ∀ t p, Φ t p = f t p := by
  set F : ℝ × (ℂ × ℝ) → ℝ × (ℂ × ℝ) := fun q => (q.1, f q.1 q.2)
  have hFb : Bijective F := ⟨fun a b e => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      rw [h1] at h2
      exact Prod.ext h1 ((hbij _).1 h2),
    fun b => ⟨(b.1, Equiv.ofBijective _ (hbij b.1) |>.symm b.2),
      Prod.ext rfl ((Equiv.ofBijective _ (hbij b.1)).apply_symm_apply b.2)⟩⟩
  have hFd : ∀ q, Injective (fderiv ℝ F q) := fun q => by
    obtain ⟨t, p⟩ := q
    have hD := (hf.differentiable (by simp) (t, p)).hasFDerivAt
    have hd' : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
        (fderiv ℝ (fun q : ℝ × (ℂ × ℝ) => f q.1 q.2) (t, p))) (t, p) := hasFDerivAt_fst.prodMk hD
    have he : fderiv ℝ (f t) p = (fderiv ℝ (fun q : ℝ × (ℂ × ℝ) => f q.1 q.2) (t, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℝ)) :=
      (hD.comp p (hasFDerivAt_prodMk_right t p)).fderiv
    rw [hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    have hv' : v = (0, v.2) := Prod.ext h1 rfl
    rw [hv'] at h2 ⊢
    have h3 : fderiv ℝ (f t) p v.2 = fderiv ℝ (f t) p 0 := by
      rw [map_zero, he]
      exact h2
    rw [hd t p h3]
    rfl
  obtain ⟨Θ, hΘ⟩ := Canon.exists_diffeomorph_of_bijective
    (contDiff_fst.prodMk hf) hFb hFd
  have hΘa : ∀ q, Θ q = (q.1, f q.1 q.2) := fun q => congrFun hΘ q
  have hfst : ∀ q, (Θ.symm q).1 = q.1 := fun q => by
    have h := congrArg Prod.fst (hΘa (Θ.symm q))
    rw [Θ.apply_symm_apply] at h
    exact h.symm
  have hinv : ∀ t p, f t (Θ.symm (t, p)).2 = p := fun t p => by
    have h := congrArg Prod.snd (hΘa (Θ.symm (t, p)))
    rw [Θ.apply_symm_apply, hfst] at h
    exact h.symm
  let Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toFun := f t
      invFun := fun p => (Θ.symm (t, p)).2
      left_inv := fun p => (hbij t).1 (hinv t (f t p))
      right_inv := hinv t
      contMDiff_toFun := (hf.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun :=
        (contDiff_snd.comp (Θ.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))).contMDiff }
  exact ⟨Φ, ⟨hf, contDiff_snd.comp Θ.symm.contDiff⟩, fun t p => rfl⟩

/-- There is a puck. -/
theorem exists_isPuck : ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPuck G := by
  set k : ℝ → ℝ := fun z => capFactor (-3 - z) * capFactor (z + 2)
  have hk : ∀ z, 0 < k z := fun z =>
    mul_pos (Canon.Alexander.capFactor_pos _) (Canon.Alexander.capFactor_pos _)
  have hks : ContDiff ℝ ∞ k :=
    (Canon.Alexander.contDiff_capFactor.comp (contDiff_const.sub contDiff_id)).mul
      (Canon.Alexander.contDiff_capFactor.comp (contDiff_id.add contDiff_const))
  set r : ℝ → ℝ := fun z => 3 / 2 * √(k z)
  have hr0 : ∀ z, 0 < r z := fun z => mul_pos (by norm_num) (Real.sqrt_pos.2 (hk z))
  have hr : ContDiff ℝ ∞ r := contDiff_const.mul (hks.sqrt fun z => (hk z).ne')
  have hz : ContDiff ℝ ∞ fun p : ℂ × ℝ => -5 / 2 + 3 / 2 * p.2 :=
    contDiff_const.add (contDiff_const.mul contDiff_snd)
  let G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toFun := fun p => (r (-5 / 2 + 3 / 2 * p.2) • p.1, -5 / 2 + 3 / 2 * p.2)
      invFun := fun p => ((r p.2)⁻¹ • p.1, 2 / 3 * (p.2 + 5 / 2))
      left_inv := fun p => by
        refine Prod.ext ?_ ?_
        · show (r (-5 / 2 + 3 / 2 * p.2))⁻¹ • r (-5 / 2 + 3 / 2 * p.2) • p.1 = p.1
          rw [smul_smul, inv_mul_cancel₀ (hr0 _).ne', one_smul]
        · show 2 / 3 * (-5 / 2 + 3 / 2 * p.2 + 5 / 2) = p.2
          ring
      right_inv := fun p => by
        have h : -5 / 2 + 3 / 2 * (2 / 3 * (p.2 + 5 / 2)) = p.2 := by ring
        refine Prod.ext ?_ h
        show r (-5 / 2 + 3 / 2 * (2 / 3 * (p.2 + 5 / 2))) • (r p.2)⁻¹ • p.1 = p.1
        rw [h, smul_smul, mul_inv_cancel₀ (hr0 _).ne', one_smul]
      contMDiff_toFun := (((hr.comp hz).smul contDiff_fst).prodMk hz).contMDiff
      contMDiff_invFun := ((((hr.comp contDiff_snd).inv fun p => (hr0 _).ne').smul
        contDiff_fst).prodMk
          (contDiff_const.mul (contDiff_snd.add contDiff_const))).contMDiff }
  refine ⟨G, fun p => rfl, fun p => ⟨_, hr0 _, rfl⟩, ?_⟩
  have key : ∀ p, G p ∈ puckBall ↔ p ∈ unitBall := fun p => by
    obtain ⟨x, u⟩ := p
    show (-5 / 2 + 3 / 2 * u ∈ Icc (-4 : ℝ) (-1) ∧ ‖r (-5 / 2 + 3 / 2 * u) • x‖ ^ 2 ≤ _) ↔
      sqNorm (x, u) ≤ 1
    set z := -5 / 2 + 3 / 2 * u with hzu
    have hsq : √(k z) ^ 2 = k z := Real.sq_sqrt (hk z).le
    have e1 : ‖r z • x‖ ^ 2 = 9 / 4 * k z * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hr0 z).le, mul_pow]
      simp only [r, mul_pow, hsq]
      ring
    have e2 : capProfile (-3 - z) * capProfile (z + 2) = 9 / 4 * k z * (1 - u ^ 2) := by
      rw [Canon.Alexander.capProfile_eq_mul, Canon.Alexander.capProfile_eq_mul]
      simp only [k, hzu]
      ring
    show (z ∈ Icc (-4 : ℝ) (-1) ∧ ‖r z • x‖ ^ 2 ≤ capProfile (-3 - z) * capProfile (z + 2)) ↔
      ‖x‖ ^ 2 + u ^ 2 ≤ 1
    rw [e1, e2, mul_le_mul_iff_of_pos_left (mul_pos (by norm_num) (hk z))]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      refine ⟨⟨?_, ?_⟩, by linarith⟩ <;>
        nlinarith [sq_nonneg ‖x‖, sq_nonneg (u - 1), sq_nonneg (u + 1)]
  ext q
  obtain ⟨p, rfl⟩ := G.surjective q
  exact ⟨fun ⟨p', hp', e⟩ => G.injective e ▸ (key p').2 hp', fun h => ⟨p, (key p).1 h, rfl⟩⟩

/-- There is a model push. -/
theorem exists_isPushModel : ∃ χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPushModel χ := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hs : ∀ x, |-5 * b x| ≤ (5 : ℝ) := fun x => by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_nonneg b.nonneg]
    linarith [b.le_one (x := x)]
  obtain ⟨T, hT1, hTm, hT2, hT3⟩ := Canon.exists_diffeomorph_shift
    (contDiff_const.mul b.contDiff : ContDiff ℝ ∞ fun x : ℂ => -5 * b x) hs
    (l := -9 / 2) (a := -4) (b := 2) (u := 5 / 2) (by norm_num) (by norm_num)
  refine ⟨T, hT1, hTm, fun p hp => ?_, fun p hp hz => ?_⟩
  · refine hT3 p.1 p.2 ?_
    by_cases h : p.1 ∈ ball (0 : ℂ) (3 / 2)
    · exact Or.inr fun hm => hp ⟨h, hm⟩
    · refine Or.inl ?_
      rw [b.zero_of_le_dist (not_lt.1 fun h' => h h'), mul_zero]
  · have hb : -5 * b p.1 = (-5 : ℝ) := by
      rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp), mul_one]
    rw [show T p = T (p.1, p.2) from rfl, hT2 p.1 p.2 ⟨by linarith [hz.1], hz.2⟩
      (by rw [hb]; constructor <;> linarith [hz.1, hz.2]), hb]
    exact Prod.ext rfl (by ring)

/-- A vertical diffeomorphism which increases on the vertical lines does so with positive
derivative. -/
theorem deriv_vertical_pos {χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h1 : ∀ p, (χ p).1 = p.1)
    (h2 : ∀ x : ℂ, StrictMono fun z : ℝ => (χ (x, z)).2) (p : ℂ × ℝ) :
    0 < fderiv ℝ (fun q => (χ q).2) p (0, 1) := by
  obtain ⟨x, z⟩ := p
  have hd := (χ.contDiff.differentiable (by simp) (x, z)).hasFDerivAt
  have hz : HasDerivAt (fun z => (χ (x, z)).2) (fderiv ℝ (fun q => (χ q).2) (x, z) (0, 1)) z :=
    (((contDiff_snd.comp χ.contDiff).differentiable (by simp) (x, z)).hasFDerivAt).comp_hasDerivAt
      z ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))
  refine lt_of_le_of_ne (hz.deriv ▸ (h2 x).monotone.deriv_nonneg) fun h0 => ?_
  have hinj : Injective (fderiv ℝ χ (x, z)) := by
    refine Function.LeftInverse.injective (g := fderiv ℝ χ.symm (χ (x, z))) fun v => ?_
    have h3 := ((χ.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp (x, z) hd).fderiv
    have h4 : (χ.symm : ℂ × ℝ → ℂ × ℝ) ∘ χ = id := funext χ.symm_apply_apply
    rw [h4, fderiv_id] at h3
    exact (congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ × ℝ => L v) h3).symm
  have e1 : (fderiv ℝ χ (x, z) (0, 1)).1 = 0 := by
    have h := (hasFDerivAt_fst.comp (x, z) hd).unique
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, z))).congr_of_eventuallyEq
        (Eventually.of_forall fun q => h1 q))
    exact congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (0, 1)) h
  have e2 : (fderiv ℝ χ (x, z) (0, 1)).2 = 0 := by
    rw [h0]
    exact congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L (0, 1))
      (hasFDerivAt_snd.comp (x, z) hd).fderiv.symm
  simpa using congrArg Prod.snd (hinj ((Prod.ext e1 e2).trans (map_zero _).symm))

/-- Two vertical maps which increase on the lines and move only the points of the region are
joined by such maps, all equal to them where they agree, by convex combination of the heights. -/
theorem exists_verticalPath {χ₀ χ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h₀ : ∀ p, (χ₀ p).1 = p.1)
    (h₁ : ∀ p, (χ₁ p).1 = p.1) (m₀ : ∀ x : ℂ, StrictMono fun z : ℝ => (χ₀ (x, z)).2)
    (m₁ : ∀ x : ℂ, StrictMono fun z : ℝ => (χ₁ (x, z)).2) (f₀ : ∀ p ∉ pushRegion, χ₀ p = p)
    (f₁ : ∀ p ∉ pushRegion, χ₁ p = p) :
    ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧ (∀ t p, (Φ t p).1 = p.1) ∧
      (∀ t, ∀ x : ℂ, StrictMono fun z : ℝ => (Φ t (x, z)).2) ∧
      (∀ t p, χ₀ p = χ₁ p → Φ t p = χ₀ p) ∧ Φ 0 = χ₀ ∧ Φ 1 = χ₁ ∧
        ∀ t p, (Φ t p).2 =
          (1 - Real.smoothTransition t) * (χ₀ p).2 + Real.smoothTransition t * (χ₁ p).2 := by
  set σ := Real.smoothTransition
  set h : ℝ → ℂ × ℝ → ℝ := fun t p => (1 - σ t) * (χ₀ p).2 + σ t * (χ₁ p).2
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hh : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => h q.1 q.2 :=
    ((contDiff_const.sub hσ).mul (contDiff_snd.comp (χ₀.contDiff.comp contDiff_snd))).add
      (hσ.mul (contDiff_snd.comp (χ₁.contDiff.comp contDiff_snd)))
  have hpos : ∀ t p, 0 < fderiv ℝ (h t) p (0, 1) := fun t p => by
    have d₀ := ((contDiff_snd.comp χ₀.contDiff).differentiable (by simp) p).hasFDerivAt
    have d₁ := ((contDiff_snd.comp χ₁.contDiff).differentiable (by simp) p).hasFDerivAt
    rw [show fderiv ℝ (h t) p = _ from ((d₀.const_mul (1 - σ t)).add (d₁.const_mul (σ t))).fderiv]
    have e₀ : 0 < fderiv ℝ (Prod.snd ∘ χ₀) p (0, 1) := deriv_vertical_pos h₀ m₀ p
    have e₁ : 0 < fderiv ℝ (Prod.snd ∘ χ₁) p (0, 1) := deriv_vertical_pos h₁ m₁ p
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases (Real.smoothTransition.nonneg t).lt_or_eq with hs | hs
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one t)) e₀.le) (mul_pos hs e₁)
    · simp only [σ, ← hs, sub_zero, one_mul, zero_mul, add_zero]
      exact e₀
  have hht : ∀ t, ContDiff ℝ ∞ (h t) := fun t => hh.comp (contDiff_const.prodMk contDiff_id)
  have hmono : ∀ t x, StrictMono fun z => h t (x, z) := fun t x =>
    strictMono_of_hasDerivAt_pos (fun z => ((hht t).differentiable (by simp)
      (x, z)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk (hasDerivAt_id z)))
      fun z => hpos t (x, z)
  have hout : ∀ t p, p ∉ pushRegion → h t p = p.2 := fun t p hp => by
    simp only [h, f₀ p hp, f₁ p hp]
    ring
  set f : ℝ → ℂ × ℝ → ℂ × ℝ := fun t p => (p.1, h t p)
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_isDiffeoPath (f := f)
    ((contDiff_fst.comp contDiff_snd).prodMk hh)
    (fun t => ⟨fun p q e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), e1] at e2 ⊢
      rw [(hmono t q.1).injective e2],
    fun q => by
      obtain ⟨z, hz⟩ : ∃ z, h t (q.1, z) = q.2 := by
        have hb : ∀ z : ℝ, z ∉ Ioo (-9 / 2 : ℝ) (5 / 2) → h t (q.1, z) = z :=
          fun z hz => hout t _ fun hm => hz hm.2
        have hc : Continuous fun z => h t (q.1, z) :=
          (hht t).continuous.comp (continuous_const.prodMk continuous_id)
        rcases le_or_gt q.2 (-5) with hq | hq
        · exact ⟨q.2, hb _ fun hm => by linarith [hm.1]⟩
        rcases le_or_gt 5 q.2 with hq' | hq'
        · exact ⟨q.2, hb _ fun hm => by linarith [hm.2]⟩
        obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (-5 : ℝ) ≤ 5 by norm_num) hc.continuousOn
          (show q.2 ∈ Icc (h t (q.1, -5)) (h t (q.1, 5)) by
            rw [hb _ fun hm => by linarith [hm.1], hb _ fun hm => by linarith [hm.2]]
            exact ⟨hq.le, hq'.le⟩)
        exact ⟨z, hz⟩
      exact ⟨(q.1, z), Prod.ext rfl hz⟩⟩)
    fun t p => by
      have hd : HasFDerivAt (f t) ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ (h t) p)) p :=
        hasFDerivAt_fst.prodMk ((hht t).differentiable (by simp) p).hasFDerivAt
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := Prod.mk_eq_zero.1 hv
      have hv' : v = v.2 • ((0 : ℂ), (1 : ℝ)) := by
        rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
        exact Prod.ext hv1 rfl
      have hv3 : v.2 * fderiv ℝ (h t) p (0, 1) = 0 := by
        have h2 : fderiv ℝ (h t) p v = 0 := hv2
        rwa [hv', map_smul, smul_eq_mul] at h2
      rw [hv', (mul_eq_zero.1 hv3).resolve_right (hpos t p).ne', zero_smul]
  refine ⟨Φ, hΦ, fun t p => by rw [hΦf], fun t x => ?_, fun t p hp => ?_, ?_, ?_,
    fun t p => congrArg Prod.snd (hΦf t p)⟩
  · simpa only [hΦf] using hmono t x
  · rw [hΦf]
    refine Prod.ext (h₀ p).symm ?_
    simp only [f, h, ← hp]
    ring
  · refine Diffeomorph.ext fun p => ?_
    rw [hΦf]
    refine Prod.ext (h₀ p).symm ?_
    simp [f, h, σ]
  · refine Diffeomorph.ext fun p => ?_
    rw [hΦf]
    refine Prod.ext (h₁ p).symm ?_
    simp [f, h, σ]

/-- Two model pushes are joined by model pushes. -/
theorem IsPushModel.exists_path {χ₀ χ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h₀ : IsPushModel χ₀)
    (h₁ : IsPushModel χ₁) :
    ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧ (∀ t, IsPushModel (Φ t)) ∧
      Φ 0 = χ₀ ∧ Φ 1 = χ₁ := by
  obtain ⟨a₀, b₀, c₀, d₀⟩ := h₀
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
  obtain ⟨Φ, hΦ, h1, h2, h3, h4, h5, -⟩ := exists_verticalPath a₀ a₁ b₀ b₁ c₀ c₁
  exact ⟨Φ, hΦ, fun t => ⟨h1 t, h2 t,
    fun p hp => (h3 t p ((c₀ p hp).trans (c₁ p hp).symm)).trans (c₀ p hp),
    fun p hp hz => (h3 t p ((d₀ p hp hz).trans (d₁ p hp hz).symm)).trans (d₀ p hp hz)⟩, h4, h5⟩

/-- A model push is joined to the identity inside its region. -/
theorem IsPushModel.exists_path_refl {χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsPushModel χ) :
    ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧ (∀ t, ∀ p ∉ pushRegion, Φ t p = p) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ ∧ Φ 1 = χ := by
  obtain ⟨a, b, c, -⟩ := h
  obtain ⟨Φ, hΦ, -, -, h3, h4, h5, -⟩ :=
    exists_verticalPath (χ₀ := Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (fun _ => rfl) a
      (fun _ => strictMono_id) b (fun _ _ => rfl) c
  exact ⟨Φ, hΦ, fun t p hp => h3 t p (c p hp).symm, h4, h5⟩

end HandleCalculus.Gamma4

end

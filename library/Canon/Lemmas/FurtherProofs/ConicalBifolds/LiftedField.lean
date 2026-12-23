/-
Bifolds along seams in coordinates in which a given radial field is linear.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamLift

/-!
# Radial fields which lift to a bifold

If a radial field of a seam lifts to a bifold, then it is linear in coordinates in which the bifold
is a quotient by sign changes.

## Main results

* `FoamBifolds.IsLiftedAt.exists_lift`: the lift of a field in coordinates.
* `FoamBifolds.IsFoldedAt.exists_isNormalFrame`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter Function InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

/-- The derivatives of a map and of its inverse. -/
theorem fderiv_fderiv_of_eventually_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {k : W → V} {x : V}
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k (f x)) (h : ∀ᶠ y in 𝓝 x, k (f y) = y)
    (v : V) : fderiv ℝ k (f x) (fderiv ℝ f x v) = v :=
  DFunLike.congr_fun ((hk.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq h)) v

variable {S Z : Set SpaceTime} {E : SpaceTime → SpaceTime} {p v w : SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ ψ' k : SpaceTime → SpaceTime}
  {m m' : ℝ → Fin 3 → Space} {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S}

/-- Bifolds are folded in all coordinates which differ by maps that lift. -/
theorem IsFoldedAt.of_isFoldMap (hA : IsFoldedAt A ψ m) (h : IsFoldMap id ψ' m' ψ m) :
    IsFoldedAt A ψ' m' := by
  obtain ⟨i, φ, hi, hφ, hc⟩ := hA
  obtain ⟨g, h0, hg, hgc⟩ := h
  rw [← h0] at hφ hi hc
  refine ⟨i, φ ∘ g, hi, hg.comp (g := φ) _ _ hφ, ?_⟩
  filter_upwards [hgc, hg.contMDiffAt.continuousAt.eventually hc] with q h1 h2 using h2.trans h1

/-- The lift of a vector field in the coordinates of a seam. -/
theorem IsLiftedAt.exists_lift (hE : IsLiftedAt A E (ψ 0)) (hA : IsFoldedAt A ψ m)
    (hψ : IsSeamFrame S Z ψ m) (hk : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ ψ q ∧ ContDiffAt ℝ ∞ k (ψ q) ∧
      k (ψ q) = q ∧ ∀ v, fderiv ℝ k (ψ q) (fderiv ℝ ψ q v) = v) :
    ∃ X' : SpaceTime → SpaceTime, (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ X' q) ∧
      ∀ᶠ q in 𝓝 0, IsFree (Finset.univ : Finset (Fin 3)) q.2 →
        fderiv ℝ (seamChart id m) q (X' q) =
          fderiv ℝ k (ψ (seamChart id m q)) (E (ψ (seamChart id m q))) := by
  obtain ⟨i, φ, hi, hφ, hc⟩ := hA
  obtain ⟨j, F, x, hx, hxz, hF⟩ := hE
  obtain ⟨θ, rfl, hθ, hθc⟩ := BifoldAtlas.exists_isLocalDiffeomorphAt hi hx
    ((hc.self_of_nhds.trans seamChart_zero).trans hxz.symm)
  have hφ' := hφ.comp (g := θ) _ _ hθ
  obtain ⟨κ, hκ, hκ'⟩ := exists_inverse_of_isLocalDiffeomorphAt hφ'
  have ht := hφ'.contMDiffAt.continuousAt.tendsto
  have hQ := tendsto_seamChart hψ.directions
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have hc' : ∀ᶠ q in 𝓝 0, A.chart j ((θ ∘ φ) q) = ψ (seamChart id m q) := by
    filter_upwards [hc, hφ.contMDiffAt.continuousAt.eventually hθc] with q h2 h3
    exact h3.trans h2
  refine ⟨fun q => fderiv ℝ κ ((θ ∘ φ) q) (F ((θ ∘ φ) q)), ?_, ?_⟩
  · filter_upwards [hκ, ht.eventually hF] with q h2 h3
    exact ((h2.2.1.fderiv_right (by simp)).comp q h2.1).clm_apply (h3.1.comp q h2.1)
  · filter_upwards [hκ, ht.eventually hκ'.eventually_nhds, ht.eventually hF, hc'.eventually_nhds,
      ht.eventually ((A.isOpen_domain j).mem_nhds hx), h1.eventually hψ.directions,
      hQ.eventually hψ.mem_iff, hQ.eventually hk] with q h2 h3 h4 h5 h6 h7 h8 h9 hq
    have h10 : IsFree (A.axes j) ((θ ∘ φ) q) := by
      rw [← not_not (a := IsFree (A.axes j) _), ← A.chart_mem_iff j _ h6, h5.self_of_nhds, h8.1]
      exact fun h => (fold_mem_rays_iff h7.2.1 h7.2.2 _).1 h hq
    have h11 := ((A.contMDiffAt_chart j _ h6 h10).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h12 := ((contDiffAt_seamChart h7 (ne_zero_of_isFree hq)).differentiableAt
      (by simp)).hasFDerivAt
    have h13 := (HasFDerivAt.comp (g := ψ) q (h9.1.differentiableAt (by simp)).hasFDerivAt
      h12).unique ((h11.comp q (h2.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (h5.mono fun _ h => h.symm))
    have h14 := fderiv_fderiv_of_eventually_eq (k := θ ∘ φ) (h2.2.1.differentiableAt (by simp))
      (by rw [h2.2.2.1]; exact h2.1.differentiableAt (by simp)) h3 (F ((θ ∘ φ) q))
    rw [h2.2.2.1] at h14
    have h15 := DFunLike.congr_fun h13 (fderiv ℝ κ ((θ ∘ φ) q) (F ((θ ∘ φ) q)))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h14, (h4.2 h10),
      h5.self_of_nhds] at h15
    rw [← h15, h9.2.2.2]

/-- The form vanishes on vectors which are tangent to the seam. -/
theorem IsRadialData.apply_eq_zero (h : IsRadialData S Z E G p) (hp : p ∈ Z)
    (hv : IsTangentAt Z p v) : G p v w = 0 := by
  obtain ⟨h1, h2⟩ := h.inner.self_of_nhds hp
  let B : LinearMap.BilinForm ℝ SpaceTime := LinearMap.mk₂ ℝ (fun v w => G p v w)
    (by simp) (by simp) (by simp) (by simp)
  have h3 := B.apply_sq_le_of_symm (fun v => (h2 v).1) ⟨fun v w => h1 v w⟩ v w
  rw [show B v v = 0 from (h2 v).2.2 hv, zero_mul] at h3
  exact pow_eq_zero_iff two_ne_zero |>.1 (h3.antisymm (sq_nonneg _))

/-- If the inner products are standard in coordinates in which the bifold is a quotient, then only
the radial field has to be made linear. -/
theorem IsFoldedAt.exists_isNormalFrame_of_inner (hA : IsFoldedAt A ψ m) (hψ : IsSeamFrame S Z ψ m)
    (h : IsRadialData S Z E G (ψ 0)) (hE : IsLiftedAt A E (ψ 0))
    (hG : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v w : Space,
      G (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, v)) (fderiv ℝ ψ (s, 0) (0, w)) = ⟪v, w⟫) :
    ∃ ψ', ψ' 0 = ψ 0 ∧ IsNormalFrame S Z E G ψ' m ∧ IsFoldedAt A ψ' m := by
  obtain ⟨k, hk, hk'⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ.isLocalDiffeomorphAt
  obtain ⟨X', hX', hl⟩ := hE.exists_lift hA hψ hk
  have hX := h.isRadialAt hk hk' (hψ.mem_iff.mono fun q hq => hq.2)
  obtain ⟨e, e', he, he', hee⟩ := exists_isLinearisationAt_lift hψ.directions hX hX' hl
  have hed := he.isLocalDiffeomorphAt
  have he0 : e 0 = 0 := he.2.self_of_nhds.1
  have he'0 : e' 0 = 0 := he'.2.self_of_nhds.1
  have het : Tendsto e (𝓝 0) (𝓝 0) := by
    have h1 := hed.contMDiffAt.continuousAt.tendsto
    rwa [he.2.self_of_nhds.1] at h1
  refine ⟨ψ ∘ e, by rw [comp_apply, he0], ⟨⟨?_, hψ.directions, ?_⟩, ?_, ?_⟩,
    hA.of_isFoldMap ⟨e', he'0, he'.isLocalDiffeomorphAt, hee.mono fun q hq => congrArg ψ hq.symm⟩⟩
  · refine hed.comp (g := ψ) _ _ ?_
    exact he0.symm ▸ hψ.isLocalDiffeomorphAt
  · filter_upwards [het.eventually hψ.mem_iff, he.eventually_snd_eq_zero_iff,
      eventually_mem_rays_iff hψ.directions hed he'.isLocalDiffeomorphAt he'0 hee
        he'.eventually_snd_eq_zero_iff] with q h1 h2 h3
    exact ⟨h1.1.trans h3, h1.2.trans h2⟩
  · filter_upwards [he.1, het.eventually hk, het.eventually
      (hψ.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually hk'.eventually_nhds)]
      with q h1 h2 h3
    have h4 := fderiv_fderiv_of_eventually_eq (k := ψ) (h2.2.1.differentiableAt (by simp))
      (by rw [h2.2.2.1]; exact h2.1.differentiableAt (by simp)) h3 (E (ψ (e q)))
    rw [h2.2.2.1] at h4
    rw [fderiv_comp q (h2.1.differentiableAt (by simp)) (h1.1.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, h1.2, h4, comp_apply]
  · have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
      (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
    filter_upwards [he.2, hG, hs.eventually he.1, hs.eventually hk,
      hs.eventually hψ.mem_iff.eventually_nhds, hs.eventually
        (hψ.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually h.eventually)]
      with s h1 h2 h3 h4 h5 h6 v w
    have h7 (v : Space) : ∃ t, IsTangentAt Z (ψ (s, 0)) t ∧
        fderiv ℝ (ψ ∘ e) (s, 0) (0, v) = t + fderiv ℝ ψ (s, 0) (0, v) := by
      refine ⟨fderiv ℝ ψ (s, 0) ((fderiv ℝ e (s, 0) (0, v)).1, 0),
        ((isTangentAt_line_iff rfl).2 rfl).map h4.1 (h5.mono fun x hx => hx.2.2), ?_⟩
      rw [fderiv_comp (s, (0 : Space)) (by rw [h1.1]; exact h4.1.differentiableAt (by simp))
        (h3.1.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, h1.1, ← map_add]
      congr 1
      exact Prod.ext (add_zero _).symm ((h1.2 v).trans (zero_add v).symm)
    obtain ⟨t, ht, hv⟩ := h7 v
    obtain ⟨t', ht', hw⟩ := h7 w
    have hZ : ψ (s, 0) ∈ Z := h5.self_of_nhds.2.2 rfl
    have h8 (w : SpaceTime) : G (ψ (s, 0)) w t' = 0 := by
      rw [(h6.inner.self_of_nhds hZ).1, h6.apply_eq_zero hZ ht']
    have h9 (w : SpaceTime) : G (ψ (s, 0)) t w = 0 := h6.apply_eq_zero hZ ht
    simp [hv, hw, h1.1, h2, h8, h9]

/-- The derivative of a dilation of space by a factor which depends on the point of the line. -/
theorem fderiv_fst_smul_snd {b : ℝ → ℝ} {s : ℝ} (hb : ContDiffAt ℝ ∞ b s) (v : SpaceTime) :
    fderiv ℝ (fun q : SpaceTime => (q.1, b q.1 • q.2)) (s, 0) v = (v.1, b s • v.2) := by
  have h1 := HasFDerivAt.comp (f := fun q : SpaceTime => q.1) (s, (0 : Space))
    (hb.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : Space)))).prodMk (h1.smul hasFDerivAt_snd)
  refine (DFunLike.congr_fun h2.fderiv v).trans ?_
  simp

/-- These dilations are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_fst_smul_snd {b : ℝ → ℝ}
    (hb : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ b s ∧ 0 < b s) :
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞
      (fun q : SpaceTime => (q.1, b q.1 • q.2)) 0 := by
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have h2 : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q : SpaceTime => (q.1, b q.1 • q.2)) q := by
    filter_upwards [h1.eventually hb] with q hq
    exact contDiffAt_fst.prodMk ((hq.1.comp q contDiffAt_fst).smul contDiffAt_snd)
  have h3 : Injective (fderiv ℝ (fun q : SpaceTime => (q.1, b q.1 • q.2)) 0) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h4 := (fderiv_fst_smul_snd hb.self_of_nhds.1 v).symm.trans hv
    rw [Prod.ext_iff] at h4
    exact Prod.ext h4.1 ((smul_eq_zero.1 h4.2).resolve_left hb.self_of_nhds.2.ne')
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective h2
    (h2.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      ⟨h3, LinearMap.injective_iff_surjective.1 h3⟩

/-- If a radial field lifts to the bifold, then it is the radial field in some coordinates in which
the bifold is a quotient by sign changes. -/
theorem IsFoldedAt.exists_isNormalFrame (hA : IsFoldedAt A ψ m) (hψ : IsSeamFrame S Z ψ m)
    (h : IsRadialData S Z E G (ψ 0)) (hE : IsLiftedAt A E (ψ 0))
    (hG : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ v w : Space,
      G (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, v)) (fderiv ℝ ψ (s, 0) (0, w)) = c * ⟪v, w⟫) :
    ∃ ψ' m', ψ' 0 = ψ 0 ∧ IsNormalFrame S Z E G ψ' m' ∧ IsFoldedAt A ψ' m' := by
  let x : Space := EuclideanSpace.single 0 1
  have hx : ⟪x, x⟫ = 1 := by simp [x]
  let g (s : ℝ) : ℝ := G (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, x)) (fderiv ℝ ψ (s, 0) (0, x))
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ.isLocalDiffeomorphAt
  have hg : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ g s ∧ 0 < g s ∧ ∀ v w : Space,
      G (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, v)) (fderiv ℝ ψ (s, 0) (0, w)) = g s * ⟪v, w⟫ := by
    filter_upwards [hG, hs.eventually hk, hs.eventually
      (hψ.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually h.smooth)]
      with s ⟨c, hc, h1⟩ h2 h3
    have h4 : g s = c := (h1 x x).trans (by rw [hx, mul_one])
    have h5 : ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ ψ (s, 0) (0, x)) s :=
      (ContDiffAt.comp s (h2.1.fderiv_right (by simp)) (by fun_prop)).clm_apply contDiffAt_const
    exact ⟨((h3.2.comp s (h2.1.comp s (by fun_prop))).clm_apply h5).clm_apply h5, h4.symm ▸ hc,
      h4.symm ▸ h1⟩
  let r (s : ℝ) : ℝ := (√√(g s))⁻¹
  have hr : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ r s ∧ 0 < r s ∧ g s * (r s ^ 2 * r s ^ 2) = 1 := by
    filter_upwards [hg] with s ⟨h1, h2, _⟩
    have h3 := Real.sqrt_pos.2 h2
    have h4 := Real.sqrt_pos.2 h3
    refine ⟨((h1.sqrt h2.ne').sqrt h3.ne').inv h4.ne', inv_pos.2 h4, ?_⟩
    rw [inv_pow, Real.sq_sqrt h3.le, ← sq, inv_pow, Real.sq_sqrt h2.le, mul_inv_cancel₀ h2.ne']
  have hr2 : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ (fun s => r s ^ 2) s ∧ 0 < r s ^ 2 :=
    hr.mono fun s hs => ⟨hs.1.pow 2, pow_pos hs.2.1 2⟩
  let δ (q : SpaceTime) : SpaceTime := (q.1, r q.1 ^ 2 • q.2)
  have hδ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ δ 0 :=
    isLocalDiffeomorphAt_fst_smul_snd hr2
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hδt : Tendsto δ (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto δ (𝓝 0) (𝓝 (δ 0)) := hδ.contMDiffAt.continuousAt
    rwa [hδ0] at h1
  have h0 : (ψ ∘ δ) 0 = ψ 0 := by rw [comp_apply, hδ0]
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have h2 : IsFoldedAt A (ψ ∘ δ) m := by
    refine hA.of_isFoldMap ⟨fun q => (q.1, r q.1 • q.2), by simp,
      isLocalDiffeomorphAt_fst_smul_snd (hr.mono fun s hs => ⟨hs.1, hs.2.1⟩), ?_⟩
    filter_upwards [h1.eventually hr] with q hq
    exact congrArg ψ (Prod.ext rfl (fold_smul hq.2.1.le q.2))
  have h3 : IsSeamFrame S Z (ψ ∘ δ) m := by
    refine ⟨hδ.comp (g := ψ) _ _ (hδ0.symm ▸ hψ.isLocalDiffeomorphAt), hψ.directions, ?_⟩
    filter_upwards [hδt.eventually hψ.mem_iff, h1.eventually hr2] with q h2 ⟨_, h3⟩
    refine ⟨h2.1.trans (exists_congr fun i => ⟨?_, ?_⟩), h2.2.trans (smul_eq_zero_iff_right h3.ne')⟩
    · rintro ⟨t, ht, h⟩
      refine ⟨(r q.1 ^ 2)⁻¹ * t, by positivity, ?_⟩
      rw [mul_smul, ← h, inv_smul_smul₀ h3.ne']
    · rintro ⟨t, ht, h⟩
      exact ⟨r q.1 ^ 2 * t, by positivity, by simp only [δ, h, mul_smul]⟩
  obtain ⟨ψ', h4, h5⟩ := h2.exists_isNormalFrame_of_inner h3 (h0.symm ▸ h) (h0.symm ▸ hE) (by
    filter_upwards [hg, hr, hr2, hs.eventually hk] with s h4 h5 h6 h7 v w
    have h8 : δ (s, 0) = (s, 0) := Prod.ext rfl (smul_zero _)
    have h9 (v : Space) : fderiv ℝ (ψ ∘ δ) (s, 0) (0, v) = r s ^ 2 • fderiv ℝ ψ (s, 0) (0, v) := by
      have h10 : DifferentiableAt ℝ δ (s, 0) := (contDiffAt_fst.prodMk
        ((h6.1.comp (s, (0 : Space)) contDiffAt_fst).smul contDiffAt_snd)).differentiableAt
          (n := ∞) (by simp)
      rw [fderiv_comp (s, (0 : Space)) (by rw [h8]; exact h7.1.differentiableAt (by simp)) h10,
        ContinuousLinearMap.comp_apply, h8, fderiv_fst_smul_snd h6.1, ← map_smul]
      simp
    simp only [h9, comp_apply, h8, map_smul, smul_apply, smul_eq_mul, h4.2.2]
    linear_combination ⟪v, w⟫ * h5.2.2)
  exact ⟨ψ', m, h4.trans h0, h5⟩

end FoamBifolds

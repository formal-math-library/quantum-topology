/-
Smooth discs of the plane with a common centre are isotopic.
-/
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Smooth discs with a common centre

Two smooth discs with the same centre in an open cell of the plane have isotopic boundaries, by an
isotopy with compact support in the cell and off the centre.

For a round disc in the plane about the origin and any other disc, the disc theorem makes a
parametrisation of the second disc the end of an isotopy of the plane; the translates of its stages
that fix the origin move the round circle off the origin, and this motion of the circle extends.

## Main results

* `FurtherNotions.AnnularCobordism.exists_smoothDisc_center`: a smooth Jordan curve bounds a smooth disc
  whose centre is a given point inside the curve.
* `FurtherNotions.AnnularCobordism.IsSmoothDisc.exists_isSupportedFamily`: the isotopy.
-/

open Set Metric Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- A smooth disc of the plane: a map that embeds a neighbourhood of the closed unit disc
smoothly. -/
def IsSmoothDisc (β : ℂ → ℂ) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ closedBall 0 1 ⊆ O ∧ ContDiffOn ℝ ∞ β O ∧ InjOn β O ∧
    ∀ z ∈ O, Bijective (fderiv ℝ β z)

/-- A smooth Jordan curve around a point bounds a smooth disc of which this point is the
centre. -/
theorem exists_smoothDisc_center {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) {q : ℂ}
    (hq : q ∈ Jordan.inside (range γ)) :
    ∃ β : ℂ → ℂ, IsSmoothDisc β ∧ β '' sphere 0 1 = range γ ∧
      β '' closedBall 0 1 = Jordan.cell (range γ) ∧ β 0 = q := by
  obtain ⟨β, O, hβ, hO, hOb, hβi, hβd, hβs, hβin, hβc⟩ := PlaneCurve.exists_smoothDisc hγ hinj hsm
  obtain ⟨p, hp, hpq⟩ := hβin.symm ▸ hq
  have hb : ∀ z ∈ O, Bijective (fderiv ℝ β z) := fun z hz =>
    ⟨hβd z hz, (LinearMap.injective_iff_surjective (f := (fderiv ℝ β z : ℂ →ₗ[ℝ] ℂ))).1 (hβd z hz)⟩
  -- move the point of the disc over `q` to the centre
  obtain ⟨P, hP, hPp⟩ := exists_isSupportedFamily_apply_eq (U := ball (0 : ℂ) 1) isOpen_ball
    (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) hp
  have hPs : ∀ z ∉ ball (0 : ℂ) 1, P 1 z = z := fun z hz => hP.eq_of_notMem 1 hz
  have hPb : P 1 '' ball 0 1 = ball 0 1 := by
    refine Subset.antisymm (hP.mapsTo 1).image_subset fun z hz => ?_
    obtain ⟨w, rfl⟩ := (hP.bijective 1).2 z
    exact mem_image_of_mem _ ((hP.mem_iff 1 w).1 hz)
  have hPsph : P 1 '' sphere 0 1 = sphere 0 1 :=
    (image_congr fun z hz => hPs z fun h => (mem_ball_zero_iff.1 h).ne
      (mem_sphere_zero_iff_norm.1 hz)).trans (image_id' _)
  have hPc : P 1 '' closedBall 0 1 = closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, hPb, hPsph]
  refine ⟨β ∘ P 1, ⟨P 1 ⁻¹' O, hO.preimage (hP.contDiff 1).continuous,
    fun z hz => hOb (hPc ▸ mem_image_of_mem _ hz), (hβ.comp (hP.contDiff 1)).contDiffOn,
    fun z hz w hw e => (hP.bijective 1).1 (hβi hz hw e), fun z hz => ?_⟩, ?_, ?_, ?_⟩
  · rw [fderiv_comp z (hβ.differentiable (by simp) _) ((hP.contDiff 1).differentiable (by simp) _)]
    exact (hb _ hz).comp (hP.bijective_fderiv 1 z)
  · rw [image_comp, hPsph, hβs]
  · rw [image_comp, hPc, hβc]
  · rw [comp_apply, hPp, hpq]

/-- The boundary of a smooth disc with centre at the origin is isotopic, off the origin, to any
round circle. -/
theorem exists_isSupportedFamily_disc {β : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hOb : closedBall 0 1 ⊆ O) (hβ : ContDiffOn ℝ ∞ β O) (hβi : InjOn β O)
    (hβd : ∀ z ∈ O, Bijective (fderiv ℝ β z)) (hβ0 : β 0 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily {0}ᶜ Θ ∧ Θ 1 '' sphere 0 r = β '' sphere 0 1 := by
  -- after a reflection of the disc, the parametrisation keeps the orientation
  wlog hdet : 0 < (fderiv ℝ β 0).det generalizing β O
  · have h0O : (0 : ℂ) ∈ O := hOb (mem_closedBall_self zero_le_one)
    have hne : (fderiv ℝ β 0).det ≠ 0 :=
      (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ β 0 : ℂ →ₗ[ℝ] ℂ)
        (hβd 0 h0O))).ne_zero
    set A : ℂ ≃L[ℝ] ℂ := Complex.conjCLE
    have hd : ∀ z, A z ∈ O → fderiv ℝ (β ∘ A) z = (fderiv ℝ β (A z)).comp (A : ℂ →L[ℝ] ℂ) :=
      fun z hz => ((hβ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
        A.hasFDerivAt |>.fderiv
    have hAdet : (A : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
    have hAs : A '' sphere 0 1 = sphere 0 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [A] using hw
      · exact fun hz => ⟨A z, by simpa [A] using hz, by simp [A]⟩
    obtain ⟨Θ, hΘ, hΘs⟩ := this (β := β ∘ A) (O := A ⁻¹' O) (hO.preimage A.continuous)
      (fun z hz => hOb (by simpa [A] using hz)) (hβ.comp A.contDiff.contDiffOn fun z hz => hz)
      (fun z hz w hw e => A.injective (hβi hz hw e))
      (fun z hz => by
        rw [hd z hz]
        exact (hβd _ hz).comp A.bijective)
      (by rw [comp_apply, map_zero, hβ0])
      (by
        rw [hd 0 (by rwa [map_zero]), map_zero]
        have h1 : ((fderiv ℝ β 0).comp (A : ℂ →L[ℝ] ℂ)).det =
            (fderiv ℝ β 0).det * (A : ℂ →L[ℝ] ℂ).det := LinearMap.det_comp _ _
        rw [h1, hAdet]
        linarith [lt_of_le_of_ne (not_lt.1 hdet) hne])
    exact ⟨Θ, hΘ, by rw [hΘs, image_comp, hAs]⟩
  obtain ⟨Θ, hΘ, hΘβ⟩ := exists_supportedFamily_eqOn_ball hO hOb hβ hβi hβd hdet
  have hΘe : ∀ z ∈ closedBall (0 : ℂ) 1, Θ 1 z = β z := fun z hz => hΘβ.self_of_nhdsSet z hz
  have hΘ0 : Θ 1 0 = 0 := by rw [hΘe 0 (mem_closedBall_self zero_le_one), hβ0]
  -- the stages, shifted so as to fix the origin, after a dilation
  let c : ℝ → ℝ := fun t => Real.exp (-(t * Real.log r))
  have hc : ContDiff ℝ ∞ c := Real.contDiff_exp.comp (contDiff_id.mul contDiff_const).neg
  have hc0 : ∀ t, c t ≠ 0 := fun t => (Real.exp_pos _).ne'
  let f : ℝ → ℂ → ℂ := fun t z => Θ t (c t • z) - Θ t 0
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    (hΘ.1.comp (contDiff_fst.prodMk ((hc.comp contDiff_fst).smul contDiff_snd))).sub
      (hΘ.1.comp (contDiff_fst.prodMk contDiff_const))
  have hfd : ∀ t z, Bijective (fderiv ℝ (f t) z) := fun t z => by
    have h1 : HasFDerivAt (fun z : ℂ => c t • z) (c t • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_smul (c t)
    have h2 : fderiv ℝ (f t) z =
        (fderiv ℝ (Θ t) (c t • z)).comp (c t • ContinuousLinearMap.id ℝ ℂ) :=
      ((((hΘ.contDiff t).differentiable (by simp) _).hasFDerivAt.comp z h1).sub_const _).fderiv
    rw [h2]
    refine (hΘ.bijective_fderiv t _).comp ?_
    exact (Units.mk0 (c t) (hc0 t) • (LinearEquiv.refl ℝ ℂ) : ℂ ≃ₗ[ℝ] ℂ).bijective
  have hfi : ∀ t, Injective (f t) := fun t z w h =>
    smul_right_injective ℂ (hc0 t) ((hΘ.bijective t).1 (sub_left_injective h))
  have hf0 : ∀ t, f t 0 = 0 := fun t => by simp [f]
  have hne : ∀ t, ∀ z ∈ sphere (0 : ℂ) r, f t z ≠ 0 := fun t z hz h => by
    have h1 : z = 0 := hfi t (h.trans (hf0 t).symm)
    rw [h1, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hr.ne hz
  obtain ⟨Ψ, τ, hΨ, -, -, -, hτ1, -, hΨf⟩ :=
    exists_supportedFamily_extending (K := sphere (0 : ℂ) r) (W := univ) (O := {0}ᶜ) (V := ∅)
      (isCompact_sphere 0 r) isOpen_univ (subset_univ _) hf.contDiffOn
      (fun z _ => by simp [f, c, hΘ.2.1]) isOpen_compl_singleton isOpen_empty
      (fun _ _ h => h.1.elim) (fun t _ => (hfi t).injOn) (fun t _ z _ => hfd t z)
      fun t _ z hz => Or.inl (hne t z hz)
  have hc1 : c 1 = r⁻¹ := by
    simp only [c, one_mul]
    rw [Real.exp_neg, Real.exp_log hr]
  have hΨe : ∀ z ∈ sphere (0 : ℂ) r, r⁻¹ • z ∈ sphere (0 : ℂ) 1 ∧ Ψ 1 z = β (r⁻¹ • z) := by
    intro z hz
    have hz1 : r⁻¹ • z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_smul, hz, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    refine ⟨hz1, ?_⟩
    rw [hΨf.self_of_nhdsSet z hz 1, hτ1]
    simp only [f, hc1, hΘ0, sub_zero]
    exact hΘe _ (sphere_subset_closedBall hz1)
  refine ⟨Ψ, hΨ, ?_⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨r⁻¹ • z, (hΨe z hz).1, (hΨe z hz).2.symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hz1 : r • z ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_smul, hz, Real.norm_of_nonneg hr.le, mul_one]
    refine ⟨r • z, hz1, ?_⟩
    rw [(hΨe _ hz1).2, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- **Two smooth discs with the same centre in an open cell are isotopic.**  Their boundaries are
isotopic in the cell and off the centre. -/
theorem IsSmoothDisc.exists_isSupportedFamily {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφi : Injective φ)
    (hφd : ∀ z, Bijective (fderiv ℝ φ z)) {β₁ β₂ : ℂ → ℂ} (h₁ : IsSmoothDisc β₁)
    (h₂ : IsSmoothDisc β₂) (e₁ : β₁ 0 = φ 0) (e₂ : β₂ 0 = φ 0)
    (hr₁ : β₁ '' closedBall 0 1 ⊆ range φ) (hr₂ : β₂ '' closedBall 0 1 ⊆ range φ) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily (range φ \ {φ 0}) Θ ∧
      Θ 1 '' (β₁ '' sphere 0 1) = β₂ '' sphere 0 1 := by
  obtain ⟨hro, hψ⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hφ.contDiffOn
    hφi.injOn fun z _ => hφd z
  set ψ : ℂ → ℂ := invFunOn φ univ
  rw [image_univ] at hro hψ
  have hψφ : ∀ z, ψ (φ z) = z := fun z => hφi.injOn.leftInvOn_invFunOn (mem_univ z)
  have hφψ : ∀ w ∈ range φ, φ (ψ w) = w := by
    rintro _ ⟨z, rfl⟩
    rw [hψφ]
  have hψd : ∀ w ∈ range φ, Bijective (fderiv ℝ ψ w) := by
    rintro _ ⟨z, rfl⟩
    have h1 : (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z ((hψ.contDiffAt (hro.mem_nhds (mem_range_self z))).differentiableAt
        (by simp)) (hφ.differentiable (by simp) z), show ψ ∘ φ = id from funext hψφ, fderiv_id]
    refine (Bijective.of_comp_iff _ (hφd z)).1 ?_
    rw [← ContinuousLinearMap.coe_comp, h1]
    exact bijective_id
  -- each disc, read in the coordinates of the cell, is round up to isotopy
  have key : ∀ β : ℂ → ℂ, IsSmoothDisc β → β 0 = φ 0 → β '' closedBall 0 1 ⊆ range φ →
      ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily {0}ᶜ Θ ∧
        Θ 1 '' sphere 0 1 = ψ '' (β '' sphere 0 1) := by
    rintro β ⟨O, hO, hOb, hβ, hβi, hβd⟩ h0 hr
    rw [← image_comp]
    refine exists_isSupportedFamily_disc (β := ψ ∘ β)
      (hβ.continuousOn.isOpen_inter_preimage hO hro)
      (subset_inter hOb (image_subset_iff.1 hr))
      (hψ.comp (hβ.mono inter_subset_left) fun z hz => hz.2)
      (fun z hz w hw e => hβi hz.1 hw.1 ?_) (fun z hz => ?_)
      (by rw [comp_apply, h0, hψφ]) one_pos
    · rw [← hφψ _ hz.2, ← hφψ _ hw.2]
      exact congrArg φ e
    · rw [fderiv_comp z ((hψ.contDiffAt (hro.mem_nhds hz.2)).differentiableAt (by simp))
        ((hβ.contDiffAt (hO.mem_nhds hz.1)).differentiableAt (by simp))]
      exact (hψd _ hz.2).comp (hβd z hz.1)
  obtain ⟨Θ₁, hΘ₁, hs₁⟩ := key β₁ h₁ e₁ hr₁
  obtain ⟨Θ₂, hΘ₂, hs₂⟩ := key β₂ h₂ e₂ hr₂
  obtain ⟨Θ₁', hΘ₁', hinv⟩ := hΘ₁.exists_inverse
  obtain ⟨R, hR, hRe⟩ := (hΘ₂.comp hΘ₁').exists_conj isOpen_compl_singleton hφ.contDiffOn
    hφi.injOn fun z _ => hφd z
  rw [image_compl_eq_range_sdiff_image hφi, image_singleton] at hR
  have hne : ∀ β : ℂ → ℂ, IsSmoothDisc β → β 0 = φ 0 → ∀ z ∈ sphere (0 : ℂ) 1, β z ≠ φ 0 := by
    rintro β ⟨O, -, hOb, -, hβi, -⟩ h0 z hz h
    rw [hβi (hOb (sphere_subset_closedBall hz)) (hOb (mem_closedBall_self zero_le_one))
      (h.trans h0.symm)] at hz
    simp at hz
  refine ⟨R, hR, ?_⟩
  have h3 : ∀ β : ℂ → ℂ, β '' closedBall 0 1 ⊆ range φ →
      φ '' (ψ '' (β '' sphere 0 1)) = β '' sphere 0 1 := fun β hr => by
    rw [← image_comp]
    refine (image_congr fun w hw => hφψ w ?_).trans (image_id' _)
    exact hr (image_mono sphere_subset_closedBall hw)
  have h4 : Θ₁' 1 '' (ψ '' (β₁ '' sphere 0 1)) = sphere 0 1 := by
    rw [← hs₁, ← image_comp]
    exact (image_congr fun w _ => (hinv 1 w).1).trans (image_id' _)
  have h5 : ∀ w ∈ ψ '' (β₁ '' sphere 0 1), R 1 (φ w) = φ (Θ₂ 1 (Θ₁' 1 w)) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine hRe 1 _ fun h => hne β₁ h₁ e₁ z hz ?_
    rw [← hφψ _ (hr₁ (mem_image_of_mem _ (sphere_subset_closedBall hz))), mem_singleton_iff.1 h]
  calc R 1 '' (β₁ '' sphere 0 1)
      = (fun w => φ (Θ₂ 1 (Θ₁' 1 w))) '' (ψ '' (β₁ '' sphere 0 1)) := by
        rw [← image_congr h5, ← image_image (R 1) φ, h3 β₁ hr₁]
    _ = φ '' (Θ₂ 1 '' (Θ₁' 1 '' (ψ '' (β₁ '' sphere 0 1)))) := by
        rw [image_image φ, image_image (fun w => φ (Θ₂ 1 w))]
    _ = β₂ '' sphere 0 1 := by rw [h4, hs₂, h3 β₂ hr₂]

end FurtherNotions.AnnularCobordism

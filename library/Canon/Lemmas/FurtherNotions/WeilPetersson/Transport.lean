import Canon.Lemmas.FurtherNotions.WeilPetersson.CoMetric
import Canon.Lemmas.FurtherNotions.WeilPetersson.InvariantField

/-!
# Dual quadratic differentials in another covering of the metric

Two coverings `p` and `q` of isotopic metrics are related by `k (p z) = q (g • z)`, where `k` is a
homeomorphism of the surface isotopic to the identity and `g` a matrix of `SL(2, ℝ)`.  Quadratic
differentials, deformations and the co-metric of `q` are carried to those of `p` by the change of
coordinates `g`.

## Main results

* `FurtherNotions.WeilPetersson.IsDeformation.slash`: the deformations.
* `FurtherNotions.WeilPetersson.coMetric_slash`: the co-metric.
* `FurtherNotions.WeilPetersson.IsDual.slash`: the dual quadratic differentials.
-/

open UpperHalfPlane MeasureTheory Teichmuller
open scoped MatrixGroups ModularForm ComplexConjugate Pointwise

namespace FurtherNotions.WeilPetersson

section Field

variable {W : ℍ → ℂ} (g : SL(2, ℝ))

/-- A differentiable vector field is differentiable in every coordinate. -/
theorem contDiffOn_slash (hW : ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im}) :
    ContDiffOn ℝ 1 ((W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) ∘ ofComplex) {z | 0 < z.im} := by
  have hd (w : ℂ) (hw : 0 < w.im) : (g 1 0 : ℂ) * w + g 1 1 ≠ 0 := denom_ne_zero g ⟨w, hw⟩
  have hm (w : ℂ) (hw : 0 < w.im) : ((g • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) =
      ((g 0 0 : ℂ) * w + g 0 1) * ((g 1 0 : ℂ) * w + g 1 1)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff (hd w hw)]
    exact coe_smul_mul_denom g ⟨w, hw⟩
  have h1 : ContDiffOn ℝ 1 (fun w : ℂ => ((g 0 0 : ℂ) * w + g 0 1) * ((g 1 0 : ℂ) * w + g 1 1)⁻¹)
      {z | 0 < z.im} :=
    ContDiffOn.mul (by fun_prop) (ContDiffOn.inv (by fun_prop) hd)
  refine ((hW.comp h1 fun w hw => ?_).mul (g := fun w : ℂ => ((g 1 0 : ℂ) * w + g 1 1) ^ 2)
    (by fun_prop)).congr fun w hw => ?_
  · rw [← hm w hw]
    exact UpperHalfPlane.im_pos _
  · rw [Function.comp_apply, ofComplex_apply_of_im_pos hw, slash_coe_apply, Function.comp_apply,
      ← hm w hw, Function.comp_apply, ofComplex_apply]
    rfl

/-- The Beltrami differential in another coordinate. -/
theorem beltrami_slash {z : ℍ} (hW : DifferentiableAt ℝ (W ∘ ofComplex) (g • z : ℍ)) :
    beltrami (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z * conj (denom g z) ^ 2 =
      denom g z ^ 2 * beltrami W (g • z) := by
  have h0 := denom_ne_zero (g : GL (Fin 2) ℝ) z
  have h1 : W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ) = fun z : ℍ => denom g z ^ 2 * W (g • z) :=
    funext fun z => by rw [slash_coe_apply, mul_comm, neg_neg, zpow_ofNat]
  have h2 : DifferentiableAt ℂ ((fun z : ℍ => denom g z ^ 2) ∘ ofComplex) z := by
    refine (hasDerivAt_denom_zpow (g : GL (Fin 2) ℝ) 2
      z).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (zpow_ofNat _ 2).symm
  have h3 : DifferentiableAt ℝ ((fun z : ℍ => W (g • z)) ∘ ofComplex) z := by
    have h4 := (hasStrictDerivAt_smul (g := (g : GL (Fin 2) ℝ)) (by simp) z).hasDerivAt
    have h5 : (fun z : ℍ => W (g • z)) ∘ ofComplex =
        (W ∘ ofComplex) ∘ fun w => ((g • ofComplex w : ℍ) : ℂ) := funext fun w => by simp
    rw [h5]
    refine DifferentiableAt.comp (z : ℂ) ?_ (h4.differentiableAt.restrictScalars ℝ)
    simpa using hW
  rw [h1, beltrami_mul (h2.restrictScalars ℝ) h3, beltrami_eq_zero h2, mul_zero, add_zero,
    beltrami_comp_smul g hW, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 ((map_ne_zero _).2 h0))]

/-- The norm of the Beltrami differential in another coordinate. -/
theorem norm_beltrami_slash {z : ℍ} (hW : DifferentiableAt ℝ (W ∘ ofComplex) (g • z : ℍ)) :
    ‖beltrami (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z‖ = ‖beltrami W (g • z)‖ := by
  have h0 := pow_pos (norm_pos_iff.2 (denom_ne_zero (g : GL (Fin 2) ℝ) z)) 2
  have h1 := congrArg norm (beltrami_slash g hW)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, mul_comm] at h1
  exact mul_left_cancel₀ h0.ne' h1

/-- The product of a Beltrami differential and a quadratic differential is a measure. -/
theorem beltrami_mul_smul (φ : ℍ → ℂ) {z : ℍ}
    (hW : DifferentiableAt ℝ (W ∘ ofComplex) (g • z : ℍ)) :
    beltrami W (g • z) * φ (g • z) * (g • z).im ^ 2 =
      beltrami (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z * (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z *
        z.im ^ 2 := by
  have h0 := denom_ne_zero (g : GL (Fin 2) ℝ) z
  have h := beltrami_slash g hW
  rw [← im_smul_mul_denom g z, slash_coe_apply, zpow_neg, zpow_ofNat]
  field_simp
  linear_combination -(φ (g • z) * (g • z).im ^ 2) * h

/-- An infinitesimal isometry is one in every coordinate. -/
theorem exists_slash_quadratic (a b c : ℝ) : ∃ a' b' c' : ℝ, ∀ z : ℍ,
    ((fun z : ℍ => (a * (z : ℂ) ^ 2 + b * z + c : ℂ)) ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z =
      a' * (z : ℂ) ^ 2 + b' * z + c' := by
  refine ⟨a * g 0 0 ^ 2 + b * (g 0 0 * g 1 0) + c * g 1 0 ^ 2,
    2 * a * (g 0 0 * g 0 1) + b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * c * (g 1 0 * g 1 1),
    a * g 0 1 ^ 2 + b * (g 0 1 * g 1 1) + c * g 1 1 ^ 2, fun z => ?_⟩
  have h1 := coe_smul_mul_denom g z
  have h2 : (denom g z : ℂ) = g 1 0 * z + g 1 1 := rfl
  rw [slash_coe_apply, neg_neg, zpow_ofNat]
  have h3 : (a * ((g • z : ℍ) : ℂ) ^ 2 + b * (g • z : ℍ) + c) * denom g z ^ 2 =
      a * (((g • z : ℍ) : ℂ) * denom g z) ^ 2 + b * (((g • z : ℍ) : ℂ) * denom g z) * denom g z +
        c * denom g z ^ 2 := by ring
  rw [h3, h1, h2]
  push_cast
  ring

/-- A vector field that a conjugate of `γ` changes by an infinitesimal isometry, in another
coordinate. -/
theorem exists_slash_sub_slash_eq {γ : SL(2, ℝ)} (h : ∃ a b c : ℝ, ∀ z : ℍ,
      (W ∣[(-2 : ℤ)] ((g * γ * g⁻¹ : SL(2, ℝ)) : GL (Fin 2) ℝ)) z - W z =
        a * (z : ℂ) ^ 2 + b * z + c) : ∃ a b c : ℝ, ∀ z : ℍ,
    ((W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z -
      (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z = a * (z : ℂ) ^ 2 + b * z + c := by
  obtain ⟨a, b, c, hq⟩ := h
  obtain ⟨a', b', c', hq'⟩ := exists_slash_quadratic g a b c
  refine ⟨a', b', c', fun z => ?_⟩
  have h1 : ((g * γ * g⁻¹ : SL(2, ℝ)) : GL (Fin 2) ℝ) * (g : GL (Fin 2) ℝ) =
      (g : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) := by
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  rw [← hq', ← funext hq, ← SlashAction.slash_mul, ← h1, SlashAction.slash_mul]
  simp only [slash_coe_apply]
  ring

end Field

/-- The Beltrami differential of a difference. -/
theorem beltrami_sub {f h : ℍ → ℂ} {z : ℍ} (hf : DifferentiableAt ℝ (f ∘ ofComplex) z)
    (hh : DifferentiableAt ℝ (h ∘ ofComplex) z) :
    beltrami (fun z => f z - h z) z = beltrami f z - beltrami h z := by
  have e : (fun z => f z - h z) ∘ ofComplex = fun w => (f ∘ ofComplex) w - (h ∘ ofComplex) w := rfl
  rw [beltrami, e, fderiv_fun_sub hf hh, beltrami, beltrami]
  simp only [sub_apply]
  ring

/-- An infinitesimal isometry is bounded for the metric of the Riemann sphere. -/
theorem norm_quadratic_le (a b c : ℝ) (z : ℂ) :
    ‖a * z ^ 2 + b * z + c‖ ≤ (|a| + |b| + |c|) * (1 + ‖z‖ ^ 2) := by
  have h : ‖a * z ^ 2 + b * z + c‖ ≤ |a| * ‖z‖ ^ 2 + |b| * ‖z‖ + |c| :=
    norm_add₃_le.trans_eq (by simp)
  have := mul_nonneg (abs_nonneg b) (sq_nonneg (‖z‖ - 1))
  have := abs_nonneg a
  have := mul_nonneg (abs_nonneg b) (add_nonneg (zero_le_one' ℝ) (sq_nonneg ‖z‖))
  have := mul_nonneg (abs_nonneg c) (sq_nonneg ‖z‖)
  linarith

/-- An infinitesimal isometry is holomorphic. -/
theorem differentiableAt_quadratic (a b c : ℝ) (z : ℍ) :
    DifferentiableAt ℂ ((fun z : ℍ => (a * (z : ℂ) ^ 2 + b * z + c : ℂ)) ∘ ofComplex) z := by
  have h : DifferentiableAt ℂ (fun w : ℂ => a * w ^ 2 + b * w + c) z := by fun_prop
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]

section Transport

variable {S : Type*} [TopologicalSpace S] {p q : ℍ → S} {k : S ≃ₜ S} {g : SL(2, ℝ)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : V → FiniteAreaSpace S} {y v : V}
  {W : ℍ → ℂ}

/-- The deck transformations of two coverings that differ by a Möbius map are conjugate. -/
theorem conj_mem_deckGroup (h : ∀ z, k (p z) = q (g • z)) {γ : SL(2, ℝ)} (hγ : γ ∈ deckGroup p) :
    g * γ * g⁻¹ ∈ deckGroup q := fun z => by
  rw [mul_smul, mul_smul, ← h, hγ, h, smul_inv_smul]

/-- A closed curve and its image under a homeomorphism isotopic to the identity have the same
lengths. -/
theorem lengthFunction_comp (hk : k.IsotopicB (Homeomorph.refl S)) (c : C(Circle, S))
    (x : FiniteAreaSpace S) : FiniteAreaSpace.lengthFunction ((k : C(S, S)).comp c) x =
      FiniteAreaSpace.lengthFunction c x := by
  have hc : ((k : C(S, S)).comp c).Homotopic c := by
    obtain ⟨F⟩ := hk
    exact ContinuousMap.Homotopic.comp ⟨F.toHomotopy⟩ (.refl c)
  have key (p : ℍ → S) : FiniteAreaSpace.straightenedLengths p ((k : C(S, S)).comp c) =
      FiniteAreaSpace.straightenedLengths p c := by
    ext r
    exact ⟨fun ⟨d, l, hd, hl, hr⟩ => ⟨d, l, hd.trans hc, hl, hr⟩,
      fun ⟨d, l, hd, hl, hr⟩ => ⟨d, l, hd.trans hc.symm, hl, hr⟩⟩
  simp only [FiniteAreaSpace.lengthFunction, key]

/-- A deformation is differentiable. -/
theorem IsDeformation.differentiableAt {W : ℍ → ℂ} (hW : IsDeformation X y v p W) (z : ℍ) :
    DifferentiableAt ℝ (W ∘ ofComplex) z := by
  obtain ⟨hd, -, -, -⟩ := hW
  exact (hd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero

/-- **A deformation in the coordinate of another covering** of the same metric. -/
theorem IsDeformation.slash (h : ∀ z, k (p z) = q (g • z)) (hk : k.IsotopicB (Homeomorph.refl S))
    {W : ℍ → ℂ} (hW : IsDeformation X y v q W) :
    IsDeformation X y v p (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) := by
  obtain ⟨hd, ⟨C, hC⟩, hi, hl⟩ := id hW
  refine ⟨contDiffOn_slash g hd, ?_,
    fun γ hγ => exists_slash_sub_slash_eq g (hi _ (conj_mem_deckGroup h hγ)),
    fun c m L hL hc => ?_⟩
  · obtain ⟨K, hK⟩ := exists_norm_slash_le (fun z => (hC z).2) g
    refine ⟨max C K, fun z => ⟨?_, (hK z).trans ?_⟩⟩
    · rw [norm_beltrami_slash g (hW.differentiableAt _)]
      exact (hC _).1.trans (le_max_left _ _)
    · gcongr
      exact le_max_right _ _
  · have h1 := hl ((k : C(S, S)).comp c) (g * m) L hL fun s => by
      rw [mul_smul, ← h]
      exact congrArg k (hc s)
    simpa only [alongGeodesic, map_mul, SlashAction.slash_mul, lengthFunction_comp hk] using h1

/-- The relation of two coverings, the other way round. -/
theorem symm_comp_eq (h : ∀ z, k (p z) = q (g • z)) (z : ℍ) : k.symm (q z) = p (g⁻¹ • z) := by
  rw [Homeomorph.symm_apply_eq, h, smul_inv_smul]

/-- A quadratic differential in the coordinate of another covering of the same metric. -/
theorem exists_quadraticDifferential_slash (h : ∀ z, k (p z) = q (g • z))
    (φ : QuadraticDifferential q) :
    ∃ φ' : QuadraticDifferential p, ⇑φ' = ⇑φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ) := by
  have hΓ : ConjAct.toConjAct (g : GL (Fin 2) ℝ)⁻¹ •
      (deckGroup q).map Matrix.SpecialLinearGroup.toGL =
        (deckGroup p).map Matrix.SpecialLinearGroup.toGL := by
    refine Subgroup.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
      refine ⟨_, conj_mem_deckGroup (symm_comp_eq h) hδ, ?_⟩
      simp [ConjAct.smul_def]
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨_, ⟨_, conj_mem_deckGroup h hγ, rfl⟩, ?_⟩
      simp [ConjAct.smul_def, mul_assoc]
  have key {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (e : Γ = Γ') (f : CuspForm Γ 4) :
      ∃ f' : CuspForm Γ' 4, ⇑f' = ⇑f := by
    subst e
    exact ⟨f, rfl⟩
  exact key hΓ (CuspForm.translate φ (g : GL (Fin 2) ℝ))

/-- The integral of a function on the surface through another covering. -/
theorem setIntegral_sheet_comp (h : ∀ z, k (p z) = q (g • z)) (hp : IsFiniteAreaUniformization p)
    (hq : IsFiniteAreaUniformization q) {F : ℍ → ℂ} (hF : ∀ γ ∈ deckGroup q, ∀ z, F (γ • z) = F z) :
    ∫ z in sheet q, F z = ∫ z in sheet p, F (g • z) := by
  obtain ⟨Δ, hu⟩ := hp.1
  obtain ⟨hD, hDb⟩ := sheet_spec hu
  have hm : MeasurableEmbedding (g • · : ℍ → ℍ) := measurableEmbedding_const_smul g
  have hqg : (fun z : ℍ => q (g • z)) = k ∘ p := funext fun z => (h z).symm
  have hb : Set.BijOn q ((g • · : ℍ → ℍ) '' sheet p) Set.univ := by
    have h1 : Set.BijOn (fun z : ℍ => q (g • z)) (sheet p) Set.univ := by
      rw [hqg]
      exact (k.bijective.bijOn_univ).comp hDb
    exact ⟨fun _ _ => Set.mem_univ _, h1.injOn.image_of_comp, by
      rw [Set.SurjOn, Set.image_image]; exact h1.surjOn⟩
  rw [setIntegral_sheet hq (hm.measurableSet_image.2 hD) hb hF,
    (measurePreserving_smul g volume).setIntegral_image_emb hm]

/-- The Beltrami differential of a deformation lives on the surface. -/
theorem IsDeformation.beltrami_mul_smul (hW : IsDeformation X y v p W) (φ : QuadraticDifferential p)
    {γ : SL(2, ℝ)} (hγ : γ ∈ deckGroup p) (z : ℍ) :
    beltrami W (γ • z) * φ (γ • z) * (γ • z).im ^ 2 = beltrami W z * φ z * z.im ^ 2 := by
  obtain ⟨hd, -, hi, -⟩ := id hW
  obtain ⟨a, b, c, h⟩ := hi γ hγ
  have h1 : beltrami (W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z = beltrami W z := by
    have hs : DifferentiableAt ℝ ((W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) ∘ ofComplex) z :=
      ((contDiffOn_slash γ hd).contDiffAt
        (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero
    rw [← sub_eq_zero, ← beltrami_sub hs (hW.differentiableAt z), funext h,
      beltrami_eq_zero (differentiableAt_quadratic a b c z)]
  rw [WeilPetersson.beltrami_mul_smul γ φ (hW.differentiableAt _), h1,
    SlashInvariantFormClass.slash_action_eq φ _ (Subgroup.mem_map_of_mem _ hγ)]

/-- The co-metric does not depend on the covering of the metric. -/
theorem coMetric_slash (h : ∀ z, k (p z) = q (g • z)) (hp : IsFiniteAreaUniformization p)
    (hq : IsFiniteAreaUniformization q) {φ ψ : QuadraticDifferential q}
    {φ' ψ' : QuadraticDifferential p} (hφ : ⇑φ' = ⇑φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))
    (hψ : ⇑ψ' = ⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) : coMetric p φ' ψ' = coMetric q φ ψ := by
  rw [coMetric_eq, coMetric_eq,
    setIntegral_sheet_comp h hp hq fun γ hγ z => petersson_smul φ ψ hγ z]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [hφ, hψ]
  rw [petersson_slash]
  simp [σ]
  rfl

/-- The value of a quadratic differential on a deformation does not depend on the covering of the
metric. -/
theorem IsDeformation.pairing_slash (h : ∀ z, k (p z) = q (g • z))
    (hp : IsFiniteAreaUniformization p) (hq : IsFiniteAreaUniformization q)
    (hW : IsDeformation X y v q W) {φ : QuadraticDifferential q} {φ' : QuadraticDifferential p}
    (hφ : ⇑φ' = ⇑φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) :
    pairing p (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) φ' = pairing q W φ := by
  rw [pairing_eq, pairing_eq,
    setIntegral_sheet_comp h hp hq fun γ hγ z => hW.beltrami_mul_smul φ hγ z]
  refine congrArg _ (integral_congr_ae (.of_forall fun z => ?_))
  simp only [hφ]
  exact (WeilPetersson.beltrami_mul_smul g φ (hW.differentiableAt _)).symm

/-- A dual quadratic differential in the coordinate of another covering of the same metric. -/
theorem IsDual.slash (h : ∀ z, k (p z) = q (g • z)) (hk : k.IsotopicB (Homeomorph.refl S))
    {hp : IsFiniteAreaUniformization p} {hq : IsFiniteAreaUniformization q}
    (hpq : FiniteAreaSpace.mk p hp = FiniteAreaSpace.mk q hq)
    {ψ : QuadraticDifferential q} {ψ' : QuadraticDifferential p} (hψ : IsDual X y v q ψ)
    (hψ' : ⇑ψ' = ⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) : IsDual X y v p ψ' := by
  obtain ⟨W, ⟨⟨_, hX⟩, hW⟩, hpair⟩ := hψ
  refine ⟨_, ⟨⟨hp, hpq.trans hX⟩, hW.slash h hk⟩, fun φ' => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_quadraticDifferential_slash (symm_comp_eq h) φ'
  have hφ' : ⇑φ' = ⇑φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ) := by
    rw [hφ, ← SlashAction.slash_mul, ← map_mul, inv_mul_cancel, map_one, SlashAction.slash_one]
  rw [coMetric_slash h hp hq hφ' hψ', ← hpair φ, hW.pairing_slash h hp hq hφ']

end Transport

end FurtherNotions.WeilPetersson

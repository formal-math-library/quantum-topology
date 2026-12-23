/-
Quadratic differentials and their product in coordinates of the surface.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.CoMetric
import Canon.Lemmas.FurtherNotions.WeilPetersson.Potential
import Canon.Lemmas.Teichmuller.Moebius

/-!
# Quadratic differentials in coordinates of the surface

A quadratic differential of a hyperbolic surface is given by its coefficient on the universal
covering.  Which functions on the upper half-plane occur is said here in coordinates of the surface
itself, at the punctures too, and the co-metric is written as an integral over any set with one
point over each point of the surface.

## Main results

* `FurtherNotions.WeilPetersson.exists_coe_eq_iff`: the coefficients of the quadratic differentials.
* `FurtherNotions.WeilPetersson.coMetric_eq_setIntegral`: the co-metric as an integral.
-/

namespace FurtherNotions.WeilPetersson

open UpperHalfPlane MeasureTheory Teichmuller Filter Topology OnePoint Matrix
open scoped MatrixGroups ModularForm ComplexConjugate Manifold

variable {S : Type*} {p : ℍ → S}

/-- A quadratic differential in the coordinate of a deck transformation. -/
theorem quadraticDifferential_smul (φ : QuadraticDifferential p) {γ : SL(2, ℝ)}
    (hγ : γ ∈ deckGroup p) (z : ℍ) : φ (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 4 * φ z := by
  have h := congrFun (SlashInvariantFormClass.slash_action_eq φ _
    (Subgroup.mem_map_of_mem Matrix.SpecialLinearGroup.toGL hγ)) z
  have hd : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := denom_ne_zero (γ : GL (Fin 2) ℝ) z
  rw [← h, slash_coe_apply]
  change _ = _ * (_ * ((γ 1 0 : ℂ) * z + γ 1 1) ^ (-(4 : ℤ)))
  field_simp

/-- A translation of the upper half-plane, as a matrix. -/
private theorem vadd_eq_trans_smul (h : ℝ) (z : ℍ) : h +ᵥ z = trans h • z := by
  ext
  simp [trans_smul_coe, add_comm]

/-- **At a puncture a quadratic differential has at most a simple pole**: with the coordinate `q` at
the puncture it is a multiple of `q F(q) dz²`, that is of `F(q) dq² / q`. -/
theorem exists_slash_eq_qParam_mul (ψ : QuadraticDifferential p) (g : SL(2, ℝ)) {h : ℝ}
    (hh : 0 < h) (hp : ∀ z, p (g • (h +ᵥ z)) = p (g • z)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ z : ℍ,
      (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z =
        Function.Periodic.qParam h z * F (Function.Periodic.qParam h z) := by
  have hγ : g * trans h * g⁻¹ ∈ deckGroup p := fun z => by
    rw [mul_smul, mul_smul, ← vadd_eq_trans_smul, hp, smul_inv_smul]
  have hcusp : IsCusp ((g : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ))
      ((deckGroup p).map Matrix.SpecialLinearGroup.toGL) := by
    refine ⟨_, Subgroup.mem_map_of_mem _ hγ, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, GeneralLinearGroup.isParabolic_conj_iff]
      exact (GeneralLinearGroup.isParabolic_iff_of_upperTriangular (by simp [trans_apply])).2
        ⟨by simp [trans_apply], by simpa [trans_apply] using hh.ne'⟩
    · rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
        OnePoint.smul_infty_eq_self_iff.2 (by simp [trans_apply])]
  have hz : IsZeroAtImInfty (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) :=
    CuspFormClass.zero_at_cusps ψ hcusp _ rfl
  have hper : Function.Periodic ((⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) ∘ ofComplex) h := by
    intro w
    by_cases hw : 0 < w.im
    · have hw' : 0 < (w + h).im := by simpa using hw
      have h1 : (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) ∣[(4 : ℤ)] (trans h : GL (Fin 2) ℝ) =
          ⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ) := by
        rw [← SlashAction.slash_mul, ← map_mul, ← inv_mul_cancel_right (g * trans h) g, map_mul,
          SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq ψ _
            (Subgroup.mem_map_of_mem _ hγ)]
      have h2 := congrFun h1 ⟨w, hw⟩
      rw [slash_coe_apply] at h2
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
      have h3 : trans h • (⟨w, hw⟩ : ℍ) = ⟨w + h, hw'⟩ := by
        ext
        exact trans_smul_coe h ⟨w, hw⟩
      rw [← h2, h3]
      simp [denom, trans_apply]
    · have hw' : (w + h).im ≤ 0 := by simpa using hw
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
        ofComplex_apply_of_im_nonpos (not_lt.1 hw)]
  have hol : MDiff (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) := (CuspFormClass.holo ψ).slash _ _
  refine ⟨dslope (cuspFunction h (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))) 0,
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).2
      (differentiableOn_cuspFunction_ball hh hper hol hz.isBoundedAtImInfty), fun z => ?_⟩
  rw [← eq_cuspFunction z hh.ne' hper]
  have h0 := sub_smul_dslope (cuspFunction h (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))) 0
    (Function.Periodic.qParam h z)
  rw [hz.cuspFunction_apply_zero hh, sub_zero, sub_zero, smul_eq_mul] at h0
  exact h0.symm

/-- **A cusp of the deck transformations is a puncture**: in a suitable coordinate a translation is
a deck transformation. -/
theorem exists_apply_smul_vadd_eq {g : SL(2, ℝ)}
    (hc : IsCusp ((g : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ))
      ((deckGroup p).map Matrix.SpecialLinearGroup.toGL)) :
    ∃ h : ℝ, 0 < h ∧ ∀ z : ℍ, p (g • (h +ᵥ z)) = p (g • z) := by
  obtain ⟨γ', ⟨γ, hγ, rfl⟩, hpar, hfix⟩ := hc
  set m : SL(2, ℝ) := g⁻¹ * γ * g with hm
  have hm' : (m : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ)⁻¹ * γ * g := by simp [hm]
  have h10 : m 1 0 = 0 := by
    have := (OnePoint.smul_infty_eq_self_iff (g := (m : GL (Fin 2) ℝ))).1 (by
      rw [hm', mul_smul, mul_smul, hfix, inv_smul_smul])
    simpa using this
  have hpar' : (m : GL (Fin 2) ℝ).IsParabolic := by
    rw [hm']
    simpa using hpar
  obtain ⟨h1', h2'⟩ :=
    (GeneralLinearGroup.isParabolic_iff_of_upperTriangular (by simpa using h10)).1 hpar'
  have hdet := sl2_det m
  replace h1' : m 0 0 = m 1 1 := by simpa using h1'
  replace h2' : m 0 1 ≠ 0 := by simpa using h2'
  have h00 : m 1 1 ≠ 0 := fun h => by simp [h10, h] at hdet
  have key : ∀ z : ℍ, p (g • ((m 0 1 / m 1 1) +ᵥ z)) = p (g • z) := fun z => by
    have : (m 0 1 / m 1 1) +ᵥ z = m • z := by
      ext
      have h11 : ((m 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h00
      rw [sl2_smul_coe, h10, h1', coe_vadd, Complex.ofReal_zero, zero_mul, zero_add, add_div,
        mul_div_cancel_left₀ _ h11, Complex.ofReal_div, add_comm]
    rw [this, ← mul_smul, hm, ← mul_assoc, mul_inv_cancel_left, mul_smul]
    exact hγ _
  rcases lt_or_gt_of_ne (div_ne_zero h2' h00) with h | h
  · refine ⟨-(m 0 1 / m 1 1), by linarith, fun z => ?_⟩
    rw [← key, vadd_vadd, add_neg_cancel, zero_vadd]
  · exact ⟨_, h, key⟩

/-- **Quadratic differentials.**  A function `φ` on `ℍ` is the coefficient of a quadratic
differential `φ(z) dz²` of the surface exactly if it is holomorphic, changes under deck
transformations as `φ(z) dz²` has to, and has at most a simple pole in the coordinate `q` at each
puncture: there `φ dz²` is a multiple of `q F(q) dz²`, that is of `F(q) dq² / q`. -/
theorem exists_coe_eq_iff (p : ℍ → S) (φ : ℍ → ℂ) :
    (∃ ψ : QuadraticDifferential p, ⇑ψ = φ) ↔
      DifferentiableOn ℂ (φ ∘ ofComplex) {z | 0 < z.im} ∧
      (∀ γ : SL(2, ℝ), (∀ z, p (γ • z) = p z) → ∀ z,
        φ (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 4 * φ z) ∧
      ∀ (g : SL(2, ℝ)) (h : ℝ), 0 < h → (∀ z, p (g • (h +ᵥ z)) = p (g • z)) →
        ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ z : ℍ,
          φ (g • z) / ((g 1 0 : ℂ) * z + g 1 1) ^ 4 =
            Function.Periodic.qParam h z * F (Function.Periodic.qParam h z) := by
  have hslash (g : SL(2, ℝ)) (z : ℍ) : (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z =
      φ (g • z) / ((g 1 0 : ℂ) * z + g 1 1) ^ 4 := by
    rw [slash_coe_apply, _root_.zpow_neg, div_eq_mul_inv]
    rfl
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨UpperHalfPlane.mdifferentiable_iff.1 (CuspFormClass.holo ψ),
      fun γ hγ z => quadraticDifferential_smul ψ hγ z, fun g h hh hp => ?_⟩
    simpa only [hslash] using exists_slash_eq_qParam_mul ψ g hh hp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨φ, fun γ hγ => ?_⟩, UpperHalfPlane.mdifferentiable_iff.2 h1, fun {c} hc => ?_⟩, rfl⟩
    · obtain ⟨γ, hγ, rfl⟩ := hγ
      funext z
      have hd : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := denom_ne_zero (γ : GL (Fin 2) ℝ) z
      rw [hslash, h2 γ hγ, mul_div_cancel_left₀ _ (pow_ne_zero 4 hd)]
    · obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℝ), (g : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = c := by
        obtain ⟨g, hg⟩ := c.exists_mem_SL2 ℝ
        have hid : Matrix.SpecialLinearGroup.map (RingHom.id ℝ) g = g := by ext; simp
        exact ⟨g, by simpa [Matrix.SpecialLinearGroup.mapGL, hid] using hg⟩
      rw [OnePoint.isZeroAt_iff rfl]
      obtain ⟨h, hh, hp⟩ := exists_apply_smul_vadd_eq hc
      obtain ⟨F, hF, hφ⟩ := h3 g h hh hp
      have hc : ContinuousAt F 0 :=
        (hF.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
      have hlim : Tendsto (fun z : ℍ => Function.Periodic.qParam h z *
          F (Function.Periodic.qParam h z)) atImInfty (𝓝 (0 * F 0)) :=
        (qParam_tendsto_atImInfty hh).mul (hc.tendsto.comp (qParam_tendsto_atImInfty hh))
      rw [zero_mul] at hlim
      exact hlim.congr fun z => (hφ z).symm.trans (hslash g z).symm

/-- **The co-metric is the integral `∫ φ ψ̄ y² dx dy`** over any measurable set `D` with one point
over each point of the surface. -/
theorem coMetric_eq_setIntegral [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)}
    (hu : IsUniformization Δ p) {D : Set ℍ} (hD : MeasurableSet D)
    (hb : Set.BijOn p D Set.univ) (φ ψ : QuadraticDifferential p) :
    coMetric p φ ψ = ∫ w in ((↑) '' D : Set ℂ),
      φ (ofComplex w) * conj (ψ (ofComplex w)) * w.im ^ 2 := by
  have hm : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (.range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have h := hm.setIntegral_image_emb measurableEmbedding_coe
    (fun w => φ (ofComplex w) * conj (ψ (ofComplex w)) * w.im ^ 2) D
  rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at h
  rw [coMetric_eq, h, setIntegral_eq (isUniformization_deckGroup hu) (sheet_spec hu).1
    (sheet_spec hu).2 hD hb fun _ hγ => petersson_smul φ ψ hγ, volume_def,
    setIntegral_withDensity_eq_setIntegral_smul _ _ hD]
  · refine setIntegral_congr_fun hD fun z _ => ?_
    have hz : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
    simp [petersson, NNReal.smul_def]
    field_simp
  · have : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le :=
      (continuous_im.subtype_mk _).measurable
    fun_prop

end FurtherNotions.WeilPetersson

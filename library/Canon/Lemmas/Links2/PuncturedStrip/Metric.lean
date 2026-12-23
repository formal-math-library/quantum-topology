import Canon.Lemmas.FloerAnalysis.TRI.Substitution
import Canon.Published2.PuncturedStrip
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Metrics with strip-like ends on the strip with boundary punctures

Two metrics with strip-like ends on the strip with boundary punctures are equivalent, so the spaces
of sections of class `W^{1,p}` are the same.

## Main results

* `IsStripLike.exists_le_mul`: two continuous metrics with strip-like ends are equivalent.
* `mem_sections_zero`: the sections without weight.
* `exists_equiv_sections`: the sections do not depend on the metric.
* `factor P₀ P₁`, `isStripLike_factor`: a continuous metric with strip-like ends in terms of the
  distance to the nearest puncture.
* `exists_hasStripLikeEnds`: for any punctures there is a smooth metric with strip-like ends.
-/

open FloerAnalysis Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

noncomputable section

namespace Published2.PuncturedStrip

variable {P₀ P₁ : Finset ℝ} {ρ σ : ℝ × ℝ → ℝ}

@[simp]
theorem ExponentialWeight.zero_apply (x : ℝ × ℝ) : (0 : ExponentialWeight P₀ P₁) x = 0 := rfl

theorem measurableSet_domain : MeasurableSet (domain P₀ P₁) :=
  (measurableSet_Icc.prod .univ).diff (((measurableSet_singleton _).prod P₀.measurableSet).union
    ((measurableSet_singleton _).prod P₁.measurableSet))

/-- A continuous conformal factor that has strip-like ends. -/
def IsStripLike (P₀ P₁ : Finset ℝ) (ρ : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn ρ (domain P₀ P₁) ∧ (∀ x ∈ domain P₀ P₁, 0 < ρ x) ∧
    (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ (P₁ : Set ℝ) →
      ∃ w : ℂ → ℂ, AnalyticAt ℂ w ζ ∧ w ζ = 0 ∧ deriv w ζ ≠ 0 ∧ ∀ᶠ z in 𝓝 ζ,
        (z.re = ζ.re → (w z).im = 0) ∧
        ((z.re, z.im) ∈ domain P₀ P₁ → ρ (z.re, z.im) = ‖deriv w z‖ / (π * ‖w z‖))) ∧
    ∀ᶠ x in cocompact (ℝ × ℝ), x ∈ domain P₀ P₁ → ρ x = 1

theorem HasStripLikeEnds.isStripLike (hρ : HasStripLikeEnds P₀ P₁ ρ) : IsStripLike P₀ P₁ ρ :=
  ⟨hρ.contDiffOn.continuousOn, hρ.pos, hρ.exists_coordinate, hρ.eventually_eq_one⟩

/-- A metric is smooth with strip-like ends if it is smooth and has strip-like ends. -/
theorem hasStripLikeEnds_iff :
    HasStripLikeEnds P₀ P₁ ρ ↔ ContDiffOn ℝ ∞ ρ (domain P₀ P₁) ∧ IsStripLike P₀ P₁ ρ :=
  ⟨fun h => ⟨h.contDiffOn, h.isStripLike⟩, fun ⟨h, _, h₁, h₂, h₃⟩ => ⟨h, h₁, h₂, h₃⟩⟩

theorem HasStripLikeEnds.aemeasurable (hρ : HasStripLikeEnds P₀ P₁ ρ) :
    AEMeasurable ρ (volume.restrict (domain P₀ P₁)) :=
  hρ.contDiffOn.continuousOn.aemeasurable measurableSet_domain

/-- The area of a metric has the null sets of the plane measure. -/
theorem area_absolutelyContinuous : area P₀ P₁ ρ ≪ volume.restrict (domain P₀ P₁) :=
  withDensity_absolutelyContinuous _ _

/-- At a puncture a metric with strip-like ends is at most a multiple of another one. -/
theorem IsStripLike.exists_le_mul_of_puncture (hρ : IsStripLike P₀ P₁ ρ)
    (hσ : IsStripLike P₀ P₁ σ) {x : ℝ × ℝ}
    (hx : x ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ (P₁ : Set ℝ)) :
    ∀ᶠ y in 𝓝 x, y ∈ domain P₀ P₁ → ρ y ≤ 4 * σ y := by
  set ζ : ℂ := Complex.equivRealProdCLM.symm x with hζ
  have hre : ∀ y : ℝ × ℝ, ((Complex.equivRealProdCLM.symm y).re,
    (Complex.equivRealProdCLM.symm y).im) = y := fun y => by
      simp [Complex.equivRealProdCLM_symm_apply]
  obtain ⟨w, hw, hw0, hw', hwρ⟩ := hρ.2.2.1 ζ (by rwa [hre])
  obtain ⟨v, hv, hv0, hv', hvσ⟩ := hσ.2.2.1 ζ (by rwa [hre])
  have h₁ := eventually_nhdsWithin_iff.1 ((hw.tendsto_mul_logDeriv_simple_zero hw0
    hw').norm.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2)))
  have h₂ := eventually_nhdsWithin_iff.1 ((hv.tendsto_mul_logDeriv_simple_zero hv0
    hv').norm.eventually (lt_mem_nhds (by norm_num : 1 / 2 < ‖(1 : ℂ)‖)))
  filter_upwards [Complex.equivRealProdCLM.symm.continuous.tendsto x
    (((h₁.and h₂).and (hwρ.and hvσ)))] with y hy hyd
  obtain ⟨⟨k₁, k₂⟩, k₃, k₄⟩ := hy
  have hne : Complex.equivRealProdCLM.symm y ≠ ζ := fun h =>
    hyd.2 (Complex.equivRealProdCLM.symm.injective h ▸ hx)
  have k₃ := k₃.2 (by rwa [hre])
  have k₄ := k₄.2 (by rwa [hre])
  rw [hre] at k₃ k₄
  have k₁ := k₁ hne
  have k₂ := k₂ hne
  rw [norm_mul, logDeriv_apply, norm_div] at k₁ k₂
  have h0 : 0 < ‖Complex.equivRealProdCLM.symm y - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [k₃, k₄, mul_comm π, mul_comm π, ← div_div, ← div_div, ← mul_div_assoc]
  gcongr
  refine le_of_mul_le_mul_left ?_ h0
  linarith

/-- **Two metrics with strip-like ends are equivalent.** -/
theorem IsStripLike.exists_le_mul (hρ : IsStripLike P₀ P₁ ρ) (hσ : IsStripLike P₀ P₁ σ) :
    ∃ K : ℝ≥0, ∀ x ∈ domain P₀ P₁, ρ x ≤ K * σ x := by
  obtain ⟨hρc, hρp, -, hρ1⟩ := id hρ
  obtain ⟨hσc, hσp, -, hσ1⟩ := id hσ
  obtain ⟨C, hC, hC'⟩ := mem_cocompact.1 (hρ1.and hσ1)
  have key : ∃ K : ℝ≥0, ∀ x ∈ C ∩ Icc 0 1 ×ˢ univ, x ∈ domain P₀ P₁ → ρ x ≤ K * σ x := by
    refine (hC.inter_right (isClosed_Icc.prod isClosed_univ)).induction_on
      (p := fun s => ∃ K : ℝ≥0, ∀ x ∈ s, x ∈ domain P₀ P₁ → ρ x ≤ K * σ x) ⟨0, by simp⟩
      (fun s t hst ⟨K, h⟩ => ⟨K, fun x hx => h x (hst hx)⟩) ?_ fun x hx => ?_
    · rintro s t ⟨K, h⟩ ⟨L, h'⟩
      refine ⟨K + L, fun x hx hxd => ?_⟩
      have h0 := (hσp x hxd).le
      rw [NNReal.coe_add, add_mul]
      rcases hx with hx | hx
      · exact (h x hx hxd).trans (le_add_of_nonneg_right (by positivity))
      · exact (h' x hx hxd).trans (le_add_of_nonneg_left (by positivity))
    · by_cases hxp : x ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ (P₁ : Set ℝ)
      · exact ⟨_, mem_nhdsWithin_of_mem_nhds (hρ.exists_le_mul_of_puncture hσ hxp), 4,
          fun y hy => hy⟩
      · have hxd : x ∈ domain P₀ P₁ := ⟨hx.2, hxp⟩
        have h0 := hσp x hxd
        have h0' := hρp x hxd
        have h₁ := eventually_nhdsWithin_iff.1 ((hρc x hxd).eventually
          (gt_mem_nhds (lt_add_one (ρ x))))
        have h₂ := eventually_nhdsWithin_iff.1 ((hσc x hxd).eventually
          (lt_mem_nhds (half_lt_self h0)))
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (h₁.and h₂), ((ρ x + 1) / (σ x / 2)).toNNReal,
          fun y hy hyd => (hy.1 hyd).le.trans ?_⟩
        rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (hy.2 hyd).le (by positivity)
  obtain ⟨K, hK⟩ := key
  refine ⟨K + 1, fun x hx => ?_⟩
  have h0 := hσp x hx
  rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  by_cases hxC : x ∈ C
  · exact (hK x ⟨hxC, hx.1⟩ hx).trans (le_add_of_nonneg_right h0.le)
  · obtain ⟨h₁, h₂⟩ := hC' hxC
    rw [h₁ hx, h₂ hx]
    exact le_add_of_nonneg_left (by positivity)

section Jets

/-- The area of a metric that is at most a multiple of another one. -/
theorem area_le_of_le {K : ℝ≥0} (h₀ : ∀ x ∈ domain P₀ P₁, 0 < ρ x)
    (h : ∀ x ∈ domain P₀ P₁, ρ x ≤ K * σ x) :
    area P₀ P₁ ρ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) • area P₀ P₁ σ := by
  rw [area, area, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem measurableSet_domain] with x hx
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    NNReal.coe_pow, ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h₀ x hx).le (h x hx) 2)

variable (hρ : AEMeasurable ρ (volume.restrict (domain P₀ P₁)))
  (hσ : AEMeasurable σ (volume.restrict (domain P₀ P₁))) (hρ₀ : ∀ x ∈ domain P₀ P₁, 0 < ρ x)
  (hσ₀ : ∀ x ∈ domain P₀ P₁, 0 < σ x) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

include hσ hσ₀ in
/-- The plane measure and the area of a metric have the same null sets. -/
theorem restrict_absolutelyContinuous_area :
    volume.restrict (domain P₀ P₁) ≪ area P₀ P₁ σ := by
  refine withDensity_absolutelyContinuous' (hσ.pow_const 2).ennreal_ofReal ?_
  filter_upwards [ae_restrict_mem measurableSet_domain] with x hx
  exact (ENNReal.ofReal_pos.2 (pow_pos (hσ₀ x hx) 2)).ne'

include hρ hσ hρ₀ hσ₀ in
/-- The change of the orthonormal frame from one metric to an equivalent one, on jets of class
`L^p`. -/
theorem exists_jetMap {K L : ℝ≥0} (h : ∀ x ∈ domain P₀ P₁, ρ x ≤ K * σ x)
    (h' : ∀ x ∈ domain P₀ P₁, σ x ≤ L * ρ x) :
    ∃ T : Lp (V × V × V) p (area P₀ P₁ ρ) →L[ℝ] Lp (V × V × V) p (area P₀ P₁ σ),
      ∀ ξ, ∀ᵐ x ∂volume.restrict (domain P₀ P₁),
        (T ξ x).1 = (ξ x).1 ∧ σ x • (T ξ x).2 = ρ x • (ξ x).2 := by
  set A : V × V × V →L[ℝ] V × V × V := (ContinuousLinearMap.inl ℝ V (V × V)).comp (.fst ℝ V (V × V))
  set B : V × V × V →L[ℝ] V × V × V := (ContinuousLinearMap.inr ℝ V (V × V)).comp (.snd ℝ V (V × V))
  have hs : IsSubstitution (area P₀ P₁ σ) (area P₀ P₁ ρ) univ id
      (fun x => A + (ρ x / σ x) • B) (L ^ 2) (‖A‖₊ + K * ‖B‖₊) :=
    { measurableSet := .univ
      aemeasurable := aemeasurable_id
      map_le := by
        rw [Measure.map_id, Measure.restrict_univ]
        exact area_le_of_le hσ₀ h'
      aestronglyMeasurable := by
        rw [Measure.restrict_univ]
        exact aestronglyMeasurable_const.add (((hρ.div hσ).aestronglyMeasurable.mono_ac
          area_absolutelyContinuous).smul_const B)
      ae_bound := by
        rw [Measure.restrict_univ]
        refine area_absolutelyContinuous.ae_le ?_
        filter_upwards [ae_restrict_mem measurableSet_domain] with x hx
        refine (nnnorm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [nnnorm_smul]
        gcongr
        rw [← NNReal.coe_le_coe, coe_nnnorm,
          Real.norm_of_nonneg (div_nonneg (hρ₀ x hx).le (hσ₀ x hx).le)]
        exact (div_le_iff₀ (hσ₀ x hx)).2 (h x hx) }
  refine ⟨substitution hs, fun ξ => ?_⟩
  filter_upwards [(restrict_absolutelyContinuous_area hσ hσ₀).ae_le (coeFn_substitution hs ξ),
    ae_restrict_mem measurableSet_domain] with x hx hxd
  have h0 := (hσ₀ x hxd).ne'
  rw [hx]
  simp [substitutionFun, A, B, smul_smul, mul_div_cancel₀, h0]

include hρ hσ hρ₀ hσ₀ in
/-- The spaces of jets of class `L^p` for equivalent metrics agree. -/
theorem exists_jetEquiv {K L : ℝ≥0} (h : ∀ x ∈ domain P₀ P₁, ρ x ≤ K * σ x)
    (h' : ∀ x ∈ domain P₀ P₁, σ x ≤ L * ρ x) :
    ∃ e : Lp (V × V × V) p (area P₀ P₁ ρ) ≃L[ℝ] Lp (V × V × V) p (area P₀ P₁ σ),
      ∀ ξ, ∀ᵐ x ∂volume.restrict (domain P₀ P₁),
        (e ξ x).1 = (ξ x).1 ∧ σ x • (e ξ x).2 = ρ x • (ξ x).2 := by
  obtain ⟨T, hT⟩ := exists_jetMap hρ hσ hρ₀ hσ₀ V p h h'
  obtain ⟨S, hS⟩ := exists_jetMap hσ hρ hσ₀ hρ₀ V p h' h
  refine ⟨.equivOfInverse T S (fun ξ => Lp.ext (area_absolutelyContinuous.ae_le ?_))
    fun ξ => Lp.ext (area_absolutelyContinuous.ae_le ?_), hT⟩
  · filter_upwards [hT ξ, hS (T ξ), ae_restrict_mem measurableSet_domain] with x h h' hx
    exact Prod.ext (h'.1.trans h.1) (smul_right_injective _ (hρ₀ x hx).ne' (h'.2.trans h.2))
  · filter_upwards [hS ξ, hT (S ξ), ae_restrict_mem measurableSet_domain] with x h h' hx
    exact Prod.ext (h'.1.trans h.1) (smul_right_injective _ (hσ₀ x hx).ne' (h'.2.trans h.2))

end Jets

theorem HasStripLikeEnds.absolutelyContinuous_area (hρ : HasStripLikeEnds P₀ P₁ ρ) :
    volume.restrict (domain P₀ P₁) ≪ area P₀ P₁ ρ :=
  restrict_absolutelyContinuous_area hρ.aemeasurable hρ.pos

theorem HasStripLikeEnds.ae_restrict_of_area (hρ : HasStripLikeEnds P₀ P₁ ρ) {q : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂area P₀ P₁ ρ, q x) : ∀ᵐ x ∂volume.restrict (domain P₀ P₁), q x :=
  hρ.absolutelyContinuous_area.ae_le h

section Sections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F₀ F₁ : ℝ → Submodule ℝ V} {p : ℝ≥0∞}

/-- The sections without weight, in terms of the first component of the jet. -/
theorem mem_sections_zero {hρ : HasStripLikeEnds P₀ P₁ ρ} {ξ : Lp (V × V × V) p (area P₀ P₁ ρ)} :
    ξ ∈ sections hρ 0 F₀ F₁ p ↔
      HasWeakPartial (domain P₀ P₁) (1, 0) (fun x => (ξ x).1) (fun x => ρ x • (ξ x).2.1) ∧
      HasWeakPartial (domain P₀ P₁) (0, 1) (fun x => (ξ x).1) (fun x => ρ x • (ξ x).2.2) ∧
      ∃ u : ℝ × ℝ → V, ContinuousOn u (domain P₀ P₁) ∧
        (fun x => (ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] u ∧
        (∀ t ∉ P₀, u (0, t) ∈ F₀ t) ∧ ∀ t ∉ P₁, u (1, t) ∈ F₁ t := by
  constructor
  · rintro ⟨u, u₀, u₁, hu, h₀, h₁, h, hb⟩
    have h2 := h.and (ae_restrict_mem measurableSet_domain)
    refine ⟨h₀.congr ?_ ?_, h₁.congr ?_ ?_, u, hu, ?_, hb⟩
    all_goals
      filter_upwards [h2] with x hx
      simp [hx.1, (hρ.pos x hx.2).ne']
  · rintro ⟨h₀, h₁, u, hu, he, hb⟩
    refine ⟨u, _, _, hu, h₀.congr he .rfl, h₁.congr he .rfl, ?_, hb⟩
    filter_upwards [he, ae_restrict_mem measurableSet_domain] with x hx hxd
    simp [← hx, (hρ.pos x hxd).ne']

/-- Membership in the space of sections depends only on the map and its derivatives. -/
theorem mem_sections_of_ae {hρ : HasStripLikeEnds P₀ P₁ ρ} {hσ : HasStripLikeEnds P₀ P₁ σ}
    {w : ExponentialWeight P₀ P₁} {ξ : Lp (V × V × V) p (area P₀ P₁ ρ)}
    {η : Lp (V × V × V) p (area P₀ P₁ σ)} (h : ∀ᵐ x ∂volume.restrict (domain P₀ P₁),
      (η x).1 = (ξ x).1 ∧ σ x • (η x).2 = ρ x • (ξ x).2) (hξ : ξ ∈ sections hρ w F₀ F₁ p) :
    η ∈ sections hσ w F₀ F₁ p := by
  obtain ⟨u, u₀, u₁, hu, h₀, h₁, he, hb⟩ := hξ
  refine ⟨u, u₀, u₁, hu, h₀, h₁, ?_, hb⟩
  filter_upwards [h, he, ae_restrict_mem measurableSet_domain] with x h he hx
  have h0 := (hσ.pos x hx).ne'
  refine Prod.ext (h.1.trans (by simp [he])) (smul_right_injective _ h0 (h.2.trans ?_))
  simp [he, h0, (hρ.pos x hx).ne', smul_comm _ (Real.exp (w x))]

/-- **The sections of class** `W^{1,p}` **do not depend on the metric with strip-like ends**: for
two of them the spaces are isomorphic as topological vector spaces, by keeping the map and its
derivatives. -/
theorem exists_equiv_sections (hρ : HasStripLikeEnds P₀ P₁ ρ) (hσ : HasStripLikeEnds P₀ P₁ σ)
    (w : ExponentialWeight P₀ P₁) (F₀ F₁ : ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ e : sections hρ w F₀ F₁ p ≃L[ℝ] sections hσ w F₀ F₁ p,
      ∀ ξ, ∀ᵐ x ∂volume.restrict (domain P₀ P₁),
        ((e ξ).1 x).1 = (ξ.1 x).1 ∧ σ x • ((e ξ).1 x).2 = ρ x • (ξ.1 x).2 := by
  obtain ⟨K, hK⟩ := hρ.isStripLike.exists_le_mul hσ.isStripLike
  obtain ⟨L, hL⟩ := hσ.isStripLike.exists_le_mul hρ.isStripLike
  obtain ⟨e, he⟩ := exists_jetEquiv hρ.aemeasurable hσ.aemeasurable hρ.pos hσ.pos V p hK hL
  refine ⟨e.ofSubmodules _ _ ?_, fun ξ => he ξ⟩
  ext η
  refine ⟨?_, fun h => ⟨e.symm η, mem_sections_of_ae ?_ h, e.apply_symm_apply η⟩⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact mem_sections_of_ae (he ξ) hξ
  · simpa only [e.apply_symm_apply, eq_comm] using he (e.symm η)

end Sections

/-- The punctures as points of the complex plane. -/
def punctures (P₀ P₁ : Finset ℝ) : Set ℂ :=
  (fun t : ℝ => t * Complex.I) '' P₀ ∪ (fun t : ℝ => 1 + t * Complex.I) '' P₁

theorem finite_punctures : (punctures P₀ P₁).Finite :=
  (P₀.finite_toSet.image _).union (P₁.finite_toSet.image _)

theorem mem_punctures {x : ℝ × ℝ} : (x.1 + x.2 * Complex.I : ℂ) ∈ punctures P₀ P₁ ↔
    x ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ (P₁ : Set ℝ) := by
  simp [punctures, Complex.ext_iff, eq_comm, and_comm]

/-- A conformal factor with strip-like ends on the strip with boundary punctures: the larger one of
`1` and `1 / (π d)`, where `d` is the distance to the nearest puncture. -/
def factor (P₀ P₁ : Finset ℝ) (x : ℝ × ℝ) : ℝ :=
  max 1 (π * Metric.infDist (x.1 + x.2 * Complex.I) (punctures P₀ P₁))⁻¹

theorem one_le_factor (x : ℝ × ℝ) : 1 ≤ factor P₀ P₁ x := le_max_left _ _

theorem measurable_factor : Measurable (factor P₀ P₁) := by
  unfold factor
  fun_prop

theorem infDist_pos {x : ℝ × ℝ} (hx : x ∈ domain P₀ P₁) (h : (punctures P₀ P₁).Nonempty) :
    0 < Metric.infDist (x.1 + x.2 * Complex.I) (punctures P₀ P₁) :=
  (finite_punctures.isClosed.notMem_iff_infDist_pos h).1 fun h => hx.2 (mem_punctures.1 h)

/-- The metric in terms of the distance to the nearest puncture has strip-like ends. -/
theorem isStripLike_factor (P₀ P₁ : Finset ℝ) : IsStripLike P₀ P₁ (factor P₀ P₁) := by
  refine ⟨?_, fun x _ => one_pos.trans_le (one_le_factor x), fun ζ hζ => ?_, ?_⟩
  · rcases (punctures P₀ P₁).eq_empty_or_nonempty with h | h
    · exact continuousOn_const.congr fun x _ => show factor P₀ P₁ x = 1 by simp [factor, h]
    · exact continuousOn_const.sup (ContinuousOn.inv₀ (by fun_prop) fun x hx =>
        mul_ne_zero Real.pi_ne_zero (infDist_pos hx h).ne')
  · have hζ' : ζ ∈ punctures P₀ P₁ := by
      rw [← mem_punctures] at hζ
      simpa using hζ
    have h₁ : ∀ᶠ z in 𝓝 ζ, ∀ η ∈ punctures P₀ P₁, dist z ζ ≤ dist z η := by
      refine (eventually_all_finite finite_punctures).2 fun η hη => ?_
      rcases eq_or_ne η ζ with rfl | h
      · exact .of_forall fun z => le_rfl
      · exact ((continuous_id.dist continuous_const).continuousAt.eventually_lt
          (continuous_id.dist continuous_const).continuousAt
          (by simpa using h.symm)).mono fun z hz => hz.le
    have h₂ : ∀ᶠ z in 𝓝 ζ, π * dist z ζ ≤ 1 :=
      (((continuous_const.mul (continuous_id.dist continuous_const)).tendsto ζ).eventually
        (gt_mem_nhds (by simp))).mono fun z hz => le_of_lt hz
    refine ⟨fun z => -Complex.I * (z - ζ), by fun_prop, by simp, by simp, ?_⟩
    filter_upwards [h₁, h₂] with z h₁ h₂
    refine ⟨fun h => by simp [h], fun hz => ?_⟩
    have h₃ : Metric.infDist z (punctures P₀ P₁) = dist z ζ :=
      (Metric.infDist_le_dist_of_mem hζ').antisymm
        ((Metric.le_infDist ⟨ζ, hζ'⟩).2 fun η hη => h₁ η hη)
    have h₄ := infDist_pos hz ⟨ζ, hζ'⟩
    rw [Complex.re_add_im, h₃] at h₄
    rw [factor, Complex.re_add_im, h₃, max_eq_right ((one_le_inv₀ (by positivity)).2 h₂)]
    simp [dist_eq_norm]
  · have h₁ : ∀ᶠ x : ℝ × ℝ in cocompact (ℝ × ℝ), ∀ η ∈ punctures P₀ P₁,
        1 ≤ dist (Complex.equivRealProdCLM.symm x) η :=
      (eventually_all_finite finite_punctures).2 fun η _ =>
        ((tendsto_dist_right_cocompact_atTop η).comp
          Complex.equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact).eventually
            (eventually_ge_atTop 1)
    filter_upwards [h₁] with x h₁ hx
    rw [Complex.equivRealProdCLM_symm_apply] at h₁
    refine max_eq_left ?_
    rcases (punctures P₀ P₁).eq_empty_or_nonempty with h | h
    · simp [h]
    · refine inv_le_one_of_one_le₀ ?_
      nlinarith [(Metric.le_infDist h).2 fun {η} hη => h₁ η hη, Real.two_le_pi]

/-- A smooth function off a finite set with given germs at its points, which vanishes far out. -/
theorem exists_contDiffOn_compl_finite {S : Set ℂ} (hS : S.Finite) {g : ℂ → ℂ → ℝ}
    (hg : ∀ ζ ∈ S, ContDiffOn ℝ ∞ (g ζ) {ζ}ᶜ) :
    ∃ L : ℂ → ℝ, ContDiffOn ℝ ∞ L Sᶜ ∧ (∀ ζ ∈ S, L =ᶠ[𝓝 ζ] g ζ) ∧ L =ᶠ[cocompact ℂ] 0 := by
  have h : ∀ ζ : ℂ, ∃ χ : ContDiffBump ζ, Metric.closedBall ζ χ.rOut ⊆ (S \ {ζ})ᶜ := fun ζ => by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hS.sdiff (t := {ζ})).isClosed.isOpen_compl.mem_nhds (x := ζ) (by simp))
    exact ⟨⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩, h⟩
  choose χ hχ using h
  refine ⟨fun z => ∑ ζ ∈ hS.toFinset, χ ζ z * g ζ z, ContDiffOn.sum fun ζ hζ =>
    (χ ζ).contDiff.contDiffOn.mul ((hg ζ (hS.mem_toFinset.1 hζ)).mono
      (compl_subset_compl.2 (singleton_subset_iff.2 (hS.mem_toFinset.1 hζ)))), fun ζ hζ => ?_, ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 ζ, ∀ η ∈ hS.toFinset, η ≠ ζ → χ η z = 0 :=
      (eventually_all_finset _).2 fun η hη => by
        by_cases h : η = ζ
        · exact .of_forall fun _ h' => absurd h h'
        · have h2 : ζ ∉ tsupport (χ η) := by
            rw [(χ η).tsupport_eq]
            exact fun h' => hχ η h' ⟨hζ, Ne.symm h⟩
          exact (notMem_tsupport_iff_eventuallyEq.1 h2).mono fun z hz _ => hz
    filter_upwards [h1, (χ ζ).eventuallyEq_one] with z h1 h2
    rw [Finset.sum_eq_single ζ (fun η hη h => by rw [h1 η hη h, zero_mul])
      fun h => absurd (hS.mem_toFinset.2 hζ) h, h2, Pi.one_apply, one_mul]
  · have h1 : ∀ᶠ z in cocompact ℂ, ∀ η ∈ hS.toFinset, χ η z = 0 :=
      (eventually_all_finset _).2 fun η _ => by
        have := hasCompactSupport_iff_eventuallyEq.1 (χ η).hasCompactSupport
        rwa [coclosedCompact_eq_cocompact] at this
    filter_upwards [h1] with z h1
    exact Finset.sum_eq_zero fun η hη => by rw [h1 η hη, zero_mul]

/-- **For any punctures there is a metric with strip-like ends**, which is `|dz| / (π |z - ζ|)` near
a puncture `ζ`. -/
theorem exists_hasStripLikeEnds (P₀ P₁ : Finset ℝ) : ∃ ρ, HasStripLikeEnds P₀ P₁ ρ ∧
    ∀ ζ ∈ punctures P₀ P₁, ∀ᶠ z : ℂ in 𝓝[≠] ζ, ρ (z.re, z.im) = (π * ‖z - ζ‖)⁻¹ := by
  have hg : ∀ ζ : ℂ, ContDiffOn ℝ ∞ (fun z => -Real.log (π * ‖z - ζ‖)) {ζ}ᶜ := fun ζ => by
    have h : ∀ z ∈ ({ζ} : Set ℂ)ᶜ, z - ζ ≠ 0 := fun z hz => sub_ne_zero.2 hz
    exact (ContDiffOn.log (contDiffOn_const.mul ((contDiffOn_id.sub contDiffOn_const).norm ℝ h))
      fun z hz => mul_ne_zero Real.pi_ne_zero (norm_ne_zero_iff.2 (h z hz))).neg
  obtain ⟨L, hL, hL', hL0⟩ := exists_contDiffOn_compl_finite
    (finite_punctures (P₀ := P₀) (P₁ := P₁)) fun ζ _ => hg ζ
  have h1 : ∀ ζ ∈ punctures P₀ P₁, ∀ᶠ z : ℂ in 𝓝[≠] ζ,
      Real.exp (L (Complex.equivRealProdCLM.symm (z.re, z.im))) = (π * ‖z - ζ‖)⁻¹ := fun ζ hζ => by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hL' ζ hζ), self_mem_nhdsWithin]
      with z hz hz'
    rw [show Complex.equivRealProdCLM.symm (z.re, z.im) = z from
      Complex.equivRealProdCLM.symm_apply_apply z, hz, Real.exp_neg, Real.exp_log (mul_pos
        Real.pi_pos (norm_pos_iff.2 (sub_ne_zero.2 hz')))]
  have h2 : ∀ x ∈ domain P₀ P₁, Complex.equivRealProdCLM.symm x ∈ (punctures P₀ P₁)ᶜ :=
    fun x hx h => hx.2 (mem_punctures.1 (by rwa [Complex.equivRealProdCLM_symm_apply] at h))
  refine ⟨fun x => Real.exp (L (Complex.equivRealProdCLM.symm x)), ⟨?_, fun x _ => Real.exp_pos _,
    fun ζ hζ => ?_, ?_⟩, h1⟩
  · exact (hL.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn h2).exp
  · have hζ' : ζ ∈ punctures P₀ P₁ := by
      rw [← mem_punctures] at hζ
      simpa using hζ
    refine ⟨fun z => -Complex.I * (z - ζ), by fun_prop, by simp, by simp, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.1 (h1 ζ hζ')] with z hz
    refine ⟨fun h => by simp [h], fun hzd => ?_⟩
    rw [hz fun h : z = ζ => hzd.2 (h ▸ hζ)]
    simp
  · filter_upwards [Complex.equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact
      hL0] with x hx _
    simpa using hx

end Published2.PuncturedStrip

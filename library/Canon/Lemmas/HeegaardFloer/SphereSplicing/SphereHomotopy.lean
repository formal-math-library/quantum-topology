/-
Spheres that are constant off a disc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Spheres that are constant off a disc

Every map of the sphere `OnePoint ℂ` is homotopic to one that is constant off the unit disc: the
disc is blown up to the plane.

## Main definitions

* `HeegaardFloer.SphereSplicing.blow`: the blown-up disc.

## Main results

* `HeegaardFloer.SphereSplicing.homotopic_of_norm`: homotopies of spheres, read on the plane.
* `HeegaardFloer.SphereSplicing.exists_homotopic_blow`: the homotopy.
-/

open Set Filter Topology unitInterval OnePoint

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy of maps of the plane that tend to `x₀` at infinity, uniformly, is one of spheres. -/
theorem homotopic_of_norm {S₀ S₁ : C(OnePoint ℂ, X)} {G : I × ℂ → X} {x₀ : X} (hG : Continuous G)
    (hx₀ : ∀ U ∈ 𝓝 x₀, ∃ B : ℝ, ∀ t z, B < ‖z‖ → G (t, z) ∈ U) (h0 : ∀ z : ℂ, S₀ z = G (0, z))
    (h1 : ∀ z : ℂ, S₁ z = G (1, z)) (h0' : S₀ ∞ = x₀) (h1' : S₁ ∞ = x₀) : S₀.Homotopic S₁ := by
  refine ⟨⟨⟨fun p => p.2.elim x₀ fun z => G (p.1, z), continuous_iff_continuousAt.2 ?_⟩,
    fun w => ?_, fun w => ?_⟩⟩
  · rintro ⟨t, w⟩
    induction w using OnePoint.rec with
    | infty =>
      refine fun U hU => mem_map.2 ?_
      obtain ⟨B, hB⟩ := hx₀ U hU
      have hV : (↑) '' (Metric.closedBall (0 : ℂ) B)ᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint ℂ) :=
        hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hV] with p hp
      rcases hp with ⟨z, hz, h⟩ | h
      · show p.2.elim x₀ _ ∈ U
        rw [← h]
        exact hB _ _ (by simpa using hz)
      · show p.2.elim x₀ _ ∈ U
        rw [show p.2 = ∞ from h]
        exact mem_of_mem_nhds hU
    | coe z =>
      exact ((IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff (x := (t, z))).1
        hG.continuousAt
  · induction w using OnePoint.rec with
    | infty => exact h0'.symm
    | coe z => exact (h0 z).symm
  · induction w using OnePoint.rec with
    | infty => exact h1'.symm
    | coe z => exact (h1 z).symm

/-- The point `z / (s - t ‖z‖)` of the sphere; where the denominator is not positive, the point at
infinity. -/
def blow (s t : ℝ) (z : ℂ) : OnePoint ℂ :=
  if t * ‖z‖ < s then ((z / ((s - t * ‖z‖ : ℝ) : ℂ) : ℂ) : OnePoint ℂ) else ∞

/-- It depends continuously on everything. -/
theorem continuousOn_blow :
    ContinuousOn (fun a : ℝ × ℝ × ℂ => blow a.1 a.2.1 a.2.2) {a | 0 < a.1} := by
  rintro ⟨s, t, z⟩ hs
  refine ContinuousAt.continuousWithinAt ?_
  have h2 : Continuous fun a : ℝ × ℝ × ℂ => a.2.1 * ‖a.2.2‖ := by fun_prop
  rcases lt_or_ge (t * ‖z‖) s with h | h
  · have hc : ContinuousAt (fun a : ℝ × ℝ × ℂ => a.2.2 / ((a.1 - a.2.1 * ‖a.2.2‖ : ℝ) : ℂ))
        (s, t, z) :=
      ContinuousAt.div (by fun_prop) (Complex.continuous_ofReal.comp
        (continuous_fst.sub h2)).continuousAt (by exact_mod_cast (sub_pos.2 h).ne')
    refine (continuous_coe.continuousAt.comp hc).congr ?_
    filter_upwards [(isOpen_lt h2 continuous_fst).mem_nhds h] with a ha using (if_pos ha).symm
  · have e : blow s t z = ∞ := if_neg h.not_gt
    rw [ContinuousAt, e]
    refine le_nhds_infty.2 fun K _ hK => mem_map.2 ?_
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have h3 : max B 0 * (s - t * ‖z‖) < ‖z‖ := by
      have : 0 < ‖z‖ := by
        rcases (norm_nonneg z).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero] at h
          exact absurd hs h.not_gt
        · exact h0
      exact (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (by linarith)).trans_lt this
    filter_upwards [(isOpen_lt (continuous_const.mul (continuous_fst.sub h2))
      (by fun_prop : Continuous fun a : ℝ × ℝ × ℂ => ‖a.2.2‖)).mem_nhds h3] with a ha
    by_cases h4 : a.2.1 * ‖a.2.2‖ < a.1
    · refine Or.inl ⟨_, fun hk => ?_, (if_pos h4).symm⟩
      have h5 := mem_closedBall_zero_iff.1 (hB hk)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sub_pos.2 h4).le,
        div_le_iff₀ (sub_pos.2 h4)] at h5
      have h6 := mul_le_mul_of_nonneg_right (le_max_left B 0) (sub_pos.2 h4).le
      exact absurd ha (by simpa using h5.trans h6)
    · exact Or.inr (if_neg h4)

/-- Every sphere is homotopic to one that is constant off the unit disc. -/
theorem exists_homotopic_blow (T : C(OnePoint ℂ, X)) :
    ∃ T₁ : C(OnePoint ℂ, X), T₁.Homotopic T ∧ T₁ ∞ = T ∞ ∧ ∀ z : ℂ, T₁ z = T (blow 1 1 z) := by
  have hG : Continuous fun a : I × ℂ => T (blow 1 a.1 a.2) := T.continuous.comp
    (continuousOn_blow.comp_continuous (f := fun a : I × ℂ => ((1 : ℝ), (a.1 : ℝ), a.2))
      (by fun_prop) fun _ => zero_lt_one' ℝ)
  have hT : ∀ U ∈ 𝓝 (T ∞), ∃ B : ℝ, ∀ (t : I) z, B < ‖z‖ → T (blow 1 t z) ∈ U := fun U hU => by
    obtain ⟨K, ⟨-, hK⟩, hKU⟩ := hasBasis_nhds_infty.mem_iff.1 (T.continuous.continuousAt hU)
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨B, fun t z hz => hKU ?_⟩
    by_cases h : (t : ℝ) * ‖z‖ < 1
    · refine Or.inl ⟨_, fun hk => hz.not_ge ?_, (if_pos h).symm⟩
      have h5 := mem_closedBall_zero_iff.1 (hB hk)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sub_pos.2 h).le] at h5
      refine le_trans ?_ h5
      rw [le_div_iff₀ (sub_pos.2 h)]
      exact mul_le_of_le_one_right (norm_nonneg z)
        (sub_le_self _ (mul_nonneg t.2.1 (norm_nonneg z)))
    · exact Or.inr (if_neg h)
  refine ⟨continuousMapMk ⟨fun z => T (blow 1 1 z), ?_⟩ (T ∞) ?_, ?_, rfl, fun _ => rfl⟩
  · exact hG.comp (continuous_const.prodMk continuous_id : Continuous fun z : ℂ => ((1 : I), z))
  · refine tendsto_const_nhds.congr' ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with z hz
    exact congrArg T (if_neg (by simpa using hz)).symm
  · exact ContinuousMap.Homotopic.symm
      (homotopic_of_norm hG hT (fun z => by simp [blow]) (fun _ => rfl) rfl rfl)

/-- The blown-up disc at another scale. -/
theorem blow_div {ε : ℝ} (hε : 0 < ε) (z : ℂ) : blow 1 1 (z / ε) = blow ε 1 z := by
  have hn : ‖z / (ε : ℂ)‖ = ‖z‖ / ε := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
  unfold blow
  rw [hn]
  by_cases h : ‖z‖ < ε
  · rw [if_pos (by rwa [one_mul, div_lt_one hε]), if_pos (by rwa [one_mul])]
    have h0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have h1 : ((ε : ℂ) - ‖z‖) ≠ 0 := by exact_mod_cast (sub_pos.2 h).ne'
    congr 1
    push_cast
    rw [one_mul, one_mul, div_div, mul_sub, mul_one, mul_div_cancel₀ _ h0]
  · rw [if_neg (by rwa [one_mul, div_lt_one hε]), if_neg (by rwa [one_mul])]

end HeegaardFloer.SphereSplicing

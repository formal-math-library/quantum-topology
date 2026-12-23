/-
Functions on a disc with holes which turn a map of a surface into a constant.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoledDisc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Maps to the circle on discs with holes

A map of the surface to the circle is defined on the product of the surface and a disc with holes.
It extends to a map of every larger space which is constant outside the disc, but for the points
over some circles around the holes where the map is `-1`.

## Main results

* `FurtherProofs.PropertyP.exists_discStep`: a step on the disc with holes.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_discAngle`: the extension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A step of the disc**: it is `1` on a smaller disc with larger holes, `0` near the circle and
near the holes, and half only on one circle around each of them. -/
theorem exists_discStep {m : ℕ} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ i, |c i| + 4 * ε < 1)
    (hc' : ∀ i j, i ≠ j → 4 * ε < |c i - c j|) : ∃ (χ : ℂ → ℝ) (C : Set ℂ), ContDiff ℝ ∞ χ ∧
      (∀ z : ℂ, χ z = 1 / 2 → ‖z‖ = Real.exp (-ε / 2) ∨ ∃ i, ‖z - c i‖ = Real.exp (-1) * ε) ∧
      (∀ z : ℂ, ‖z‖ < 1 - ε → (∀ i, ε < ‖z - c i‖) → χ z = 1) ∧
      IsCompact C ∧ C ⊆ {z | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} ∧ ∀ z ∉ C, χ z = 0 := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-ε) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hE1 : E < 1 := hE ▸ Real.exp_lt_one_iff.2 (by linarith)
  have hEε : 1 - ε ≤ E := by
    have := Real.add_one_le_exp (-ε)
    rw [hE]
    linarith
  have hE2 : E = Real.exp (-ε / 2) ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hA : 0 < 2 * (E - E ^ 2) := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-1) * ε := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ mul_pos (Real.exp_pos _) hε
  have hrε : 2 * r < ε := by
    have h1 : Real.exp (-1) < 1 / 2 := by
      have := Real.exp_neg_one_lt_d9
      linarith
    rw [hr]
    nlinarith
  let T := Real.smoothTransition
  let T₀ : ℂ → ℝ := fun z => T (1 / 2 + (E - ‖z‖ ^ 2) / (2 * (E - E ^ 2)))
  let T₁ : Fin m → ℂ → ℝ := fun i z => T (‖z - c i‖ ^ 2 / r ^ 2 - 1 / 2)
  have hT₀ : ∀ z, ‖z‖ ≤ E → T₀ z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 1 / 2 ≤ (E - ‖z‖ ^ 2) / (2 * (E - E ^ 2)) := by
      rw [le_div_iff₀ hA]
      nlinarith [norm_nonneg z]
    linarith
  have hT₁ : ∀ i (z : ℂ), 2 * r ≤ ‖z - c i‖ → T₁ i z = 1 := fun i z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 4 ≤ ‖z - c i‖ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  -- at most one factor is not `1`
  have h0 : ∀ i (z : ℂ), ‖z - c i‖ < 2 * r → T₀ z = 1 ∧ ∀ k, k ≠ i → T₁ k z = 1 := fun i z hz => by
    refine ⟨hT₀ z ?_, fun k hk => hT₁ k z ?_⟩
    · have h1 := norm_le_norm_sub_add z (c i)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [hc i]
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (c k : ℂ) z (c i)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h1
      linarith [hc' k i hk]
  refine ⟨fun z => T₀ z * ∏ i, T₁ i z,
    {z | ‖z‖ ^ 2 ≤ 2 * E - E ^ 2 ∧ ∀ i, r ^ 2 / 2 ≤ ‖z - c i‖ ^ 2}, ?_, fun z hz => ?_,
    fun z hz hz' => ?_, ?_, fun z hz => ⟨?_, fun i h => ?_⟩, fun z hz => ?_⟩
  · have h1 : ∀ a : ℂ, ContDiff ℝ ∞ fun z : ℂ => ‖z - a‖ ^ 2 := fun a =>
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    have h2 := h1 0
    simp only [sub_zero] at h2
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.add
      ((contDiff_const.sub h2).div_const _))).mul (contDiff_prod fun i _ =>
        Real.smoothTransition.contDiff.comp (((h1 _).div_const _).sub contDiff_const))
  · by_cases h1 : ∃ i, ‖z - c i‖ < 2 * r
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨h2, h3⟩ := h0 i z hi
      refine .inr ⟨i, ?_⟩
      simp only at hz
      rw [h2, one_mul, Finset.prod_eq_single i (fun k _ hk => h3 k hk) (by simp)] at hz
      have h4 := Real.smoothTransition_eq_half_iff.1 hz
      have h5 : ‖z - c i‖ ^ 2 / r ^ 2 = 1 := by linarith
      rw [div_eq_one_iff_eq (by positivity)] at h5
      rw [← hr]
      exact (pow_left_inj₀ (norm_nonneg _) hr0.le two_ne_zero).1 h5
    · push Not at h1
      refine .inl ?_
      simp only at hz
      rw [Finset.prod_eq_one fun i _ => hT₁ i z (h1 i), mul_one] at hz
      have h4 := Real.smoothTransition_eq_half_iff.1 hz
      have h5 : (E - ‖z‖ ^ 2) / (2 * (E - E ^ 2)) = 0 := by linarith
      rw [div_eq_zero_iff, or_iff_left hA.ne', hE2] at h5
      exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 (by linarith)
  · simp only
    rw [hT₀ z (by linarith), Finset.prod_eq_one fun i _ => hT₁ i z (by linarith [hz' i]), one_mul]
  · refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz => ?_
    · refine (isClosed_le (continuous_norm.pow 2) continuous_const).inter ?_
      have h1 := isClosed_iInter fun i : Fin m => isClosed_le (continuous_const (y := r ^ 2 / 2))
        ((continuous_id.sub (continuous_const (y := (c i : ℂ)))).norm.pow 2)
      rwa [← ofPred_forall] at h1
    · have h1 : ‖z‖ ^ 2 ≤ 1 := hz.1.trans (by nlinarith [sq_nonneg (1 - E)])
      simpa using (sq_le_one_iff₀ (norm_nonneg _)).1 h1
  · have h1 : ‖z‖ ^ 2 < 1 := hz.1.trans_lt (by nlinarith [sq_pos_of_pos (sub_pos.2 hE1)])
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h1
  · have h1 := hz.2 i
    rw [h, sub_self, norm_zero] at h1
    nlinarith
  · by_cases h1 : ‖z‖ ^ 2 ≤ 2 * E - E ^ 2
    · obtain ⟨i, hi⟩ : ∃ i, ‖z - c i‖ ^ 2 < r ^ 2 / 2 := by
        by_contra! h2
        exact hz ⟨h1, h2⟩
      have h2 : T₁ i z = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        have h3 : ‖z - c i‖ ^ 2 / r ^ 2 ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      simp only
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h2, mul_zero]
    · have h2 : T₀ z = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        have h3 : (E - ‖z‖ ^ 2) / (2 * (E - E ^ 2)) ≤ -(1 / 2) := by
          rw [div_le_iff₀ hA]
          nlinarith
        linarith
      simp only
      rw [h2, zero_mul]

namespace SurfaceNeck

variable {K : SurfaceNeck} {m : ℕ} {c : Fin m → ℝ}

/-- **A map of the surface to the circle extends** from a smaller disc with larger holes by the
constant map, off the points over one circle around each hole and one near the boundary where it is
`-1`. -/
theorem exists_discAngle {ε : ℝ} (hε : 0 < ε) (hc : ∀ i, |c i| + 4 * ε < 1)
    (hc' : ∀ i j, i ≠ j → 4 * ε < |c i - c j|) {X : Piece (Fin 2 → ℤˣ) pairTwist}
    {j : K.disc c → X} (hj : Piece.IsPart j) {g : K → ℂ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ s, ‖g s‖ = 1) :
    ∃ θ : X → ℂ, (∀ (a : Fin 2 → ℤˣ) x, θ (a • x) = θ x) ∧
      (∀ x, (∀ y, j y = x → g (K.discBase c y).2 = -1 →
          ‖(K.discBase c y).1‖ ≠ Real.exp (-ε / 2) ∧
            ∀ i, ‖(K.discBase c y).1 - c i‖ ≠ Real.exp (-1) * ε) →
        ‖θ x‖ = 1 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ θ x) ∧
      ∀ y, ‖(K.discBase c y).1‖ < 1 - ε → (∀ i, ε < ‖(K.discBase c y).1 - c i‖) →
        θ (j y) = g (K.discBase c y).2 := by
  obtain ⟨χ, C, hχ, hχ', hχ1, hC, hCD, hχ0⟩ := exists_discStep hε hc hc'
  let F : K.disc c → ℂ := fun y =>
    (1 - χ (K.discBase c y).1 : ℝ) + χ (K.discBase c y).1 * g (K.discBase c y).2
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ F := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((1 - χ p.1 : ℝ) : ℂ) + χ p.1 * p.2 := by
      have h2 : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
      exact (h2.comp (contDiff_const.sub (hχ.comp contDiff_fst))).add
        ((h2.comp (hχ.comp contDiff_fst)).mul contDiff_snd)
    have h2 : ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (K.discBase c) := IsLabelling.contMDiff_base
    exact h1.contMDiff.comp ((contMDiff_fst.comp h2).prodMk_space
      (hg.comp (contMDiff_snd.comp h2)))
  have hF0 : ∀ y, F y = 0 → χ (K.discBase c y).1 = 1 / 2 ∧ g (K.discBase c y).2 = -1 :=
    fun y h => by
      have h1 : ((1 - χ (K.discBase c y).1 : ℝ) : ℂ) =
        -(χ (K.discBase c y).1 * g (K.discBase c y).2) := eq_neg_of_add_eq_zero_left h
      have h2 := congrArg norm h1
      rw [norm_neg, norm_mul, hg1, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs] at h2
      have h3 : χ (K.discBase c y).1 = 1 / 2 := by rcases h2 with h2 | h2 <;> linarith
      rw [h3] at h1
      refine ⟨h3, ?_⟩
      push_cast at h1
      linear_combination 2 * h1
  let θ : X → ℂ := extend j (fun y => F y / ‖F y‖) 1
  have hθ : ∀ y, θ (j y) = F y / ‖F y‖ := fun y => hj.injective.extend_apply _ _ y
  have hθ1 : ∀ x ∉ range j, θ x = 1 := fun x hx => extend_apply' _ _ _ hx
  refine ⟨θ, fun a x => ?_, fun x hx => ?_, fun y h1 h2 => ?_⟩
  · by_cases h1 : x ∈ range j
    · obtain ⟨y, rfl⟩ := h1
      have h2 : K.discBase c (a • y) = K.discBase c y := IsLabelling.base_smul a y
      rw [← hj.map_smul, hθ, hθ]
      simp only [F, h2]
    · rw [hθ1 x h1, hθ1 _ fun ⟨y, hy⟩ => h1 ⟨a⁻¹ • y, by rw [hj.map_smul, hy, inv_smul_smul]⟩]
  · by_cases h1 : x ∈ range j
    · obtain ⟨y, rfl⟩ := h1
      have h2 : F y ≠ 0 := fun h => by
        obtain ⟨h3, h4⟩ := hF0 y h
        obtain ⟨h5, h6⟩ := hx y rfl h4
        exact (hχ' _ h3).elim h5 fun ⟨i, hi⟩ => h6 i hi
      refine ⟨?_, (hj.isLocalDiffeomorph y).contMDiffAt_comp_iff.1 ?_⟩
      · rw [hθ, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h2)]
      · have h3 : θ ∘ j = fun y => F y / ‖F y‖ := funext hθ
        have h4 : ContDiffAt ℝ ∞ (fun z : ℂ => z / ‖z‖) (F y) :=
          contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
            (contDiffAt_norm ℝ h2)).inv (by simpa using h2))
        rw [h3]
        exact h4.contMDiffAt.comp y (hF y)
    · have h2 : IsCompact (j '' (K.discBase c ⁻¹' (C ×ˢ univ))) :=
        (IsLabelling.isCompact_preimage_base (hC.prod isCompact_univ)
          fun p hp => hCD hp.1).image hj.contMDiff.continuous
      have h3 : θ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [h2.isClosed.isOpen_compl.mem_nhds
          fun h => h1 (image_subset_range _ _ h)] with y hy
        by_cases h4 : y ∈ range j
        · obtain ⟨y, rfl⟩ := h4
          have h5 := hχ0 _ fun h => hy ⟨y, ⟨h, trivial⟩, rfl⟩
          simp [hθ, F, h5]
        · exact hθ1 y h4
      exact ⟨by rw [h3.eq_of_nhds, norm_one], contMDiffAt_const.congr_of_eventuallyEq h3⟩
  · have h3 : F y = g (K.discBase c y).2 := by simp [F, hχ1 _ h1 h2]
    rw [hθ, h3, hg1, Complex.ofReal_one, div_one]

end SurfaceNeck

end FurtherProofs.PropertyP

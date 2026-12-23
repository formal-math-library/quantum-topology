/-
Connections with small curvature on a shell about a point are replaced by connections with small
curvature near the point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.HoleGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OuterExtension

/-!
# Cutting a connection off near a point

Let a connection have small energy on a shell about a point, with bounded self-dual curvature there.
There is a gauge off the orbit of the point in which the connection can be cut off near the orbit
with a small error of the curvature.

## Main results

* `FurtherProofs.PropertyP.exists_isHoleGauge`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The error of the curvature depends on the gauge only where the cut-off does not vanish. -/
theorem fillingError_congr {χ χ' : E₄ → ℝ} {v v' : E₄ → ℍ[ℝ]} {B : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {y : E₄}
    (hχ : χ =ᶠ[𝓝 y] χ') (hv : ∀ᶠ z in 𝓝 y, χ z ≠ 0 → v =ᶠ[𝓝 z] v') (w w' : E₄) :
    fillingError χ v B w w' y = fillingError χ' v' B w w' y := by
  have h1 : filledForm χ v B =ᶠ[𝓝 y] filledForm χ' v' B := by
    filter_upwards [hχ, hv] with z hz hz'
    by_cases h0 : χ z = 0
    · rw [filledForm, filledForm, ← hz, h0, zero_smul, zero_smul]
    · rw [filledForm, filledForm, ← hz, gaugeForm, gaugeForm, (hz' h0).fderiv_eq,
        (hz' h0).eq_of_nhds]
  have h2 : formCurvature (filledForm χ v B) y w w' =
      formCurvature (filledForm χ' v' B) y w w' := by
    simp only [formCurvature, h1.fderiv_eq, h1.eq_of_nhds]
  rw [fillingError, fillingError, h2, ← hχ.eq_of_nhds]
  by_cases h0 : χ y = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [(hv.self_of_nhds h0).eq_of_nhds]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Gauges about holes.** -/
theorem exists_isHoleGauge (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) :
    ∃ θ ε C : ℝ, 0 < θ ∧ 0 < ε ∧ 0 < C ∧ ∀ {p : E₄ → M} {r : M → E₄} {R : ℝ},
      IsFrameChart he p r R θ →
      (∀ g : G, ∀ y ∈ p '' ball 0 R, g • y ∈ p '' ball 0 R → g = 1) →
      HasOuterExtension I q (p 0) →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ 8 * ρ₀ ≤ R ∧ ∀ {ρ L E : ℝ} {A : Fin 4 → M → ℍ[ℝ]}, 0 < ρ → ρ ≤ ρ₀ →
        IsConnection I q A → 0 ≤ E → E ≤ ε → L ^ 2 * ρ ^ 4 ≤ ε →
        ∫⁻ x in p '' {y | ρ / 300 < ‖y‖ ∧ ‖y‖ < 8 * ρ}, ENNReal.ofReal (energyDensity he A x)
          ∂frameVolume e ≤ ENNReal.ofReal E →
        (∀ y, ρ / 300 < ‖y‖ → ‖y‖ < 8 * ρ → ∀ i, ‖selfDualCurvature he A i (p y)‖ ≤ L) →
        ∃ (X : M → ℝ) (V : M → ℍ[ℝ]), IsHoleGauge I p ρ q X V ∧
          ∀ k : ℝ≥0∞, 1 ≤ k → k ≤ 5 / 2 → ∀ i j,
            eLpNorm (cutError he X V A i j) k (frameVolume e) ≤
              ENNReal.ofReal (C * √(E + L ^ 2 * ρ ^ 4) * ρ ^ (4 / k.toReal - 2)) := by
  obtain ⟨ε, C, hε, hC, hfill⟩ := exists_filling
  set θ : ℝ := min (1 / 256) (√ε / 471) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 256 := min_le_left _ _
  have hθ2 : (471 * θ) ^ 2 ≤ ε := by
    have h1 : 471 * θ ≤ √ε := by
      have := min_le_right (1 / 256) (√ε / 471)
      rw [← hθ] at this
      linarith
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hε.le)
  refine ⟨θ, ε / 68, Fintype.card G * (128 * (9 * C)), hθ0, by positivity, by
    have : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity, ?_⟩
  intro p r R hp hV hext
  have h0R : (0 : E₄) ∈ ball 0 R := mem_ball_self hp.pos
  obtain ⟨B₀, hB₀, hB₀V, hB₀e⟩ := hext (p '' ball 0 R)
    (hp.isOpen_image.mem_nhds (mem_image_of_mem p h0R))
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.1
    ((hp.contMDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds h0R)).preimage_mem_nhds hB₀)
  refine ⟨min (R / 8) s, lt_min (by have := hp.pos; positivity) hs, by
    have := min_le_left (R / 8) s
    linarith, ?_⟩
  intro ρ L E A hρ hρ₀ hA hE0 hE hL hcurv hsd
  have hρR : 8 * ρ ≤ R := by
    have := min_le_left (R / 8) s
    linarith
  have hρs : ball (0 : E₄) ρ ⊆ ball 0 s := ball_subset_ball (hρ₀.trans (min_le_right _ _))
  set B := formPullback he p A with hB
  have hAs : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) := fun i => (hA i).1
  have hBs (x : E₄) (hx : x ∈ ball 0 R) : ContDiffAt ℝ ∞ B x ∧ ∀ w, (B x w).re = 0 :=
    ⟨(contDiffOn_formPullback isOpen_ball hp.contMDiffOn hAs).contDiffAt (isOpen_ball.mem_nhds hx),
      re_formPullback fun i => (hA i).2.1⟩
  have hmem (x : E₄) (hx : ‖x‖ < 8 * ρ) : x ∈ ball (0 : E₄) R :=
    mem_ball_zero_iff.2 (hx.trans_le hρR)
  -- the hypotheses in coordinates
  have hcurv' : ∫⁻ x in {x | ρ / 300 < dist x 0 ∧ dist x 0 < 8 * ρ},
      ENNReal.ofReal (curvatureSq B x) ≤ ENNReal.ofReal (68 * E) := by
    simp only [dist_zero_right]
    set S : Set E₄ := {y | ρ / 300 < ‖y‖ ∧ ‖y‖ < 8 * ρ}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
    have hc : Continuous (energyDensity he A) := by
      have h := fun i j => (contMDiff_curvature he hAs i j).continuous
      exact continuous_finsetSum _ fun i _ => ((h _ _).norm.pow 2).add ((h _ _).norm.pow 2)
    calc ∫⁻ y in S, ENNReal.ofReal (curvatureSq B y)
        ≤ ∫⁻ y in S, 34 * ENNReal.ofReal (energyDensity he A (p y)) := by
          refine setLIntegral_mono' hS fun y hy => ?_
          refine (ENNReal.ofReal_le_ofReal (hp.sum_norm_formCurvature_sq_le hθ1 (hmem y hy.2)
            hAs).1).trans_eq ?_
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = 34 * ∫⁻ y in S, ENNReal.ofReal (energyDensity he A (p y)) :=
          lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 34 * (2 * ENNReal.ofReal E) := by
          gcongr
          exact (hp.setLIntegral_image_le hS (fun y hy => hmem y hy.2)
            hc.measurable.ennreal_ofReal).2.trans (mul_le_mul_right hcurv _)
      _ = _ := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hsd' (x : E₄) (h1 : ρ / 300 < dist x 0) (h2 : dist x 0 < 8 * ρ) :
      selfDualSq B x ≤ (3 * L) ^ 2 + ε * curvatureSq B x := by
    rw [dist_zero_right] at h1 h2
    refine (hp.sum_norm_formCurvature_sq_le hθ1 (hmem x h2) hAs).2.trans (add_le_add ?_
      (mul_le_mul_of_nonneg_right hθ2 (curvatureSq_nonneg _ _)))
    have h3 := Finset.sum_le_sum fun (i : Fin 3) (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hsd x h1 h2 i) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith [sq_nonneg L]
  obtain ⟨χ, v, hχ, hv, hfs, hfe⟩ := hfill (A := B) (W := ball 0 R) (c := 0) (r := ρ) (Λ := 3 * L)
    (E := 68 * E) hρ (ball_subset_ball hρR) (fun x hx _ => hBs x hx) (by positivity) (by linarith)
    (by linarith) hcurv' hsd'
  have hχ0 : χ 0 = 0 := hχ.eq_zero 0 (by rw [dist_self]; positivity)
  -- the gauge and the cut-off on the manifold
  obtain ⟨V, c, hc, hVt, hV1, hVv⟩ := hB₀e {p 0} (singleton_subset_iff.2 (mem_of_mem_nhds hB₀))
    (v ∘ r) (by
      rintro _ ⟨⟨y, hy, rfl⟩, hy0⟩
      have h1 : r (p y) ≠ 0 := by
        rw [hp.left_inv y hy]
        rintro rfl
        exact hy0 rfl
      exact ⟨(hv _ h1).1.contMDiffAt.comp (p y) (hp.contMDiffOn_inv.contMDiffAt
        (hp.isOpen_image.mem_nhds (mem_image_of_mem p hy))), (hv _ h1).2⟩)
  have hρR' : ρ < R := by linarith
  obtain ⟨X, hX, hXs, hXp, hX1⟩ := hp.exists_invariant_extension ht hV hρR' hχ.contDiff
    fun y hy => hχ.eq_one y (by rwa [dist_zero_right])
  have hsub : ball (0 : E₄) ρ ⊆ ball 0 R := ball_subset_ball hρR'.le
  have h : IsHoleGauge I p ρ q X V := by
    refine ⟨hX, hXs, fun x => ?_, fun y hy => ?_, hX1, hVt, fun x hx => hV1 x hx⟩
    · by_cases hx : ∃ g : G, g • x ∈ p '' ball 0 ρ
      · obtain ⟨g, y, hy, hyx⟩ := hx
        rw [← hXs g x, ← hyx, hXp y (hsub hy)]
        exact hχ.mem_Icc y
      · push Not at hx
        rw [hX1 x hx]
        exact ⟨zero_le_one, le_rfl⟩
    · rw [hXp y (mem_ball_zero_iff.2 (by linarith))]
      exact hχ.eq_zero y (by rwa [dist_zero_right])
  -- the error in coordinates
  have hne {z : E₄} (hz : χ z ≠ 0) : z ≠ 0 := fun h0 => hz (h0 ▸ hχ0)
  have hVp {z : E₄} (hz : z ∈ ball 0 ρ) (hz0 : z ≠ 0) : V ∘ p =ᶠ[𝓝 z] fun x => v x * c := by
    filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hz0] with w hw hw0
    have h1 : p w ≠ p 0 := fun h1 =>
      hw0 (by rw [← hp.left_inv w (hsub hw), h1, hp.left_inv 0 h0R])
    rw [Function.comp_apply, hVv (p w) ⟨hsB (hρs hw), h1⟩, Function.comp_apply,
      hp.left_inv w (hsub hw)]
  have herr (y : E₄) (hy : y ∈ ball 0 ρ) (w w' : E₄) :
      ‖fillingError (X ∘ p) (V ∘ p) B w w' y‖ = ‖fillingError χ v B w w' y‖ := by
    have h1 : X ∘ p =ᶠ[𝓝 y] χ := by
      filter_upwards [isOpen_ball.mem_nhds (hsub hy)] with z hz using hXp z hz
    have h2 : ∀ᶠ z in 𝓝 y, (X ∘ p) z ≠ 0 → V ∘ p =ᶠ[𝓝 z] fun x => v x * c := by
      filter_upwards [isOpen_ball.mem_nhds hy, h1] with z hz hz1 hz2
      exact hVp hz (hne (hz1 ▸ hz2))
    rw [fillingError_congr h1 h2]
    exact norm_fillingError_mul_const hc (Eventually.of_forall fun z hz =>
      (hv z (hne hz)).1.differentiableAt (by simp)) (hfs y (hsub hy)).1 w w'
  refine ⟨X, V, h, fun k hk hk' i j => ?_⟩
  have hk1 : k ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hk'
  refine (h.eLpNorm_cutError_le ht hp hρ hρR' hA (f := fun i j => fillingError χ v B
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hk hk1 (fun i j => ?_)
    (fun i j y hy => ?_) (fun i j => hfe _ _ (by simp) (by simp) k hk hk') i j).trans ?_
  · exact (continuousOn_fillingError hρ hχ (fun x _ hx => (hBs x (hmem x (by
      rw [dist_zero_right] at hx
      linarith))).1) hv (fun x hx => (hfs x (hsub hx)).1) _ _).aestronglyMeasurable
        measurableSet_ball
  · refine (hp.norm_le_sum (hθ1.trans (by norm_num)) (hsub hy)
      (fun i j => cutError he X V A i j (p y)) i j).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← herr y hy]
    exact congrArg _ (h.fillingError_eq_sum ht hp hV hρ hA (hsub hy) _ _).symm
  · have h1 : √(68 * E + (3 * L) ^ 2 * ρ ^ 4) ≤ 9 * √(E + L ^ 2 * ρ ^ 4) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow 9, Real.sq_sqrt (by positivity)]
      have : 0 ≤ L ^ 2 * ρ ^ 4 := by positivity
      linarith
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 128, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity :
      0 ≤ Fintype.card G * 128 * C * ρ ^ (4 / k.toReal - 2))
    linarith

end FurtherProofs.PropertyP

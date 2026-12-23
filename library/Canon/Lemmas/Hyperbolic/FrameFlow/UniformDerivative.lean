import Canon.Lemmas.Hyperbolic.FrameFlow.SmoothFunction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform differentiability of translations on a compact quotient

Translating a smooth function on `G ⧸ Γ` along a curve through the identity is differentiable in
the uniform norm.
-/

noncomputable section

open Matrix Complex Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff

namespace Hyperbolic.FrameFlow

variable {Γ : Subgroup G}

/-- Smooth functions on a quotient are continuous. -/
lemma continuous_of_mem_smoothFunctions {φ : G ⧸ Γ → ℝ} (hφ : φ ∈ smoothFunctions (G ⧸ Γ)) :
    Continuous φ := by
  rw [(QuotientGroup.isQuotientMap_mk Γ).continuous_iff]
  have hc : Continuous fun h : G => orbitFun φ ((1 : G) : G ⧸ Γ) ((h⁻¹ : G) : Matrix _ _ ℂ) :=
    (hφ _).continuousOn.comp_continuous (continuous_subtype_val.comp continuous_inv)
      fun h => coe_mem_posDet _
  refine hc.congr fun h => ?_
  simp only [orbitFun, nrm_coe, inv_inv, Function.comp_apply]
  exact congrArg φ (congrArg QuotientGroup.mk (mul_one h))

/-- A smooth function as a continuous map. -/
def toContMap : smoothFunctions (G ⧸ Γ) →ₗ[ℝ] C(G ⧸ Γ, ℝ) where
  toFun φ := ⟨φ, continuous_of_mem_smoothFunctions φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma toContMap_apply (φ : smoothFunctions (G ⧸ Γ)) (q : G ⧸ Γ) :
    toContMap φ q = (φ : G ⧸ Γ → ℝ) q := rfl

/-- Translation of smooth functions. -/
def translateSmooth (g : G) (φ : smoothFunctions (G ⧸ Γ)) : smoothFunctions (G ⧸ Γ) :=
  ⟨translateFun g φ, translateFun_mem_smoothFunctions g φ.2⟩

/-- First-order approximation, uniform on a compact set, with a bound on the derivative. -/
lemma exists_uniform_linear_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M, 0 ≤ M ∧ (∀ A ∈ K, ∀ V, |fderiv ℝ f A V| ≤ M * ‖V‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ A ∈ K, ∀ V, ‖V‖ < δ →
        |f (A + V) - f A - fderiv ℝ f A V| ≤ ε * ‖V‖ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hc : ContinuousOn (fderiv ℝ f) (Metric.cthickening r K) :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hrU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono (Metric.self_subset_cthickening K))
  refine ⟨max M 0, le_max_right _ _, fun A hA V => ((fderiv ℝ f A).le_opNorm V).trans
    (mul_le_mul_of_nonneg_right ((hM A hA).trans (le_max_left _ _)) (norm_nonneg V)), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1
    (hK.cthickening.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min δ r, lt_min hδ hr, fun A hA V hV => ?_⟩
  have hball : Metric.ball A (min δ r) ⊆ Metric.cthickening r K := fun B hB =>
    Metric.mem_cthickening_of_dist_le B A r K hA
      ((Metric.mem_ball.1 hB).le.trans (min_le_right _ _))
  have h := (convex_ball A (min δ r)).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := f) (φ := fderiv ℝ f A) (C := ε) (fun B hB =>
      ((hf.contDiffAt (hU.mem_nhds (hrU (hball hB)))).differentiableAt (by simp)))
    (fun B hB => ?_) (Metric.mem_ball_self (lt_min hδ hr))
    (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hV : A + V ∈ _)
  · simpa [Real.norm_eq_abs] using h
  · rw [← dist_eq_norm]
    exact (hδc B (hball hB) A (Metric.self_subset_cthickening K hA)
      ((Metric.mem_ball.1 hB).trans_le (min_le_left _ _))).le

lemma norm_mul_le_two_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, two_mul, add_mul]
  gcongr <;> exact Matrix.norm_entry_le_entrywise_sup_norm _

variable [CompactSpace (G ⧸ Γ)]

/-- A compact quotient has a compact set of representatives. -/
lemma exists_isCompact_representatives :
    ∃ K : Set G, IsCompact K ∧ ∀ q : G ⧸ Γ, ∃ h ∈ K, (QuotientGroup.mk h : G ⧸ Γ) = q := by
  haveI : LocallyCompactSpace G :=
    haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
      inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
    (SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  obtain ⟨K₀, hK₀, h1⟩ := exists_compact_mem_nhds (1 : G)
  have hcov : (univ : Set (G ⧸ Γ)) ⊆ ⋃ g : G, QuotientGroup.mk '' interior ((g * ·) '' K₀) := by
    rintro q -
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine Set.mem_iUnion.2 ⟨g, Set.mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 ?_)⟩
    simpa using (Homeomorph.mulLeft g).isOpenMap.image_mem_nhds h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G => (QuotientGroup.mk '' interior ((g * ·) '' K₀) : Set (G ⧸ Γ)))
    (fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcov
  refine ⟨⋃ g ∈ s, (g * ·) '' K₀,
    s.finite_toSet.isCompact_biUnion fun g _ => hK₀.image (continuous_const_mul g), fun q => ?_⟩
  obtain ⟨g, hg, y, hy, hyq⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ q))
  exact ⟨y, Set.mem_biUnion hg (interior_subset hy), hyq⟩

/-- Translation along a curve is differentiable in the uniform norm. -/
lemma hasDerivAt_toContMap_translate (φ : smoothFunctions (G ⧸ Γ)) {c : ℝ → G}
    {X₀ : Matrix (Fin 2) (Fin 2) ℂ} (h0 : c 0 = 1)
    (hc : HasDerivAt (fun s => (c s : Matrix (Fin 2) (Fin 2) ℂ)) X₀ 0) :
    HasDerivAt (fun s => toContMap (translateSmooth (c s) φ)) (toContMap (derivLin X₀ φ)) 0 := by
  obtain ⟨K, hK, hKq⟩ := exists_isCompact_representatives (Γ := Γ)
  set q₀ : G ⧸ Γ := ((1 : G) : G ⧸ Γ)
  set F := orbitFun (φ : G ⧸ Γ → ℝ) q₀
  have hF : ContDiffOn ℝ ∞ F posDet := φ.2 q₀
  set K' := (fun h : G => ((h⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℂ)) '' K
  have hK' : IsCompact K' := hK.image (continuous_subtype_val.comp continuous_inv)
  have hKU : K' ⊆ posDet := by rintro _ ⟨h, -, rfl⟩; exact coe_mem_posDet _
  obtain ⟨M₁, hM₁⟩ := hK'.exists_bound_of_continuousOn continuousOn_id
  haveI : ProperSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.proper ℝ _
  obtain ⟨M₂, hM₂0, hM₂, happrox'⟩ := exists_uniform_linear_approx isOpen_posDet hF hK' hKU
  set M := 2 * max M₁ 0 * (1 + max M₂ 0) * (2 + ‖X₀‖) + 1
  have hMpos : 0 < M := by positivity
  have hkey : ∀ (s : ℝ) (h : G),
      toContMap (translateSmooth (c s) φ) (h : G ⧸ Γ) =
        F (((h⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℂ) * (c s : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      toContMap (derivLin X₀ φ) (h : G ⧸ Γ) =
        fderiv ℝ F ((h⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℂ)
          (((h⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℂ) * X₀) := fun s h => by
    have hq : (h : G ⧸ Γ) = (h⁻¹)⁻¹ • q₀ := by
      rw [inv_inv]; exact congrArg QuotientGroup.mk (mul_one h).symm
    constructor
    · rw [← SpecialLinearGroup.coe_mul]
      simp only [toContMap_apply, translateSmooth, translateFun, F, orbitFun, nrm_coe,
        _root_.mul_inv_rev, inv_inv, ← smul_smul]
      rw [hq, inv_inv]
    · rw [← derivFun_smul_nrm φ.2 q₀ X₀ (coe_mem_posDet _)]
      simp only [toContMap_apply, coe_derivLin, orbitFun, nrm_coe, ← hq]
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hη : 0 < ε / M := by positivity
  obtain ⟨δ, hδ, happrox⟩ := happrox' _ hη
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.1 hc).def (lt_min hη one_pos)
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, |s| * (2 * max M₁ 0 * (1 + ‖X₀‖)) < δ := by
    have ht : Tendsto (fun s : ℝ => |s| * (2 * max M₁ 0 * (1 + ‖X₀‖))) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact ht.eventually_lt_const hδ
  filter_upwards [hlo, hsmall] with s hs hsδ
  simp only [zero_add, h0, SpecialLinearGroup.coe_one] at hs ⊢
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro q
  obtain ⟨h, hh, rfl⟩ := hKq q
  set A : Matrix (Fin 2) (Fin 2) ℂ := ((h⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℂ)
  have hA : A ∈ K' := ⟨h, hh, rfl⟩
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, (hkey s h).1, (hkey s h).2]
  have he0 : toContMap (translateSmooth 1 φ) (h : G ⧸ Γ) = F A := by
    have := (hkey 0 h).1
    rwa [h0, SpecialLinearGroup.coe_one, mul_one] at this
  rw [he0]
  set V := A * ((c s : Matrix (Fin 2) (Fin 2) ℂ) - 1)
  set R := (c s : Matrix (Fin 2) (Fin 2) ℂ) - 1 - s • X₀ with hR
  have hA1 : ‖A‖ ≤ max M₁ 0 := (hM₁ A hA).trans (le_max_left _ _)
  have hsnorm : ‖R‖ ≤ min (ε / M) 1 * |s| := by simpa [hR, Real.norm_eq_abs] using hs
  have hR1 : ‖(c s : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ (1 + ‖X₀‖) * |s| := by
    have : (c s : Matrix (Fin 2) (Fin 2) ℂ) - 1 = R + s • X₀ := by rw [hR]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
    refine add_le_add (hsnorm.trans ?_) (mul_comm _ _).le
    exact mul_le_of_le_one_left (abs_nonneg s) (min_le_right _ _)
  have hV : ‖V‖ ≤ 2 * max M₁ 0 * ((1 + ‖X₀‖) * |s|) :=
    (norm_mul_le_two_mul A _).trans (by gcongr)
  have hAV : A * (c s : Matrix (Fin 2) (Fin 2) ℂ) = A + V := by
    simp only [V, mul_sub, mul_one]; abel
  have hsplit : fderiv ℝ F A V = fderiv ℝ F A (A * R) + s • fderiv ℝ F A (A * X₀) := by
    rw [← map_smul, ← map_add, ← mul_smul_comm, ← mul_add]
    simp [V, hR]
  have hAR : |fderiv ℝ F A (A * R)| ≤ max M₂ 0 * (2 * max M₁ 0 * (ε / M * |s|)) := by
    refine (hM₂ A hA _).trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (le_max_right _ _))
    exact (norm_mul_le_two_mul A R).trans (mul_le_mul (by gcongr)
      (hsnorm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)))
      (norm_nonneg _) (by positivity))
  rw [hAV, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h1 := happrox A hA V (hV.trans_lt (by linarith))
  calc |F (A + V) - F A - s * fderiv ℝ F A (A * X₀)|
      = |(F (A + V) - F A - fderiv ℝ F A V) + fderiv ℝ F A (A * R)| := by
        rw [hsplit, smul_eq_mul]; congr 1; ring
    _ ≤ ε / M * (2 * max M₁ 0 * ((1 + ‖X₀‖) * |s|)) +
        max M₂ 0 * (2 * max M₁ 0 * (ε / M * |s|)) :=
      (abs_add_le _ _).trans (add_le_add (h1.trans (by gcongr)) hAR)
    _ = (2 * max M₁ 0 * (1 + ‖X₀‖ + max M₂ 0)) * (ε / M) * |s| := by ring
    _ ≤ M * (ε / M) * |s| := by
        gcongr
        simp only [M]
        nlinarith [mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0),
          mul_nonneg (mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0)) (norm_nonneg X₀),
          le_max_right M₁ 0, norm_nonneg X₀]
    _ = ε * |s| := by rw [mul_div_cancel₀ _ hMpos.ne']

end Hyperbolic.FrameFlow

/-
Flows that move the values of a map at constant velocity.
-/
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar

/-!
# Flows that move the values of a map at constant velocity

Near a compact set where the differential of a smooth map to a vector space is onto, a flow moves
the values of the map with a given velocity, for small times.

## Main results

* `Published2.Links.Manifold3.exists_slideFlow`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

/-- **The flow.**  Near a compact set where the differential of a smooth map `G` is onto, a global
flow changes `G` by `t • v` in small times `t`, and keeps to the domain of `G`. -/
theorem exists_slideFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : M → F} {O C : Set M} (hO : IsOpen O)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hreg : ∀ x ∈ C, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G x)) (v : F) :
    ∃ (Φ : ℝ → M → M) (V : Set M) (η : ℝ), 0 < η ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧ IsOpen V ∧ C ⊆ V ∧
      ∀ x ∈ V, ∀ t, |t| ≤ η → Φ t x ∈ O ∧ G (Φ t x) = G x + t • v := by
  obtain ⟨X, K, V₁, hXs, hK, hzero, hV₁, hCV, hV₁O, hXG⟩ :=
    Canon.exists_field_mfderiv_eq hO hG hC hCO hreg v
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := Canon.exists_flow_of_eq_zero hXs hK hzero
  have hΦ := Canon.contMDiff_flow_of_eq_zero hXs hΦ0 hint hK hzero
  have hΦc : Continuous fun p : ℝ × M => Φ p.1 p.2 := hΦ.continuous
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1
    (hC.eventually_forall_of_forall_eventually (P := fun t x => Φ t x ∈ V₁) (x₀ := (0 : ℝ))
      fun x hx => (hΦc.tendsto (0, x)).eventually_mem (hV₁.mem_nhds (by rw [hΦ0]; exact hCV hx)))
  refine ⟨Φ, {x | ∀ t ∈ Icc (-(ε / 2)) (ε / 2), Φ t x ∈ V₁}, ε / 2, by positivity, hΦ, hΦ0, hadd,
    isOpen_iff_mem_nhds.2 fun x hx => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => ((hΦc.comp continuous_swap).tendsto (x, t)).eventually_mem
        (hV₁.mem_nhds (hx t ht)), fun x hx t ht => hεC (y := t) ?_ x hx, fun x hx t ht => ?_⟩
  · rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 ht).trans_lt (half_lt_self hε)
  have ht' := abs_le.1 ht
  refine ⟨hV₁O (hx t ht'), ?_⟩
  have hd : ∀ t ∈ Icc (-(ε / 2)) (ε / 2),
      HasDerivWithinAt (fun t => G (Φ t x) - t • v) 0 (Icc (-(ε / 2)) (ε / 2)) t := fun t ht => by
    have h1 := (((hG.contMDiffAt (hO.mem_nhds (hV₁O (hx t ht)))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t (hint x t)).hasFDerivAt
    have h2 : HasDerivAt (fun t => G (Φ t x)) v t := by
      let L : ℝ →L[ℝ] F := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G (Φ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t x)))
      have h3 : L 1 = v :=
        (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G (Φ t x)) (one_smul ℝ (X (Φ t x)))).trans
          (hXG _ (hx t ht))
      have h4 : HasFDerivAt (fun t => G (Φ t x)) L t := h1
      simpa [h3] using h4.hasDerivAt
    simpa using (h2.fun_sub ((hasDerivAt_id' t).smul_const v)).hasDerivWithinAt
  have hc0 : (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have := (convex_Icc (-(ε / 2)) (ε / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun t _ => by simp) hc0 ht'
  simp only [zero_mul, norm_le_zero_iff, hΦ0, zero_smul, sub_zero] at this
  exact sub_eq_iff_eq_add.1 (sub_eq_zero.1 this)

end Published2.Links.Manifold3

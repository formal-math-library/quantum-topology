/-
Rules for the signs of slow changes between linear equations on the cylinder.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Separation
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowSystems

/-!
# Rules for slow changes

The signs of slow changes between loops are quotients of signs of the loops. These quotients are
unique. If the loops depend on parameters, then the signs can be read along other parameters.

## Main results

* `FarFloer.Taubes.AreSlowSigns.comp`: other parameters.
* `FarFloer.Taubes.AreSlowSigns.mul_eq_mul`: **the quotients are unique**.
* `FarFloer.Taubes.AreLoopSigns.exists_areSlowSigns_sub`: changes from a loop `A` to `A - x`.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Set
open FurtherProofs.InstantonKnot (BorderFunction)
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2}

section Slow

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {K : Set V} {A : V → ℝ → ℂ →L[ℝ] ℂ} {E E' : V → ℤ}

theorem AreSlowSigns.mono (h : AreSlowSigns σ₀ K A E) {L : Set V} (hL : L ⊆ K) :
    AreSlowSigns σ₀ L A E := by
  obtain ⟨h1, c, hc, h2⟩ := h
  exact ⟨fun x hx => h1 x (hL hx), c, hc, fun ψ l hψ hψ' =>
    h2 ψ l hψ fun s => ⟨hL (hψ' s).1, (hψ' s).2⟩⟩

/-- The signs of slow changes along other parameters. -/
theorem AreSlowSigns.comp (h : AreSlowSigns σ₀ K A E) {φ : W → V} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : LipschitzWith 1 φ) {L : Set W} (hL : MapsTo φ L K) :
    AreSlowSigns σ₀ L (fun x => A (φ x)) fun x => E (φ x) := by
  obtain ⟨h1, c, hc, h2⟩ := h
  refine ⟨fun x hx => h1 _ (hL hx), c, hc, fun ψ l hψ hψ' ⟨R, hR⟩ => ?_⟩
  refine h2 (fun s => φ (ψ s)) (fun s => φ (l s)) (hφ.comp hψ) (fun s => ⟨hL (hψ' s).1, ?_⟩)
    ⟨R, fun σ s hs => congrArg φ (hR σ s hs)⟩
  have h3 : HasDerivAt (fun s => φ (ψ s)) (fderiv ℝ φ (ψ s) (deriv ψ s)) s :=
    (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (hψ.differentiable (by simp) s).hasDerivAt
  rw [h3.deriv]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_le_of_lipschitz ℝ hφ') _).trans ?_
  simpa using (hψ' s).2

/-- **The quotients of the signs** of slow changes are unique. -/
theorem AreSlowSigns.mul_eq_mul (h : AreSlowSigns σ₀ K A E) (h' : AreSlowSigns σ₀ K A E')
    (hK : Convex ℝ K) {x y : V} (hx : x ∈ K) (hy : y ∈ K) : E x * E y = E' x * E' y := by
  obtain ⟨-, c, hc, h1⟩ := h
  obtain ⟨-, c', hc', h2⟩ := h'
  obtain ⟨B, hB, hB'⟩ := exists_deriv_smoothTransition_le
  obtain ⟨m, hm⟩ : ∃ m, m = min c c' / (B * (‖y - x‖ + 1)) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ by positivity
  let ψ (s : ℝ) : V := x + Real.smoothTransition (m * s) • (y - x)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
  have h3 (s : ℝ) : ψ s ∈ K := hK.add_smul_sub_mem hx hy
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h4 (s : ℝ) : ‖deriv ψ s‖ ≤ min c c' := by
    have h5 : HasDerivAt ψ ((deriv Real.smoothTransition (m * s) * m) • (y - x)) s := by
      refine (HasDerivAt.smul_const ?_ (y - x)).const_add x
      refine ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (m * s)).hasDerivAt.comp s ?_
      simpa using (hasDerivAt_id s).const_mul m
    rw [h5.deriv, norm_smul, norm_mul, Real.norm_of_nonneg (deriv_smoothTransition_nonneg _),
      Real.norm_of_nonneg hm0.le]
    calc _ ≤ B * m * (‖y - x‖ + 1) := by
          gcongr
          · exact hB' _
          · simp
      _ = min c c' := by
          rw [hm]
          field_simp
  have h5 : ∃ R : ℝ, ∀ (σ : ℤˣ) (s : ℝ), R ≤ σ * s → ψ s = if σ = 1 then y else x := by
    refine ⟨m⁻¹, fun σ s hs => ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have h6 : 1 ≤ m * s := by
        rw [← inv_le_iff_one_le_mul₀' hm0]
        simpa using hs
      simp [ψ, Real.smoothTransition.one_of_one_le h6]
    · have h6 : m * s ≤ 0 := by
        have h7 : m⁻¹ ≤ -s := by simpa using hs
        have h8 := inv_pos.2 hm0
        exact mul_nonpos_of_nonneg_of_nonpos hm0.le (by linarith)
      simp [ψ, Real.smoothTransition.zero_of_nonpos h6]
  have h6 := (h1 ψ _ hψ (fun s => ⟨h3 s, (h4 s).trans (min_le_left _ _)⟩) h5).2.symm.trans
    (h2 ψ _ hψ (fun s => ⟨h3 s, (h4 s).trans (min_le_right _ _)⟩) h5).2
  simpa [mul_comm] using h6

end Slow

variable {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)

include hA

/-- For small `x > 0` the loops `A - x`, and those of the complex linear part, are nondegenerate. -/
theorem eventually_isNondegeneratePotential_sub :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - x • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => complexPart (A t) - x • .id ℝ ℂ := by
  obtain ⟨δ, hδ, h1⟩ := exists_nondegenerate_sub hA.contDiff hA.periodic hA.inner_apply
  have h2 := isSymmetricLoop_complexPart hA
  obtain ⟨δ', hδ', h3⟩ := exists_nondegenerate_sub h2.contDiff h2.periodic h2.inner_apply
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hδ')] with r hr x hx
  have h4 := (abs_of_pos hx.1).trans_le (hx.2.trans hr.2.le)
  exact ⟨h1 x hx.1.ne' (h4.trans (min_le_left _ _)), h3 x hx.1.ne' (h4.trans (min_le_right _ _))⟩

/-- The signs of slow changes from a loop `A` to the loops `A - x`. -/
theorem AreLoopSigns.exists_areSlowSigns_sub (hσ : AreLoopSigns σ₀ dg) {δ : ℝ}
    (hA0 : IsNondegeneratePotential A)
    (hδ : ∀ x ∈ Ioc 0 δ, IsNondegeneratePotential fun t => A t - x • .id ℝ ℂ) :
    ∃ E, AreSlowSigns σ₀ (Icc 0 δ) (fun x t => A t - x • .id ℝ ℂ) E := by
  refine hσ.exists_areSlowSigns isCompact_Icc (convex_Icc 0 δ) (((hA.contDiff.continuous.comp
    continuous_snd).sub (by fun_prop)).continuousOn) fun x hx => ⟨isSymmetricLoop_sub_smul hA x, ?_⟩
  obtain h1 | rfl := hx.1.lt_or_eq
  · exact hδ x ⟨h1, hx.2⟩
  · convert hA0 using 1
    exact funext fun t => (congrArg (A t - ·) (zero_smul ℝ _)).trans (sub_zero _)

end FarFloer.Taubes

/-
Integrals of four-forms with a cubic transition form between two open sets.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicClosed
import Canon.Lemmas.Gauge.CheegerChernSimons.PeriodLattice
import Canon.Lemmas.Geometry.Manifold.InteriorSmoothing
import Canon.Lemmas.Manifold.DeRhamPeriods.TwoPrimitives
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf

/-!
# Four-forms with a cubic transition form

Two open sets cover a manifold, `g` maps their intersection to `SL(n, ℂ)`, and a function `l` is
zero off the second set and one off the first.  The integral of the four-form
`d (Φ(l) trace (g⁻¹ dg)³)`, extended by zero, is `Φ(1) - Φ(0)` times a period of
`trace (g⁻¹ dg)³`, hence times a multiple of `24π²`.

## Main results

* `Gauge.exists_int_chainIntegral_eq`: the integrals over chains.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real Topology
open Manifold.DeRhamPeriods Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **A four-form with a cubic transition form.**  Let the open sets `O` and `O'` cover the
manifold, `g` map their intersection `U` to `SL(n, ℂ)`, and `l` be a function which is zero near the
points off `O'` and one near the points off `O`.  A four-form which is `d (Φ(l) trace (g⁻¹ dg)³)` on
`U` and zero off `U` has the integral `24π² k (Φ(1) - Φ(0))`, for an integer `k`, over a smooth
chain with boundary in a subset of `O` near which `l` is zero. -/
theorem exists_int_chainIntegral_eq {O O' U : Opens M} (hcov : (O : Set M) ∪ O' = univ)
    (hU : O ⊓ O' = U) (g : GaugeTransformation I U (specialLinearMker n))
    {S : Set M} (hS : S ⊆ O) {c : Manifold.SmoothSimplex I M 4 →₀ ℤ}
    (hcS : SingularSubdivision.sbdry M 3 (Manifold.toSChain 4 c) ∈ chainsIn S 3)
    {l : M → ℝ} (hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ l) (hl0 : ∀ x ∉ O', ∀ᶠ y in 𝓝 x, l y = 0)
    (hl1 : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, l y = 1) (hlS : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, l y = 0)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {η : (x : M) → TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ} (hη : Manifold.IsSmoothForm I η)
    (hηd : Manifold.extDeriv I η = 0)
    (h : ∀ x : U, Manifold.pullback I I (Subtype.val : U → M) η x =
      Manifold.extDeriv I (fun y : U => Φ (l y) • realCubicForm Complex.reCLM g y) x)
    (h0 : ∀ x ∉ U, η x = 0) :
    ∃ k : ℤ, Manifold.chainIntegral I η c = k * ((Φ 1 - Φ 0) * (24 * π ^ 2)) := by
  classical
  have hmem : ∀ x, x ∈ O → x ∈ O' → x ∈ U := fun x h1 h2 => hU ▸ ⟨h1, h2⟩
  set τ := realCubicForm Complex.reCLM g
  have hτs : Manifold.IsSmoothForm I τ := isSmoothForm_realCubicForm _ g
  have hτd : Manifold.extDeriv I τ = 0 := extDeriv_realCubicForm _ g
  -- the cubic form, extended by zero
  let F : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
    if hx : x ∈ U then (show E [⋀^Fin 3]→L[ℝ] ℝ from τ ⟨x, hx⟩) else 0
  have hFτ : Manifold.pullback I I (Subtype.val : U → M) F = τ := funext fun x => by
    rw [Manifold.pullback_subtypeVal_apply]
    exact dif_pos x.2
  have hF : F ∈ smoothFormsOn (unrestricted (I := I) (M := M)) U 3 := fun x hx => by
    have heq := Manifold.formInChartB_pullback_subtypeVal_eventuallyEq (I := I) U F ⟨x, hx⟩
    rw [hFτ] at heq
    exact ⟨(hτs.contDiffWithinAt ⟨x, hx⟩).congr_of_eventuallyEq heq.symm
      (heq.symm.self_of_nhdsWithin (mem_range_self _)), trivial⟩
  -- the primitives
  let B : ℝ → (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ := fun a x => (Φ (l x) - Φ a) • F x
  have hBU : ∀ a, B a ∈ smoothFormsOn (unrestricted (I := I) (M := M)) U 3 := fun a =>
    fun_smul_mem_smoothFormsOn ((hΦ.sub contDiff_const).contMDiff.comp hl) hF
  have hB0 : ∀ a x, (∀ᶠ y in 𝓝 x, l y = a) → ∀ᶠ y in 𝓝 x, B a y = 0 := fun a x hx =>
    hx.mono fun y hy => by simp only [B, hy, sub_self, zero_smul]
  have hBd : ∀ a, ∀ x ∈ U, Manifold.extDeriv I (B a) x = η x := fun a x hx => by
    have hp : Manifold.pullback I I (Subtype.val : U → M) (B a) +
        Φ a • τ = fun y : U => Φ (l y) • τ y := funext fun y => by
      rw [Pi.add_apply, Pi.smul_apply, show Manifold.pullback I I (Subtype.val : U → M) (B a) y =
        (Φ (l y) - Φ a) • Manifold.pullback I I (Subtype.val : U → M) F y from rfl, hFτ, ← add_smul,
        sub_add_cancel]
    have hs : Manifold.IsSmoothForm I (Manifold.pullback I I (Subtype.val : U → M) (B a)) :=
      Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y =>
        Manifold.contDiffWithinAt_formInChart_pullback
          (Eventually.of_forall fun z => contMDiff_subtype_val z) (hBU a y y.2).1
    have h1 := h ⟨x, hx⟩
    rw [← hp, Manifold.extDeriv_add hs (hτs.const_smul _), Manifold.extDeriv_smul, hτd, smul_zero,
      add_zero, Manifold.extDeriv_pullback_apply
        (Eventually.of_forall fun z => contMDiff_subtype_val z)
        (differentiableWithinAt_of_mem (hBU a) hx), Manifold.pullback_subtypeVal_apply,
      Manifold.pullback_subtypeVal_apply] at h1
    exact h1.symm
  have hBs : ∀ a (V : Opens M), (∀ x ∈ V, x ∉ U → ∀ᶠ y in 𝓝 x, l y = a) →
      B a ∈ smoothFormsOn (unrestricted (I := I) (M := M)) V 3 ∧
        ∀ x ∈ V, Manifold.extDeriv I (B a) x = η x := fun a V hV => by
    refine ⟨mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_, fun x hx => ?_⟩ <;>
      by_cases hxU : x ∈ U
    · exact ⟨B a, (hBU a x hxU).1, trivial, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨0, Manifold.isSmoothForm_zero.contDiffWithinAt x, trivial, hB0 a x (hV x hx hxU)⟩
    · exact hBd a x hxU
    · rw [h0 x hxU, Manifold.extDeriv_congr_of_eventuallyEq (η' := 0) (hB0 a x (hV x hx hxU)),
        extDeriv_zero_apply]
  obtain ⟨hβ, hdβ⟩ := hBs 0 O fun x hx hxU => hl0 x fun hx' => hxU (hmem x hx hx')
  obtain ⟨hβ', hdβ'⟩ := hBs 1 O' fun x hx hxU => hl1 x fun hx' => hxU (hmem x hx' hx)
  obtain ⟨z, hzs, hzO, hz, hint⟩ := exists_cycle_schainIntegral_eq (I := I) O.isOpen O'.isOpen hcov
    hS (Manifold.toSChain_mem c) hcS
  have h1 := hint η (B 0) (B 1) hη hηd hβ hβ' hdβ hdβ'
    (fun x hx => (hB0 0 x (hlS x hx)).self_of_nhds) fun x hx => by
      rw [← hdβ x (hS hx), Manifold.extDeriv_congr_of_eventuallyEq (η' := 0) (hB0 0 x (hlS x hx)),
        extDeriv_zero_apply]
  obtain ⟨d, rfl⟩ := Manifold.exists_toSChain_eq hzs
  obtain ⟨d₀, hd₀, hd₀b⟩ := Manifold.exists_pushChain_subtypeVal_eq (W := U) (c := d)
    fun σ hσ t => by
      obtain ⟨h2, h3⟩ := hzO (Manifold.mem_support_toSChain hσ) (mem_range_self t)
      exact hmem _ h2 h3
  obtain ⟨k, hk⟩ := exists_cubicPeriod_eq g (hd₀b (Manifold.toSChain_injective (by
    rw [← Manifold.sbdry_toSChain, hz, map_zero])))
  refine ⟨k, ?_⟩
  have h2 : Manifold.chainIntegral I F d = k * (24 * π ^ 2) := by
    rw [← hd₀, Manifold.chainIntegral_pushChain, hFτ]
    exact (congrArg Complex.re hk).trans (by norm_cast)
  rw [← Manifold.DeRhamPeriods.schainIntegral_toSChain, h1, schainIntegral_congr hzO
    (θ := (Φ 1 - Φ 0) • F) fun y _ => ?_, schainIntegral_smul, schainIntegral_toSChain, h2]
  · ring
  · rw [Pi.sub_apply, Pi.smul_apply, ← sub_smul]
    congr 1
    ring

end Gauge

end

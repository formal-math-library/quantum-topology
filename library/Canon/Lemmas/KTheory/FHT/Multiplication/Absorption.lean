/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SquareIntegrable.Intervals
import Canon.Lemmas.KTheory.TwoSided
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Square integrable functions absorb a torsor

Let an action of `G` lift exactly to two-sided maps between copies of a unitary group glued over a
cover of `X`.  Then the torsor has an equivariant section with values in measurable families
indexed by sequences in `G × [0,1]`: at the sequence that starts with `(h, t)` the point `x` is
the translate by `h` of `h⁻¹ x`, and `t` chooses a member that contains the latter.

## Main results

* `KTheory.exists_absorbing_section`.
-/

open Set Filter MeasureTheory
open scoped Topology unitInterval

noncomputable section

namespace KTheory

variable {G X H κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
  [NormalSpace X] [FirstCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] [Fintype κ]

/-- **The equivariant section in measurable families.** -/
theorem exists_absorbing_section (ν : Measure G) [IsProbabilityMeasure ν] {A : κ → Set X}
    (hA : ∀ a, IsOpen (A a)) (hAcov : ∀ x, ∃ a, x ∈ A a)
    {Γ : κ → κ → X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H)}
    (hid : ∀ a, ∀ x ∈ A a, ∀ N, Γ a a x N = N)
    {Ψ : κ → κ → G × X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H)}
    (hΨ : ∀ a b, IsTwoSidedOn (Ψ a b) {z | z.2 ∈ A a ∧ z.1 • z.2 ∈ A b})
    (hΨΓ : ∀ a a' b b' g x, x ∈ A a → x ∈ A a' → g • x ∈ A b → g • x ∈ A b' →
      ∀ N, Γ b b' (g • x) (Ψ a b (g, x) N) = Ψ a' b' (g, x) (Γ a a' x N))
    (hΨc : ∀ a b d g h x, x ∈ A a → h • x ∈ A b → g • h • x ∈ A d →
      ∀ N, Ψ b d (g, h • x) (Ψ a b (h, x) N) = Ψ a d (g * h, x) N) :
    ∃ (V : κ → X → (ℕ → G × I) → unitary (H →L[ℂ] H))
      (hV : ∀ a x, IsMeasurableFamily (V a x)),
      (∀ a, IsStrongOn (fun x => (multiplier (hV a x) :
        unitary (Lp H 2 (Measure.infinitePi fun _ : ℕ => ν.prod volume) →L[ℂ]
          Lp H 2 (Measure.infinitePi fun _ : ℕ => ν.prod volume)))) (A a)) ∧
      (∀ a b x, x ∈ A a → x ∈ A b → ∀ ω, V b x ω = Γ a b x (V a x ω)) ∧
      ∀ a b g x, x ∈ A a → g • x ∈ A b → ∀ ω : ℕ → G × I,
        V b (g • x) (fun n => (g * (ω n).1, (ω n).2)) = Ψ a b (g, x) (V a x ω) := by
  classical
  let _ : MeasurableSpace κ := ⊤
  obtain ⟨c, hcm, hcA, T, hTm, hTx, hTc⟩ := exists_intervalIndex hA hAcov
  let d : X → (ℕ → G × I) → κ := fun x ω => c ((ω 0).1⁻¹ • x, (ω 0).2)
  let V : κ → X → (ℕ → G × I) → unitary (H →L[ℂ] H) := fun a x ω =>
    if x ∈ A a then Ψ (d x ω) a ((ω 0).1, (ω 0).1⁻¹ • x) 1 else 1
  have hinv : Continuous fun ω : ℕ → G × I => (ω 0).1⁻¹ :=
    (continuous_fst.comp (continuous_apply (A := fun _ : ℕ => G × I) 0)).inv
  have hd : ∀ x : X, Continuous fun ω : ℕ → G × I => ((ω 0).1⁻¹ • x, (ω 0).2) := fun x =>
    (hinv.smul continuous_const).prodMk
      (continuous_snd.comp (continuous_apply (A := fun _ : ℕ => G × I) 0))
  have hmem : ∀ a x ω, x ∈ A a → ((ω : ℕ → G × I) 0).1⁻¹ • x ∈ A (d x ω) ∧
      (ω 0).1 • (ω 0).1⁻¹ • x ∈ A a := fun a x ω hx =>
    ⟨hcA ((ω 0).1⁻¹ • x, (ω 0).2), by rwa [smul_inv_smul]⟩
  have hV : ∀ a x, IsMeasurableFamily (V a x) := fun a x => by
    by_cases hx : x ∈ A a
    · simp only [V, if_pos hx]
      refine isMeasurableFamily_piecewise (c := d x)
        (S := fun e => {ω | (ω 0).1⁻¹ • x ∈ A e})
        (F := fun e ω => Ψ e a ((ω 0).1, (ω 0).1⁻¹ • x) 1) ?_ (fun ω => (hmem a x ω hx).1)
        fun e => ?_
      · exact hcm.comp (((hd x).fst.measurable).prodMk (hd x).snd.measurable)
      · exact ((hΨ e a).comp_param (g := fun ω : ℕ → G × I => ((ω 0).1, (ω 0).1⁻¹ • x))
          ((continuous_fst.comp (continuous_apply 0)).prodMk (hd x).fst).continuousOn
          fun ω hω => ⟨hω, by simpa using hx⟩).apply (isStrongOn_const 1 _)
    · simp only [V, if_neg hx]
      exact isMeasurableFamily_const 1
  refine ⟨V, hV, fun a => isStrongOn_multiplier (hV a) fun x₀ hx₀ => ?_,
    fun a b x ha hb ω => ?_, fun a b g x ha hb ω => ?_⟩
  · have hgood : ∀ᵐ w ∂ν.prod (volume : Measure I), (w.1⁻¹ • x₀, w.2) ∈ T := by
      refine (Measure.ae_prod_iff_ae_ae ?_).2 (Eventually.of_forall fun w => hTx (w⁻¹ • x₀))
      exact hTm.preimage (((continuous_inv.smul continuous_const).measurable.comp
        measurable_fst).prodMk measurable_snd)
    filter_upwards [(measurePreserving_eval_infinitePi
      (fun _ : ℕ => ν.prod (volume : Measure I)) 0).quasiMeasurePreserving.ae hgood] with ω hω v
    have hev : ∀ᶠ x in 𝓝 x₀, d x ω = d x₀ ω :=
      (((continuous_const_smul (ω 0).1⁻¹).tendsto x₀).eventually (hTc _ hω))
    have hs := ((hΨ (d x₀ ω) a).comp_param (g := fun x => ((ω 0).1, (ω 0).1⁻¹ • x))
      (r := A a ∩ (fun x => (ω 0).1⁻¹ • x) ⁻¹' A (d x₀ ω))
      (continuous_const.prodMk (continuous_const_smul _)).continuousOn
      fun x hx => ⟨hx.2, by simpa using hx.1⟩).apply (isStrongOn_const 1 _)
    have hN : A a ∩ (fun x => (ω 0).1⁻¹ • x) ⁻¹' A (d x₀ ω) ∈ 𝓝 x₀ :=
      ((hA a).inter ((hA _).preimage (continuous_const_smul _))).mem_nhds
        ⟨hx₀, (hmem a x₀ ω hx₀).1⟩
    refine (((hs v).continuousAt hN).congr ?_).continuousWithinAt
    filter_upwards [hev, (hA a).mem_nhds hx₀] with x hx hxa
    simp [V, hx, if_pos hxa]
  · simp only [V, if_pos ha, if_pos hb]
    have h := hΨΓ (d x ω) (d x ω) a b (ω 0).1 ((ω 0).1⁻¹ • x) (hmem a x ω ha).1 (hmem a x ω ha).1
      (hmem a x ω ha).2 (hmem b x ω hb).2 1
    rw [smul_inv_smul, hid _ _ (hmem a x ω ha).1] at h
    exact h.symm
  · simp only [V, d, if_pos ha, if_pos hb]
    have hy : (g * (ω 0).1)⁻¹ • g • x = (ω 0).1⁻¹ • x := by
      rw [smul_smul]
      congr 1
      group
    rw [hy]
    have h := hΨc (d x ω) a b g (ω 0).1 ((ω 0).1⁻¹ • x) (hmem a x ω ha).1 (hmem a x ω ha).2
      (by rwa [smul_inv_smul]) 1
    rw [smul_inv_smul] at h
    exact h.symm

end KTheory

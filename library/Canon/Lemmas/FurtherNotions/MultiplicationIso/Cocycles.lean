/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Average

/-!
# Continuous circle valued cocycles of compact simply connected groups

A continuous cocycle of a compact, simply connected group with values in the functions from a
simply connected space to the circle is a coboundary, in degree one, and so is a continuous
cocycle in degree four with constant coefficients; if the latter is invariant under conjugation,
its primitive can be chosen invariant.  Both lift to real cocycles, which are averaged.

## Main results

* `FurtherNotions.MultiplicationIso.exists_primitive_action`: degree one on a space with an action.
* `FurtherNotions.MultiplicationIso.exists_invariant_primitive`: degree four.
-/

open MeasureTheory Set AngleCocycle

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

/-- **Degree one on a space with an action.** -/
theorem exists_primitive_action {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    {s : G → Z → UnitAddCircle} (hs : Continuous fun q : G × Z => s q.1 q.2)
    (h : ∀ g h z, s (g * h) z = s g (h • z) + s h z) :
    ∃ f : Z → UnitAddCircle, Continuous f ∧ ∀ g z, s g z = f z - f (g • z) := by
  borelize G
  have := SimplyConnectedSpace.prod (X := G) (Y := Z)
  have := SimplyConnectedSpace.prod (X := G) (Y := G × Z)
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  have hs₁ : ∀ z, s 1 z = 0 := fun z => by simpa using h 1 1 z
  obtain ⟨R, hR, hR₀, hRs⟩ := UnitAddCircle.exists_continuous_lift hs ((1 : G), z₀) 0
    (by simp [hs₁])
  have hRq : ∀ {A : Type} [TopologicalSpace A] {a : A → G} {b : A → Z}, Continuous a →
      Continuous b → Continuous fun x => R (a x, b x) := fun ha hb => hR.comp (ha.prodMk hb)
  have hδ : ∀ g h z, R (g * h, z) - R (g, h • z) - R (h, z) = 0 := by
    intro g₁ h₁ z₁
    have h0 := eq_of_coe_eq_zero
      (r := fun q : G × G × Z => R (q.1 * q.2.1, q.2.2) - R (q.1, q.2.1 • q.2.2) - R (q.2.1, q.2.2))
      (((hRq (by fun_prop) (by fun_prop)).sub (hRq (by fun_prop) (by fun_prop))).sub
        (hRq (by fun_prop) (by fun_prop)))
      (fun q => by simp [hRs, h]) (g₁, h₁, z₁) (1, 1, z₀)
    rw [h0]
    simp [hR₀]
  have hright := isMulRightInvariant_haarMeasure (G := G)
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hμ : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hi : ∀ f : G → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun z => ((∫ w, R (w, z) ∂μ : ℝ) : UnitAddCircle), (AddCircle.continuous_mk' 1).comp
    (continuous_average (r := fun w z => R (w, z)) (hRq continuous_snd continuous_fst)),
    fun g z => ?_⟩
  have i₁ : Integrable (fun w => R (w * g, z)) μ := hi _ (hRq (by fun_prop) (by fun_prop))
  have i₂ : Integrable (fun w => R (w, g • z)) μ := hi _ (hRq (by fun_prop) (by fun_prop))
  have i₃ : Integrable (fun w => R (w * g, z) - R (w, g • z)) μ := i₁.sub i₂
  have he : ∫ w, (R (w * g, z) - R (w, g • z) - R (g, z)) ∂μ = 0 := by simp [hδ]
  rw [integral_sub i₃ (integrable_const _), integral_sub i₁ i₂, integral_const,
    probReal_univ, one_smul, integral_mul_right_eq_self (fun w => R (w, z)) g] at he
  rw [← AddCircle.coe_sub, ← hRs (g, z)]
  congr 1
  linarith

/-- **Degree four, invariant under conjugation.** -/
theorem exists_invariant_primitive {d : G → G → G → G → UnitAddCircle}
    (hd : Continuous fun q : G × G × G × G => d q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hδ : ∀ a b x y z, d a b x y + d a b (x * y) z + d (a * b) x y z =
      d b x y z + d a (b * x) y z + d a b x (y * z))
    (hinv : ∀ g a b x y, d (g * a * g⁻¹) (g * b * g⁻¹) (g * x * g⁻¹) (g * y * g⁻¹) = d a b x y) :
    ∃ e : G → G → G → UnitAddCircle, Continuous (fun q : G × G × G => e q.1 q.2.1 q.2.2) ∧
      (∀ a b x y, d a b x y = e b x y - e (a * b) x y + e a (b * x) y - e a b (x * y) + e a b x) ∧
      ∀ g a b x, e (g * a * g⁻¹) (g * b * g⁻¹) (g * x * g⁻¹) = e a b x := by
  borelize G
  have := SimplyConnectedSpace.prod (X := G) (Y := G)
  have := SimplyConnectedSpace.prod (X := G) (Y := G × G)
  have := SimplyConnectedSpace.prod (X := G) (Y := G × G × G)
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (d 1 1 1 1)
  obtain ⟨R, hR, -, hRd⟩ :=
    UnitAddCircle.exists_continuous_lift hd ((1 : G), (1 : G), (1 : G), (1 : G)) r₀ hr₀
  let r : G → G → G → G → ℝ := fun a b x y => R (a, b, x, y)
  have hr : ∀ {A : Type} [TopologicalSpace A] {a b x y : A → G}, Continuous a → Continuous b →
      Continuous x → Continuous y → Continuous fun t => r (a t) (b t) (x t) (y t) :=
    fun ha hb hx hy => hR.comp (ha.prodMk (hb.prodMk (hx.prodMk hy)))
  have hrδ : ∀ a b x y z, r a b x y + r a b (x * y) z + r (a * b) x y z -
      (r b x y z + r a (b * x) y z + r a b x (y * z)) = 0 := by
    intro a b x y z
    have h0 := eq_of_coe_eq_zero
      (r := fun q : G × G × G × G × G =>
        r q.1 q.2.1 q.2.2.1 q.2.2.2.1 + r q.1 q.2.1 (q.2.2.1 * q.2.2.2.1) q.2.2.2.2 +
          r (q.1 * q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2 -
        (r q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 + r q.1 (q.2.1 * q.2.2.1) q.2.2.2.1 q.2.2.2.2 +
          r q.1 q.2.1 q.2.2.1 (q.2.2.2.1 * q.2.2.2.2)))
      ((((hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).add
        (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))).add
        (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))).sub
        (((hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).add
        (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))).add
        (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))
      (fun q => by simp [r, hRd, hδ]) (a, b, x, y, z) (1, 1, 1, 1, 1)
    rw [h0]
    simp
  have hrinv : ∀ g a b x y,
      r (g * a * g⁻¹) (g * b * g⁻¹) (g * x * g⁻¹) (g * y * g⁻¹) = r a b x y := by
    intro g a b x y
    have h0 := eq_of_coe_eq_zero
      (r := fun q : G × G × G × G × G =>
        r (q.1 * q.2.1 * q.1⁻¹) (q.1 * q.2.2.1 * q.1⁻¹) (q.1 * q.2.2.2.1 * q.1⁻¹)
          (q.1 * q.2.2.2.2 * q.1⁻¹) - r q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      ((hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).sub
        (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (fun q => by simp [r, hRd, hinv]) (g, a, b, x, y) (1, a, b, x, y)
    simpa [sub_eq_zero] using h0
  have hright := isMulRightInvariant_haarMeasure (G := G)
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hμ : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hi : ∀ f : G → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun a b x => ((∫ w, r w a b x ∂μ : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp (continuous_average
      (r := fun w (q : G × G × G) => r w q.1 q.2.1 q.2.2)
      (hr continuous_snd (by fun_prop) (by fun_prop) (by fun_prop))), fun a b x y => ?_,
    fun g a b x => ?_⟩
  · have i₁ : Integrable (fun w => r w a b x) μ :=
      hi _ (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    have i₂ : Integrable (fun w => r w a (b * x) y) μ :=
      hi _ (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    have i₃ : Integrable (fun w => r (w * a) b x y) μ :=
      hi _ (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    have i₄ : Integrable (fun w => r w (a * b) x y) μ :=
      hi _ (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    have i₅ : Integrable (fun w => r w a b (x * y)) μ :=
      hi _ (hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    have i₁₂ : Integrable (fun w => r w a b x + r w a (b * x) y) μ := i₁.add i₂
    have i₁₂₃ : Integrable (fun w => r w a b x + r w a (b * x) y + r (w * a) b x y) μ := i₁₂.add i₃
    have i₆ : Integrable (fun w => r a b x y + r w (a * b) x y) μ := (integrable_const _).add i₄
    have i₇ : Integrable (fun w => r a b x y + r w (a * b) x y + r w a b (x * y)) μ := i₆.add i₅
    have he : ∫ w, (r w a b x + r w a (b * x) y + r (w * a) b x y -
        (r a b x y + r w (a * b) x y + r w a b (x * y))) ∂μ = 0 := by simp [hrδ]
    rw [integral_sub i₁₂₃ i₇, integral_add i₁₂ i₃, integral_add i₁ i₂, integral_add i₆ i₅,
      integral_add (integrable_const _) i₄, integral_const, probReal_univ, one_smul,
      integral_mul_right_eq_self (fun w => r w b x y) a] at he
    rw [← hRd (a, b, x, y)]
    simp only [← AddCircle.coe_sub, ← AddCircle.coe_add]
    congr 1
    change r a b x y = _
    linarith
  · refine congrArg (fun t : ℝ => (t : UnitAddCircle)) ?_
    rw [← integral_mul_left_eq_self (fun w => r w (g * a * g⁻¹) (g * b * g⁻¹) (g * x * g⁻¹)) g,
      ← integral_mul_right_eq_self
        (fun w => r (g * w) (g * a * g⁻¹) (g * b * g⁻¹) (g * x * g⁻¹)) g⁻¹]
    simp only [← mul_assoc, hrinv]

end FurtherNotions.MultiplicationIso

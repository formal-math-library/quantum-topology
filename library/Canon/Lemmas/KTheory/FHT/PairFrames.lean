/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FrameSection

/-!
# Products of two sections of frames near the unit

The product of two frames near the unit, read from the base frame, is an equivariant section over
the products of pairs of points.  So a multiplicative structure carries the product of two maps of
twistings out of constant ones to one out of their product, and this is joined to the map that
the section itself gives at the logarithm of the product.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_frame_act_act`: products of moved frames.
* `KTheory.ConjugationTwisting.IsFrameSection.exists_pairSection`: the section of the products.
-/

open Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- Moving two frames by `u` and `v` moves their product by `(1 ⊗ v) (u ⊗ 1)`, for all frames. -/
theorem exists_frame_act_act (μ : Pairing τ₁ τ₂ τ f) (p₀ : P₁) (q₀ : P₂)
    (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂)) :
    ∃ w : unitary (H →L[ℂ] H), ∀ p q,
      μ.frame (τ₁.act p u) (τ₂.act q v) = τ.act (μ.frame p q) w := by
  obtain ⟨a, ha, -⟩ := μ.frame_act_left p₀ q₀ u
  obtain ⟨b, hb, -⟩ := μ.frame_act_right p₀ q₀ v
  refine ⟨b * a, fun p q => ?_⟩
  obtain ⟨a', ha', h₁⟩ := μ.frame_act_left p (τ₂.act q v) u
  obtain ⟨b', hb', h₂⟩ := μ.frame_act_right p q v
  obtain rfl : a' = a := Subtype.ext (ha'.trans ha.symm)
  obtain rfl : b' = b := Subtype.ext (hb'.trans hb.symm)
  rw [h₁, h₂, τ.act_mul]

end CompactOperatorBundle.Pairing

namespace ConjugationTwisting

open CompactOperatorBundle

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {r : ℝ} {p : P}
  {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

/-- **The products of frames near the unit, read from the base frame**: a frame `μ (s a, s b) u₀⁻¹`
over `exp a * exp b`, where `μ (p, p) = p u₀`; it has the equivariance of `s`. -/
theorem IsFrameSection.exists_pairSection (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (μ : MultiplicationIso τ) :
    ∃ σ : lieSubmodule G × lieSubmodule G → P,
      ContinuousOn σ (ball 0 r ×ˢ ball 0 r) ∧ σ (0, 0) = p ∧
      (∀ a b, ‖a‖ < r → ‖b‖ < r →
        τ.proj (σ (a, b)) = Conjugation.mk (expGroup a * expGroup b)) ∧
      (∀ (g : G) a b, ‖a‖ < r → ‖b‖ < r →
        g • σ (a, b) = τ.act (σ (adjointLinear g a, adjointLinear g b)) (π g)) ∧
      ∀ (u v w : unitary (H →L[ℂ] H)), μ.frame (τ.act p u) (τ.act p v) = τ.act p w → ∀ a b,
        μ.frame (τ.act (s a) u) (τ.act (s b) v) = τ.act (σ (a, b)) w := by
  have hp := hs.proj_base hr
  have hpp : τ.proj p = τ.proj (μ.frame p p) := by
    rw [μ.proj_frame, hp]
    exact congrArg Conjugation.mk (one_mul (1 : G)).symm
  obtain ⟨u₀, hu₀⟩ := τ.exists_act_eq p (μ.frame p p) hpp
  -- moving products of frames in two ways differs by scalars
  have key : ∀ (u v w w' : unitary (H →L[ℂ] H)),
      (∀ q q', μ.frame (τ.act q u) (τ.act q' v) = τ.act (μ.frame q q') w') →
      μ.frame (τ.act p u) (τ.act p v) = τ.act p w → ∀ q : P,
        τ.act q (star u₀ * w) = τ.act q w' := by
    intro u v w w' hw' hw q
    rw [hw' p p, ← hu₀, τ.act_mul] at hw
    obtain ⟨z, hz⟩ := (τ.act_eq_act_iff p _ _).1 hw.symm
    refine (τ.act_eq_act_iff q _ _).2 ⟨z, ?_⟩
    rw [Submonoid.coe_mul, hz, Submonoid.coe_mul, mul_smul_comm, ← mul_assoc,
      Unitary.coe_star, Unitary.star_mul_self_of_mem u₀.2, one_mul]
  refine ⟨fun x => τ.act (μ.frame (s x.1) (s x.2)) (star u₀), ?_, ?_, fun a b ha hb => ?_,
    fun g a b ha hb => ?_, fun u v w hw a b => ?_⟩
  · exact ((τ.continuous_act.comp (continuous_id.prodMk (continuous_const (y := star u₀)))).comp
      μ.continuous_frame).comp_continuousOn ((hs.continuousOn.comp continuous_fst.continuousOn
        fun x hx => hx.1).prodMk (hs.continuousOn.comp continuous_snd.continuousOn
          fun x hx => hx.2))
  · simp only [hs.map_zero, ← hu₀, τ.act_mul, Unitary.mul_star_self, τ.act_one]
  · rw [τ.proj_act, μ.proj_frame, hs.proj_eq a ha, hs.proj_eq b hb]
    rfl
  · obtain ⟨w', hw'⟩ := μ.exists_frame_act_act p p (π g) (π g)
    have hg : μ.frame (τ.act p (π g)) (τ.act p (π g)) = τ.act p (π g * u₀) := by
      rw [← hs.smul_base, μ.frame_smul, ← hu₀, τ.smul_act, hs.smul_base, τ.act_mul]
    rw [τ.smul_act, ← μ.frame_smul, hs.smul_eq g a ha, hs.smul_eq g b hb, hw', τ.act_mul,
      τ.act_mul, ← τ.act_mul, ← key _ _ _ w' hw' hg, τ.act_mul]
    rw [mul_assoc, mul_assoc, Unitary.mul_star_self, mul_one]
  · obtain ⟨w', hw'⟩ := μ.exists_frame_act_act p p u v
    rw [hw', ← key u v w w' hw' hw, τ.act_mul]

end ConjugationTwisting

end KTheory

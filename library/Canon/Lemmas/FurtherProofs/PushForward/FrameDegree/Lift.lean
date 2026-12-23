/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.Topology.AngleCocycle.Basic

/-!
# Unitary operators between two families of frames

Two continuous families of frames of a twisting over the same points differ by unitary operators
that are unique up to phases.  Over a compact space the phases between local choices form a
cocycle in degree one, and a primitive of this cocycle gives a global choice.

## Main results

* `KTheory.CompactOperatorBundle.exists_phaseCocycle`: the cocycle.
* `KTheory.exists_isStrongOn_univ`: the global choice from a primitive.
* `KTheory.CompactOperatorBundle.exists_unitaryLift`: it exists when line bundles are trivial.
-/

noncomputable section

open AngleCocycle Set Topology

namespace KTheory

/-- **Local families of operators with phases that have a primitive** give a global family. -/
theorem exists_isStrongOn_univ {H W ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace W] {U : ι → Set W} (hU : ∀ a, IsOpen (U a))
    (hcov : ∀ x, ∃ a, x ∈ U a) {u : ι → W → unitary (H →L[ℂ] H)}
    (hu : ∀ a, IsStrongOn (u a) (U a)) {f : ι → W → UnitAddCircle}
    (hf : ∀ a, ContinuousOn (f a) (U a))
    (h : ∀ a b, ∀ x ∈ U a ∩ U b, u b x = phase (f b x - f a x) * u a x) :
    ∃ θ : W → unitary (H →L[ℂ] H), IsStrongOn θ univ ∧
      ∀ a, ∀ x ∈ U a, θ x = phase (-f a x) * u a x := by
  choose a ha using hcov
  have hθ : ∀ b, ∀ x ∈ U b, phase (-f (a x) x) * u (a x) x = phase (-f b x) * u b x :=
    fun b x hx => by
      rw [h (a x) b x ⟨ha x, hx⟩, ← mul_assoc, ← phase_add]
      congr 2
      abel
  refine ⟨fun x => phase (-f (a x) x) * u (a x) x, fun v x _ => ?_, hθ⟩
  have hc := ((hu (a x)).phase_mul (hf (a x)).neg).congr (hθ (a x))
  exact ((hc v).continuousAt ((hU _).mem_nhds (ha x))).continuousWithinAt

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {W : Type} [TopologicalSpace W] [CompactSpace W] {f g : W → P}

/-- **The phases between local choices** of the operators between two families of frames. -/
theorem exists_phaseCocycle (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, τ.proj (f x) = τ.proj (g x)) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set W) (u : ι → W → unitary (H →L[ℂ] H))
      (z : ι → ι → W → UnitAddCircle), (∀ a, IsOpen (U a)) ∧ (∀ x, ∃ a, x ∈ U a) ∧
      (∀ a, IsStrongOn (u a) (U a)) ∧ (∀ a, ∀ x ∈ U a, τ.act (g x) (u a x) = f x) ∧
      IsCocycle₁ U z ∧ ∀ a b, ∀ x ∈ U a ∩ U b, u b x = phase (z a b x) * u a x := by
  choose O hO hxO _ u hu huf using fun x : W =>
    τ.exists_act_lift_near isOpen_univ hf.continuousOn hg.continuousOn (fun y _ => h y)
      (mem_univ x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  have hz : ∀ (a b : t) (x : W), ∃ θ, x ∈ O a ∩ O b → u b x = phase θ * u a x := fun a b x => by
    by_cases hx : x ∈ O a ∩ O b
    · exact (τ.exists_phase_of_act_eq ((huf b x hx.2).trans (huf a x hx.1).symm)).imp
        fun θ hθ _ => hθ
    · exact ⟨0, fun h => absurd h hx⟩
  choose z hz using hz
  refine ⟨t, inferInstance, fun a => O a, fun a => u a, z, fun a => hO a, fun x => ?_,
    fun a => hu a, fun a => huf a, ⟨fun a b => continuousOn_phase ((hu b).mono inter_subset_right)
      ((hu a).mono inter_subset_left) (hz a b), fun a b d x hx => ?_⟩, hz⟩
  · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨⟨a, ha⟩, hx⟩
  · have e := hz a d x ⟨hx.1.1, hx.2⟩
    rw [hz b d x ⟨hx.1.2, hx.2⟩, hz a b x hx.1, ← mul_assoc, ← phase_add] at e
    rw [add_comm]
    exact phase_mul_inj e

/-- **Two families of frames over a space with trivial line bundles** differ by a strongly
continuous family of unitary operators. -/
theorem exists_unitaryLift (hW : HasTrivialLineBundles W) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, τ.proj (f x) = τ.proj (g x)) :
    ∃ θ : W → unitary (H →L[ℂ] H), IsStrongOn θ univ ∧ ∀ x, τ.act (g x) (θ x) = f x := by
  obtain ⟨ι, _, U, u, z, hU, hcov, hu, huf, hz, hzu⟩ := τ.exists_phaseCocycle hf hg h
  obtain ⟨φ, hφ, hφz⟩ := hW ι U hU hcov z hz
  obtain ⟨θ, hθ, hθu⟩ := exists_isStrongOn_univ hU hcov hu hφ fun a b x hx => by
    rw [← hφz a b x hx]
    exact hzu a b x hx
  refine ⟨θ, hθ, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hcov x
  rw [hθu a x ha, τ.act_phase_mul, huf a x ha]

end CompactOperatorBundle

end KTheory

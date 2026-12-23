/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.Comparison

/-!
# Continuous families of frames and of elements of a bundle of algebras

## Main results

* `KTheory.CompactOperatorBundle.continuous_total_iff`: continuous families of elements.
* `KTheory.CompactOperatorBundle.continuous_frame_of_element`: continuous families of frames.
-/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology Set

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- A family in the total space over a continuous family of frames is continuous exactly if its
values at the frames are. -/
theorem continuous_total_iff {Y : Type*} [TopologicalSpace Y] {z : Y → τ.AlgebraTotal} {s : Y → P}
    (hs : Continuous s) (h : ∀ y, τ.proj (s y) = (z y).1) :
    Continuous z ↔ Continuous fun y => (z y).2.1 (s y) := by
  constructor
  · refine fun hz => continuous_iff_continuousAt.2 fun y₀ => ?_
    obtain ⟨U, hU, hx, σ, hσ, hσ'⟩ := τ.exists_section (z y₀).1
    have hV : IsOpen {y | (z y).1 ∈ U} := hU.preimage ((continuous_total_proj τ).comp hz)
    refine ContinuousOn.continuousAt ?_ (hV.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have hz' : Continuous fun y : {y | (z y).1 ∈ U} => z y.1 := hz.comp continuous_subtype_val
    refine (continuous_element_apply (τ := τ)
      (hσ.comp_continuous ((continuous_total_proj τ).comp hz') fun y => y.2)
      (hs.comp continuous_subtype_val)
      ((continuousOn_apply_section hU hσ hσ').comp_continuous hz' fun y => y.2)
      fun y => (hσ' _ y.2).trans (h y.1).symm).congr fun y => ?_
    exact congrArg (fun w : τ.AlgebraTotal => w.2.1 (s y.1)) (element_apply (hσ' _ y.2))
  · refine fun hz => ((isQuotientMap_element τ).continuous.comp (hs.prodMk hz)).congr fun y => ?_
    exact element_apply (h y)

/-- **A family of frames is continuous** if it lies over a continuous family of points and the
elements with given values at the frames are continuous, for a set of values with dense span. -/
theorem continuous_frame_of_element {Y : Type*} [TopologicalSpace Y] {r : Y → P}
    (hr : Continuous fun y => τ.proj (r y)) {S : Set (compactOperators H)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (h : ∀ T ∈ S, Continuous fun y => τ.element (r y) T) : Continuous r := by
  rw [τ.isEmbedding_element.continuous_iff, continuous_pi_iff]
  intro T
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨U, hU, hx, σ, hσ, hσ'⟩ := τ.exists_section (τ.proj (r y₀))
  have hV : IsOpen {y | τ.proj (r y) ∈ U} := hU.preimage hr
  refine ContinuousOn.continuousAt ?_ (hV.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  let W := {y | τ.proj (r y) ∈ U}
  let s : W → P := fun y => σ (τ.proj (r y.1))
  have hs : Continuous s := hσ.comp_continuous (hr.comp continuous_subtype_val) fun y => y.2
  have hp : ∀ y : W, τ.proj (s y) = τ.proj (r y.1) := fun y => hσ' _ y.2
  refine (continuous_total_iff hs hp).2 ?_
  -- the values are conjugates by unitary operators
  choose u hu using fun y : W => τ.exists_act_eq (s y) (r y.1) (hp y)
  have hval : ∀ (K : compactOperators H) (y : W), ((τ.element (r y.1) K).2.1 (s y) : H →L[ℂ] H) =
      (u y : H →L[ℂ] H) * K * star (u y : H →L[ℂ] H) := fun K y => by
    have h₁ : τ.element (r y.1) K = τ.element (s y)
        ⟨(u y : H →L[ℂ] H) * K * star (u y : H →L[ℂ] H),
          (K.2.clm_comp (u y : H →L[ℂ] H)).comp_clm (star (u y : H →L[ℂ] H))⟩ := by
      rw [← hu y]
      exact element_act _ rfl
    rw [h₁, element_apply_self]
  let M : Submodule ℂ (compactOperators H) :=
    { carrier := {K | Continuous fun y : W => (u y : H →L[ℂ] H) * K * star (u y : H →L[ℂ] H)}
      add_mem' := fun {K K'} h h' => (h.add h').congr fun y => by
        rw [Pi.add_apply, ← add_mul, ← mul_add]
        rfl
      zero_mem' := by
        refine (continuous_const (y := (0 : H →L[ℂ] H))).congr fun y => ?_
        change 0 = _ * (0 : H →L[ℂ] H) * _
        rw [mul_zero, zero_mul]
      smul_mem' := fun c K h => (h.const_smul c).congr fun y => by
        rw [Pi.smul_apply, ← smul_mul_assoc, ← mul_smul_comm]
        rfl }
  have hM : IsClosed (M : Set (compactOperators H)) := by
    refine isClosed_of_closure_subset fun K hK => ?_
    refine continuous_of_uniform_approx_of_continuous fun v hv => ?_
    obtain ⟨ε, hε, hεv⟩ := Metric.mem_uniformity_dist.1 hv
    obtain ⟨K', hK', hKK⟩ := Metric.mem_closure_iff.1 hK ε hε
    refine ⟨_, hK', fun y => hεv ?_⟩
    rw [dist_eq_norm, ← sub_mul, ← mul_sub, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
    exact (dist_eq_norm (K : H →L[ℂ] H) K').symm.trans_lt hKK
  have hSM : S ⊆ M := fun K hK => (continuous_subtype_val.comp ((continuous_total_iff hs hp).1
    ((h K hK).comp continuous_subtype_val))).congr (hval K)
  have hT : T ∈ M := Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hSM) hM
    (hS.ge Submodule.mem_top)
  exact Topology.IsInducing.subtypeVal.continuous_iff.2
    (Continuous.congr hT fun y => (hval T y).symm)

end KTheory.CompactOperatorBundle

end

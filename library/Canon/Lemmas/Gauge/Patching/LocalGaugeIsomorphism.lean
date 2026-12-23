/-
Bundle maps from local gauges with prescribed transition functions.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Lemmas.Gauge.Patching.ComplementExtension
import Canon.Lemmas.Gauge.Patching.LocalGauges

/-!
# Bundle maps from local gauges

Local gauges of a bundle `P` over the members of part of the cover of a bundle `P'`, with the
transition functions of `P'`, give a map from `P'` to `P` over the set they cover.  A map over the
complement of finitely many points is an isomorphism of bundles there.  In Uhlenbeck's compactness
theorem these give the isomorphisms under which the subsequence converges.

## Main results

* `Gauge.MatrixBundle.exists_isCocycleMap_of_localGauges`: the map given by local gauges.
* `Gauge.MatrixBundle.exists_isomorphismOn`: a map of cocycles is an isomorphism of bundles.
-/

open Set
open scoped Manifold ContDiff Topology Ring

noncomputable section

namespace Gauge.MatrixBundle

universe w w'

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] {G : Submonoid 𝔸} {P : MatrixBundle.{w} 𝓘(ℝ, E) M G}
  {P' : MatrixBundle.{w'} 𝓘(ℝ, E) M G}

/-- Local gauges `τ k` of `P` over the members `e k` of the cover of `P'` whose transition
functions are those of `P'` give a map from `P'` to `P` over the open set `W` covered by them,
equal to `(τ k)⁻¹` in the member `e k`. -/
theorem exists_isCocycleMap_of_localGauges (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) {κ : Type*}
    (e : κ → P'.ι) {W : Set M} (hW : IsOpen W) (hcov : W ⊆ ⋃ k, P'.baseSet (e k))
    (τ : κ → P.ι → M → 𝔸) (hτ : ∀ k, P.IsLocalGauge (W ∩ P'.baseSet (e k)) (τ k))
    (htrans : ∀ k l, ∀ x ∈ W ∩ (P'.baseSet (e k) ∩ P'.baseSet (e l)),
      P.gaugeTransition (τ k) (τ l) x = P'.transition (e k) (e l) x) :
    ∃ f : P.ι → P'.ι → M → 𝔸,
      GaugePatching.IsCocycleMap (E := E) G P.baseSet P.transition P'.baseSet P'.transition W f ∧
      ∀ i k, ∀ x ∈ W ∩ P.baseSet i ∩ P'.baseSet (e k), f i (e k) x = (τ k i x)⁻¹ʳ := by
  classical
  let f : P.ι → P'.ι → M → 𝔸 := fun i j x =>
    if h : ∃ k, x ∈ P'.baseSet (e k) then
      (τ h.choose i x)⁻¹ʳ * P'.transition (e h.choose) j x else 1
  have key : ∀ i j k, ∀ x ∈ W ∩ P.baseSet i ∩ P'.baseSet (e k), x ∈ P'.baseSet j →
      f i j x = (τ k i x)⁻¹ʳ * P'.transition (e k) j x := by
    intro i j k x ⟨⟨hxW, hi⟩, hk⟩ hj
    have hex : ∃ k, x ∈ P'.baseSet (e k) := ⟨k, hk⟩
    simp only [f, dif_pos hex]
    generalize hl : hex.choose = l
    have hxl : x ∈ P'.baseSet (e l) := hl ▸ hex.choose_spec
    have hul := (hG _ ((hτ l).mem i x ⟨⟨hxW, hxl⟩, hi⟩)).1
    have huk := (hG _ ((hτ k).mem i x ⟨⟨hxW, hk⟩, hi⟩)).1
    have h1 := htrans l k x ⟨hxW, hxl, hk⟩
    rw [gaugeTransition_eq hG (hτ l) (hτ k) ⟨⟨hxW, hxl⟩, hxW, hk⟩ hi] at h1
    rw [← P'.transition_mul (e l) (e k) j x ⟨⟨hxl, hk⟩, hj⟩, ← h1, ← mul_assoc, ← mul_assoc,
      Ring.inverse_mul_cancel _ hul, one_mul]
  refine ⟨f, ⟨fun i j => ?_, fun i j x hx => ?_, fun i i' j x hx => ?_, fun i j j' x hx => ?_⟩,
    fun i k x hx => ?_⟩
  · intro x ⟨⟨hxW, hi⟩, hj⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hxW)
    have hO : IsOpen (W ∩ P.baseSet i ∩ P'.baseSet (e k) ∩ P'.baseSet j) :=
      ((hW.inter (P.isOpen_baseSet i)).inter (P'.isOpen_baseSet _)).inter (P'.isOpen_baseSet j)
    have hxO : x ∈ W ∩ P.baseSet i ∩ P'.baseSet (e k) ∩ P'.baseSet j := ⟨⟨⟨hxW, hi⟩, hk⟩, hj⟩
    refine ((ContMDiffWithinAt.contMDiffAt ?_ (hO.mem_nhds hxO)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) fun y hy =>
        key i j k y hy.1 hy.2)).contMDiffWithinAt
    exact GaugePatching.contMDiffWithinAt_mul (GaugePatching.contMDiffWithinAt_inverse
      (((hτ k).contMDiffOn i x ⟨⟨hxW, hk⟩, hi⟩).mono fun y hy => ⟨⟨hy.1.1.1, hy.1.2⟩, hy.1.1.2⟩)
      (hG _ ((hτ k).mem i x ⟨⟨hxW, hk⟩, hi⟩)).1)
      ((P'.contMDiffOn_transition (e k) j x ⟨hk, hj⟩).mono fun y hy => ⟨hy.1.2, hy.2⟩)
  · obtain ⟨⟨hxW, hi⟩, hj⟩ := hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hxW)
    rw [key i j k x ⟨⟨hxW, hi⟩, hk⟩ hj]
    exact G.mul_mem (hG _ ((hτ k).mem i x ⟨⟨hxW, hk⟩, hi⟩)).2
      (P'.transition_mem _ _ x ⟨hk, hj⟩)
  · obtain ⟨⟨hxW, hi, hi'⟩, hj⟩ := hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hxW)
    rw [key i j k x ⟨⟨hxW, hi⟩, hk⟩ hj, key i' j k x ⟨⟨hxW, hi'⟩, hk⟩ hj, ← mul_assoc]
    congr 1
    have hu := (hG _ ((hτ k).mem i x ⟨⟨hxW, hk⟩, hi⟩)).1
    have hu' := (hG _ ((hτ k).mem i' x ⟨⟨hxW, hk⟩, hi'⟩)).1
    refine hu'.mul_right_cancel ?_
    rw [Ring.inverse_mul_cancel_right _ _ hu', ← (hτ k).mul_eq i i' x ⟨⟨hxW, hk⟩, hi, hi'⟩,
      ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  · obtain ⟨⟨hxW, hi⟩, hj, hj'⟩ := hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hxW)
    rw [key i j k x ⟨⟨hxW, hi⟩, hk⟩ hj, key i j' k x ⟨⟨hxW, hi⟩, hk⟩ hj', mul_assoc,
      P'.transition_mul (e k) j j' x ⟨⟨hk, hj⟩, hj'⟩]
  · rw [key i (e k) k x hx hx.2, P'.transition_self _ x hx.2, mul_one]

omit [CompleteSpace 𝔸] in
/-- A map of the cocycles of `P'` and `P` over a set is an isomorphism of bundles there. -/
theorem exists_isomorphismOn (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) {V : Set M}
    {f : P.ι → P'.ι → M → 𝔸}
    (hf : GaugePatching.IsCocycleMap (E := E) G P.baseSet P.transition P'.baseSet P'.transition
      V f) :
    ∃ Φ : IsomorphismOn P' P V, Φ.toFun = f := by
  refine ⟨⟨f, fun i a => (hf.contMDiffOn i a).mono fun x hx => ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩,
    fun i a x hx => hf.mem i a x ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩,
    fun i a x hx => (hG _ (hf.mem i a x ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩)).1,
    fun i a x hx => (hG _ (hf.mem i a x ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩)).2,
    fun i j a b x hx => ?_⟩, rfl⟩
  obtain ⟨⟨⟨hi, hj⟩, ha, hb⟩, hV⟩ := hx
  rw [← hf.right j a b x ⟨⟨hV, hj⟩, ha, hb⟩, ← hf.left j i a x ⟨⟨hV, hj, hi⟩, ha⟩]

end Gauge.MatrixBundle

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Average
import Canon.RepresentationTheory.Compact.GroupAlgebra
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Convolution along a compact group

A compact group `G` acts continuously on a Banach algebra `A`.  The continuous functions from `G`
to `A` have the convolution product `(f * h)(t) = ∫ f(s) α_s(h(s⁻¹ t)) ds` for the invariant
probability measure, and for an algebra with an involution the involution
`f*(t) = α_t(f(t⁻¹)*)`.

## Main definitions

* `FurtherNotions.CrossedProduct.integral`: the integral of continuous functions over the group.
* `FurtherNotions.CrossedProduct.convolve`: the convolution product.
* `FurtherNotions.CrossedProduct.involution`: the involution.
-/

open MeasureTheory KTheory KTheory.AlgAction

noncomputable section

namespace FurtherNotions.CrossedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

instance : (probHaar G).IsHaarMeasure :=
  inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure

instance : (probHaar G).IsMulRightInvariant :=
  ContinuousMap.isMulRightInvariant_of_isHaarMeasure _

instance : (probHaar G).IsInvInvariant :=
  ContinuousMap.isInvInvariant_of_isHaarMeasure _

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- A continuous function on the group is integrable. -/
theorem integrable_of_continuous {f : G → E} (hf : Continuous f) : Integrable f (probHaar G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral of continuous functions over the group, as a continuous linear map. -/
def integral : C(G, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ s, f s ∂probHaar G
      map_add' := fun f h => integral_add (integrable_of_continuous f.continuous)
        (integrable_of_continuous h.continuous)
      map_smul' := fun c f => integral_smul c f } 1 fun f => by
    rw [one_mul]
    exact (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans
      (by simp)

/-- The value of the integral. -/
theorem integral_apply (f : C(G, E)) : integral f = ∫ s, f s ∂probHaar G := rfl

/-- An integral over the group depends continuously on a parameter. -/
theorem continuous_integral_left {X : Type*} [TopologicalSpace X] {F : X × G → E}
    (hF : Continuous F) : Continuous fun x => ∫ s, F (x, s) ∂probHaar G :=
  integral.continuous.comp (ContinuousMap.curry ⟨F, hF⟩).continuous

end Integral

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] (α : AlgAction G A)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The action is continuous along continuous functions. -/
theorem continuous_toFun_comp {X : Type*} [TopologicalSpace X] {a : X → G} {b : X → A}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => α.toFun (a x) (b x) :=
  α.continuous.comp (ha.prodMk hb)

/-- The **convolution** `(f * h)(t) = ∫ f(s) α_s(h(s⁻¹ t)) ds` of two continuous functions from a
compact group to a Banach algebra on which it acts, for the invariant probability measure. -/
def convolve (f h : C(G, A)) : C(G, A) where
  toFun t := ∫ s, f s * α.toFun s (h (s⁻¹ * t)) ∂probHaar G
  continuous_toFun := by
    refine continuous_integral_left (F := fun q : G × G => f q.2 * α.toFun q.2 (h (q.2⁻¹ * q.1))) ?_
    exact (f.continuous.comp continuous_snd).mul (continuous_toFun_comp α continuous_snd
      (h.continuous.comp (continuous_snd.inv.mul continuous_fst)))

/-- The values of a convolution. -/
theorem convolve_apply (f h : C(G, A)) (t : G) :
    convolve α f h t = ∫ s, f s * α.toFun s (h (s⁻¹ * t)) ∂probHaar G := rfl

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The **involution** `f*(t) = α_t(f(t⁻¹)*)` on the continuous functions from a compact group to
a Banach algebra with an involution on which it acts. -/
def involution [StarRing A] [NormedStarGroup A] (f : C(G, A)) : C(G, A) where
  toFun t := α.toFun t (star (f t⁻¹))
  continuous_toFun := continuous_toFun_comp α continuous_id
    (f.continuous.comp continuous_inv).star

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The values of the involution. -/
theorem involution_apply [StarRing A] [NormedStarGroup A] (f : C(G, A)) (t : G) :
    involution α f t = α.toFun t (star (f t⁻¹)) := rfl

end FurtherNotions.CrossedProduct

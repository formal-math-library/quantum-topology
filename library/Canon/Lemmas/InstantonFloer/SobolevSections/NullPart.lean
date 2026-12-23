/-
Operators on the sections over a part of the cylinder of measure zero.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Parts of measure zero

Over a part of the cylinder of measure zero there is one section, zero, so each operator is a
bijection.  The line over one point of the sphere is such a part.

## Main results

* `SingularInstanton.ae_toQuaternion_ne`: the line over a point has measure zero.
* `SingularInstanton.SobolevData.bijOn_of_ae_notMem`: operators over a part of measure zero.
-/

open scoped Quaternion
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton

/-- The line over one point of the 3-sphere has measure zero. -/
theorem ae_toQuaternion_ne (x : ℍ[ℝ]) : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ≠ x := by
  have hm : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 = x} :=
    (isClosed_eq (continuous_toQuaternion.comp continuous_snd) continuous_const).measurableSet
  have hs : MeasurableSet {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion y = x} :=
    (isClosed_eq (continuous_toQuaternion.comp continuous_subtype_val)
      continuous_const).measurableSet
  have h0 : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
      {y | toQuaternion (y : EuclideanSpace ℝ (Fin 4)) = x} = 0 := by
    rw [Measure.toSphere_apply' _ hs, mul_eq_zero]
    right
    obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin 4), ∀ z : EuclideanSpace ℝ (Fin 4),
        toQuaternion z = x → z = y := by
      by_cases h : ∃ y : EuclideanSpace ℝ (Fin 4), toQuaternion y = x
      · obtain ⟨y, hy⟩ := h
        have key : ∀ f : ℍ[ℝ] → ℝ, ∀ z, toQuaternion z = x → f (toQuaternion z) =
            f (toQuaternion y) := fun f z hz => by rw [hz, hy]
        refine ⟨y, fun z hz => PiLp.ext fun i => ?_⟩
        fin_cases i
        exacts [key (·.re) z hz, key (·.imI) z hz, key (·.imJ) z hz, key (·.imK) z hz]
      · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ h⟩
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume (Submodule.span ℝ {y})
      fun h => ?_)
    · rintro _ ⟨r, -, _, ⟨z, hz, rfl⟩, rfl⟩
      rw [hy z hz]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
    · have h1 := finrank_span_le_card (R := ℝ) ({y} : Set (EuclideanSpace ℝ (Fin 4)))
      rw [h] at h1
      simp at h1
  rw [ae_iff]
  simp only [not_not]
  rw [cylinderMeasure, Measure.measure_prod_null hm]
  refine Eventually.of_forall fun t => ?_
  show Measure.map _ _ _ = 0
  rw [Measure.map_apply measurable_subtype_coe (measurable_prodMk_left (x := t) hm)]
  exact h0

namespace SobolevData

variable {S : SobolevData}

/-- **Parts of measure zero.**  Over such a part each operator is a bijection. -/
theorem bijOn_of_ae_notMem (hN : S.IsQuadratic S.norm) (hV : S.IsQuadratic S.valueNorm)
    (hS : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ S.slice p.1) {D : PairPath → PairPath}
    (hD : D 0 = 0) (ε : ℝ) : Set.BijOn (S.extend D ε) (S.domain D ε) (S.values ε) := by
  have h0 : ∀ {N}, ∀ u ∈ S.squareIntegrable N ε, u = 0 := fun u hu => by
    refine AEEqFun.ext ?_
    filter_upwards [hu.1, hS, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
      (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p h1 h2 h3
    rw [h1.2.2 h2, h3]
    rfl
  have hd : S.domain D ε = {0} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨0, isImage_zero_of_map_zero hN hV hD ε⟩, fun u ⟨_, hu, _⟩ => h0 u hu⟩
  have hv : S.values ε = {0} := Set.eq_singleton_iff_unique_mem.2 ⟨hV.zero_mem ε, h0⟩
  rw [hd, hv]
  simp [Set.BijOn, Set.MapsTo, Set.SurjOn, extend_zero hN hV hD]

end SobolevData

end SingularInstanton

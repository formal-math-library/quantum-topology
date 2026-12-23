/-
The derivative of a perturbation along a line of connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GaugeDirection

/-!
# Derivatives of perturbations along lines

The derivative of a perturbation at a connection is given with an error of the second order.  So at
almost every point it is the derivative of the perturbation along a line of connections.

## Main result

* `FurtherProofs.PropertyP.Perturbation.ae_hasDerivAt_line`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Asymptotics

noncomputable section

namespace FurtherProofs.PropertyP.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  (P : Perturbation (I := I) e q) {A a : Fin 4 → M → ℍ[ℝ]}

/-- The majorant of a form is finite at almost every point. -/
theorem ae_majorant_ne_top (ha : ∀ i, Continuous (a i)) :
    ∀ᵐ x ∂frameVolume e, P.majorant.toFun (formSize a) x ≠ ⊤ := by
  have h1 : ∀ n, ∀ᵐ x ∂frameVolume e, x ∈ compactCovering M n →
      P.majorant.toFun (formSize a) x ≠ ⊤ := fun n => by
    obtain ⟨L, hL, hLn⟩ := P.exists_isCompact (isCompact_compactCovering M n)
    choose C hC using fun i => hL.exists_bound_of_continuousOn (ha i).continuousOn
    have hc : Continuous (formSize a) := continuous_finsetSum _ fun i _ => (ha i).enorm
    have hm : Measurable (L.indicator (formSize a)) := hc.measurable.indicator hL.measurableSet
    have hb : ∀ x, L.indicator (formSize a) x ≤ (∑ i, (C i).toNNReal : ℝ≥0) := fun x => by
      refine indicator_apply_le' (fun hx => ?_) fun _ => zero_le
      rw [ENNReal.ofNNReal_finsetSum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC i x hx)
    filter_upwards [P.majorant.ae_ne_top hm hb] with x hx hxn
    rwa [hLn _ (L.indicator (formSize a)) (fun y hy => (indicator_of_mem hy _).symm) hxn]
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering M).superset (mem_univ x))
  exact hx n hn

/-- **The derivative of a perturbation along a line.** -/
theorem ae_hasDerivAt_line (hA : IsConnection I q A) (ha : IsConnection I q a) (i : Fin 3) :
    ∀ᵐ x ∂frameVolume e,
      HasDerivAt (fun t : ℝ => P.toFun (A + t • a) i x) (P.deriv A a i x) 0 := by
  filter_upwards [P.ae_majorant_ne_top fun i => (ha i).1.continuous] with x hx
  have hc : Continuous (formSize a) := continuous_finsetSum _ fun i _ => (ha i).1.continuous.enorm
  set K := P.majorant.toFun (formSize a) x
  have h1 : ∀ t : ℝ, ‖P.toFun (A + t • a) i x - P.toFun A i x - t • P.deriv A a i x‖ ≤
      K.toReal ^ 2 * ‖t ^ 2‖ := fun t => by
    have h2 := P.formSize_sub_le (a := t • a) x hA fun j =>
      ⟨(t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (ha j).1, fun y => by
        simp [(ha j).2.1 y], (ha j).2.2.smul (w := fun _ => t) fun _ _ => rfl⟩
    rw [P.deriv_smul t hA ha, funext (formSize_smul t a),
      show P.majorant.toFun (fun y => ‖t‖ₑ * formSize a y) x = ‖t‖ₑ * K from
        congrFun (P.majorant.smul ‖t‖₊ hc.measurable) x] at h2
    have h3 := (Finset.single_le_sum (f := fun i => ‖(P.toFun (A + t • a) - P.toFun A -
      t • P.deriv A a) i x‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans h2
    have h4 := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.mul_ne_top enorm_ne_top hx)) h3
    rw [toReal_enorm, ENNReal.toReal_pow, ENNReal.toReal_mul, toReal_enorm] at h4
    refine h4.trans_eq ?_
    rw [norm_pow]
    ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, zero_smul, add_zero]
  exact (IsBigO.of_bound _ (.of_forall h1)).trans_isLittleO (isLittleO_pow_id one_lt_two)

end FurtherProofs.PropertyP.Perturbation

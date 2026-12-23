/-
The glued vertices are symmetric in `q` and `1/q`.
-/
import Canon.Lemmas.TopologicalVertex.Gluing.Assembly

/-!
# The symmetry of the glued vertices under inversion of `q`

The exponential of the connected series has rational coefficients, so its value at `q = e^{iu}` is
fixed by complex conjugation, which exchanges `q` and `1/q`.

## Main results

* `FurtherTheory.invertVariable_gluingCoeff`: inversion of `q` fixes the glued vertices.
-/

noncomputable section

namespace FurtherTheory

open GromovWitten GromovWitten.ToricTriangulation TopologicalVertex

/-- Complex conjugation of the coefficients of the expansion at `q = e^{iu}` inverts `q`. -/
theorem laurentMap_conj_phaseExpansion (R : RatFunc ℚ) :
    Homfly.TorusKnot.laurentMap (starRingEnd ℂ) (phaseExpansion R) =
      phaseExpansion (invertVariable R) := by
  refine RingHom.congr_fun (TopologicalVertex.ratFunc_ringHom_ext
    (φ := (Homfly.TorusKnot.laurentMap (starRingEnd ℂ)).comp phaseExpansion)
    (ψ := phaseExpansion.comp invertVariable) ?_) R
  have hX : phaseExpansion RatFunc.X = HahnSeries.ofPowerSeries ℤ ℂ halfPhase := by
    rw [phaseExpansion, ← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]
    simp
  simp only [RingHom.comp_apply, invertVariable_X, map_inv₀, hX]
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show Homfly.TorusKnot.laurentMap (starRingEnd ℂ) (HahnSeries.ofPowerSeries ℤ ℂ halfPhase) =
      HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.rescale (-(Complex.I / 2)) (PowerSeries.exp ℂ)) from ?_]
  · rw [← map_mul, halfPhase, PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel,
      PowerSeries.rescale_zero_apply]
    simp
  · ext m
    change starRingEnd ℂ _ = _
    simp only [PowerSeries.coeff_coe]
    split
    · exact map_zero _
    · simp [halfPhase, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_ofNat,
        Complex.conj_I, neg_div]

/-- **Inversion of `q` fixes every coefficient of the glued vertices.** -/
theorem invertVariable_gluingCoeff (X : ToricTriangulation) (S : X.SourceChoice)
    (β : ℤ × ℤ →₀ ℤ) : invertVariable (X.gluingCoeff S β) = X.gluingCoeff S β := by
  by_cases hβ : β ∈ X.secondHomology
  · obtain ⟨N, -, -, h⟩ := ToricTriangulation.exists_exponentialCoeff_eq
      (X := X) fun S β => ToricTriangulation.decompositionSum_eq_couplingExpansion S β
    refine phaseExpansion.injective ?_
    rw [← laurentMap_conj_phaseExpansion, ← h S ⟨β, hβ⟩]
    ext m
    change starRingEnd ℂ (algebraMap ℚ ℂ _) = algebraMap ℚ ℂ _
    exact RingHom.congr_fun (RingHom.ext_rat ((starRingEnd ℂ).comp (algebraMap ℚ ℂ))
      (algebraMap ℚ ℂ)) _
  · have hset : {L | X.IsGluingLabelling L ∧ labellingClass S L = β} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun L hL => hβ ?_
      rw [← hL.2, labellingClass, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
      exact sum_mem fun e _ => nsmul_mem
        (X.invariantCurveMonoid_le (AddSubmonoid.subset_closure (Set.mem_range_self e))) _
    rw [gluingCoeff, hset, finsum_mem_empty, map_zero]

end FurtherTheory

end

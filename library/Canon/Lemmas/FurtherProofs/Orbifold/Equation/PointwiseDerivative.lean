/-
The derivative of a perturbation over a four-orbifold at each point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Derivatives of perturbations at points

A perturbation of the equation of anti-self-duality over an orbifold of dimension four has a
derivative at each point.  At a point it is bounded by the direction on a compact set.

## Main results

* `FurtherProofs.Orbifold.Perturbation.exists_enorm_deriv_le`: the bound.
* `FurtherProofs.Orbifold.Perturbation.hasDerivAt_line`: the derivative.
* `FurtherProofs.Orbifold.QuaternionBundle.re_deformation_apply`,
  `FurtherProofs.Orbifold.Perturbation.re_deriv_apply`: imaginary values.
-/

open scoped ENNReal NNReal Quaternion Topology
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A a : M → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] in
/-- **The linearised equation** has imaginary values. -/
theorem QuaternionBundle.re_deformation_apply (A : M → FormSpace) (ha : F.IsConnection a) (x : M)
    (i : Fin 4) : (F.deformation A a x i).re = 0 := by
  have h1 : (fun y => InstantonKnot.toForm (InstantonKnot.imaginaryPart (a y))) = a :=
    funext fun y => InstantonKnot.toForm_imaginaryPart (ha.2 y)
  have h2 (k : Fin 4) := QuaternionBundle.isParallel_toForm.deriv
    (ha.isSmooth_imaginaryPart.isDiffAt x) k
  rw [QuaternionBundle.deformation_eq, ← h1]
  simp only [LinearIsometry.coe_toLinearMap] at h2
  simp only [h2, ← InstantonKnot.toForm_imaginarySymbol]
  rw [← map_sum, PiLp.add_apply, Quaternion.re_add]
  exact (congrArg₂ (· + ·) ((∑ k, InstantonKnot.imaginarySymbol k (F.imaginaryForms.deriv k
    (fun x => InstantonKnot.imaginaryPart (a x)) x)).2 i)
      (PropertyP.formBracket_mem_imaginaryForms _ _ i)).trans (add_zero 0)

namespace Perturbation

/-- Bounds of the averages of forms near a point give bounds there. -/
private theorem exists_enorm_le (P : Perturbation F) (x : M) : ∃ L, IsCompact L ∧
    ∀ (a : M → FormSpace) (v : M → FormSpace) (c : ℝ≥0) (n : ℕ), F.forms.IsSmooth a →
      F.values.IsSmooth v → (∀ y ∈ L, ‖a y‖ₑ ≤ c) →
        (∀ y, ‖v y‖ₑ ≤ P.majorant.toFun (fun y => ‖a y‖ₑ) y ^ n) →
          ‖v x‖ₑ ≤ (P.majorant.bound * c) ^ n := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I M
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨L, hL, h⟩ := P.exists_isCompact hK
  refine ⟨L, hL, fun a v c n ha hv hc hle => ?_⟩
  set g : M → ℝ≥0∞ := L.indicator fun y => ‖a y‖ₑ
  have hg : Measurable g := ha.stronglyMeasurable.enorm.indicator hL.measurableSet
  have h1 : eLpNorm g ⊤ T.volume ≤ c := by
    rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ L
    · simpa [g, hy] using hc y hy
    · simp [g, hy]
  have h2 := (P.majorant.eLpNorm_le hg le_top).trans (mul_le_mul_right h1 _)
  rw [eLpNorm_exponent_top] at h2
  have h3 : ∀ᵐ y ∂T.volume, y ∈ interior K → ‖v y‖ₑ ≤ (P.majorant.bound * c) ^ n := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (P.majorant.toFun g) T.volume] with y hy hyK
    refine (hle y).trans (pow_le_pow_left' ?_ n)
    rw [h _ g eqOn_indicator.symm (interior_subset hyK)]
    exact hy.trans h2
  have h4 : IsClosed {y | ‖v y‖ₑ ≤ (P.majorant.bound * c) ^ n} := by
    simp only [← ofReal_norm]
    exact isClosed_le (ENNReal.continuous_ofReal.comp hv.continuous_norm) continuous_const
  have h5 := (T.volume.dense_of_ae h3).open_subset_closure_inter isOpen_interior
    (mem_interior_iff_mem_nhds.2 hx)
  exact closure_minimal (fun y hy => hy.2 hy.1) h4 h5

/-- **The derivative at a point** is bounded by the direction on a compact set. -/
theorem exists_enorm_deriv_le (P : Perturbation F) (x : M) : ∃ L, IsCompact L ∧
    ∀ (A a : M → FormSpace) (c : ℝ≥0), F.IsConnection A → F.IsConnection a →
      (∀ y ∈ L, ‖a y‖ₑ ≤ c) → ‖P.deriv A a x‖ₑ ≤ P.majorant.bound * c := by
  obtain ⟨L, hL, h⟩ := exists_enorm_le P x
  refine ⟨L, hL, fun A a c hA ha hc => ?_⟩
  simpa using h a _ c 1 ha.1 (P.isSmooth_deriv hA ha) hc fun y =>
    (P.enorm_deriv_le y hA ha).trans_eq (pow_one _).symm

/-- **The derivative of the values of a perturbation** at each point. -/
theorem hasDerivAt_line (P : Perturbation F) (hA : F.IsConnection A)
    (ha : F.IsConnection a) (x : M) :
    HasDerivAt (fun s : ℝ => P.toFun (A + s • a) x) (P.deriv A a x) 0 := by
  obtain ⟨L, hL, h⟩ := exists_enorm_le P x
  obtain ⟨c, hc⟩ := ha.1.exists_orderSize_le_of_isCompact hL 0
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound ((P.majorant.bound * c) ^ 2) (.of_forall fun s => ?_))
    |>.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  have hs := ha.const_smul s
  have h1 := h (s • a) (P.toFun (A + s • a) - P.toFun A - P.deriv A (s • a)) (‖s‖₊ * c) 2 hs.1
    (((P.isSmooth (hA.add hs)).sub (P.isSmooth hA)).sub (P.isSmooth_deriv hA hs))
    (fun y hy => (enorm_smul s (a y)).trans_le (mul_le_mul' le_rfl (hc y hy)))
    fun y => P.enorm_sub_le y hA hs
  rw [P.deriv_smul s hA ha] at h1
  have h2 : ‖P.toFun (A + s • a) x - P.toFun A x - s • P.deriv A a x‖ ≤
      (P.majorant.bound * (‖s‖ * c)) ^ 2 := by exact_mod_cast h1
  rw [zero_add, zero_smul, add_zero, norm_pow]
  exact h2.trans_eq (by ring)

/-- **The derivative of a perturbation** has imaginary values. -/
theorem re_deriv_apply (P : Perturbation F) (hA : F.IsConnection A)
    (ha : F.IsConnection a) (x : M) (i : Fin 4) : (P.deriv A a x i).re = 0 := by
  have h (p : ℍ[ℝ]) : innerSL ℝ (1 : ℍ[ℝ]) p = p.re := by simp [Quaternion.inner_def]
  have h1 := (innerSL ℝ 1 ∘L PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (P.hasDerivAt_line hA ha x)
  exact (h _).symm.trans (h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun s => (h _).trans (P.re_eq_zero x i (hA.add (ha.const_smul s))))))

end Perturbation

end FurtherProofs.Orbifold

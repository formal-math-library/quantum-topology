/-
A conical symplectic form on the resolved conifold that is not a Kähler form.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ScaledPotential
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# A form of mixed type

The product of a coordinate of the line and one of the matrix is a closed two-form that the complex
structure does not preserve.  The radial flow expands it less than the form of the cone, and on
complex lines a standard form exceeds it.  So the sum of both is symplectic and asymptotic to the
form of the cone, but no Kähler form.

## Main results

* `SkeinCount.isAsymptoticToConeForm_mixedForm`: the sum is asymptotic to the form of the cone.
* `SkeinCount.not_isKahlerForm_of_mixedForm`: it is no Kähler form.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Real Set
open FurtherProofs.OoguriVafa (fderiv_retractedMap_liouvilleFlow)
open scoped ContDiff Topology

noncomputable section

namespace SkeinCount

/-- The product of a coordinate of the line and one of the matrix. -/
def mixedForm : Coord [⋀^Fin 2]→L[ℝ] ℝ :=
  antisymmL Coord ((lineCoord 0).smulRight (matrixRe 0 0))

/-- The values of the form of mixed type. -/
theorem mixedForm_apply (v w : Coord) :
    mixedForm ![v, w] = v.1 0 * (w.2 0 0).re - w.1 0 * (v.2 0 0).re :=
  (antisymm_apply _ v w).trans (by simp [lineCoord, matrixRe])

/-- The radial flow multiplies the form of mixed type by `e ^ (s / 2)`. -/
theorem mixedForm_flow (s : ℝ) (v w : Coord) :
    mixedForm ![conifoldFlow s v, conifoldFlow s w] = exp (s / 2) * mixedForm ![v, w] := by
  simp only [mixedForm_apply, conifoldFlow]
  generalize exp (s / 2) = r
  simp
  ring

/-- The sum of a standard form and the form of mixed type is positive on complex lines. -/
theorem pos_of_mixedForm {y v : Coord} (hv : v ∈ resolvedConifoldTangent y) (h0 : v ≠ 0) :
    0 < (standardForm 2 y + mixedForm) ![v, complexStructure y v] := by
  have hn := hv.1.1
  have hv' := hv.2.1
  simp only [dotProduct, Fin.sum_univ_three] at hn hv'
  have hval : (standardForm 2 y + mixedForm) ![v, complexStructure y v] =
      1 / 2 * standardForm 2 y ![v, complexStructure y v] + (1 / 4 * (Complex.normSq (v.2 0 1) +
        Complex.normSq (v.2 1 0) + Complex.normSq (v.2 1 1)) +
      (1 / 2 * (v.2 0 0).re - (y.1 1 * v.1 2 - y.1 2 * v.1 1)) ^ 2 +
      (1 / 2 * (v.2 0 0).im - v.1 0) ^ 2 + (y.1 1 * v.1 1 + y.1 2 * v.1 2) ^ 2 +
      y.1 0 ^ 2 * (v.1 1 ^ 2 + v.1 2 ^ 2)) := by
    simp [standardForm, mixedForm_apply, coneForm_apply, areaForm_apply, complexStructure,
      cross_apply, Fin.sum_univ_two, Complex.normSq_apply]
    linear_combination (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 - (v.1 1 ^ 2 + v.1 2 ^ 2)) * hn -
        (y.1 0 * v.1 0 + y.1 1 * v.1 1 + y.1 2 * v.1 2) * hv'
  rw [hval]
  have hs i j := Complex.normSq_nonneg (v.2 i j)
  have := hs 0 1
  have := hs 1 0
  have := hs 1 1
  have := ((standardForm_isKahlerForm 2 two_pos).2 y hv.1).2.2 v hv h0
  positivity

/-- The form of mixed type on the cotangent bundle of the sphere. -/
def pulledMixedForm (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ :=
  antisymmL _ (((lineCoord 0).comp (fderiv ℝ retractedMap b)).smulRight
    ((matrixRe 0 0).comp (fderiv ℝ retractedMap b)))

/-- It is the pullback of the form of mixed type. -/
theorem pulledMixedForm_eq (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    pulledMixedForm b = pullbackTwoForm retractedMap (fun _ => mixedForm) b := by
  refine twoForm_ext fun u v => ?_
  rw [pullbackTwoForm_apply, mixedForm_apply]
  exact antisymm_apply _ u v

/-- It is smooth off the zero section. -/
theorem contDiffAt_pulledMixedForm {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hb : b ∈ regularSet) : ContDiffAt ℝ ∞ pulledMixedForm b := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ retractedMap) b :=
    (contDiffAt_retractedMap b hb).fderiv_right (by simp)
  exact (antisymmL _).contDiff.contDiffAt.comp b
    ((contDiffAt_const.clm_comp hD).smulRight (contDiffAt_const.clm_comp hD))

/-- The sum of a standard form and the form of mixed type is asymptotic to the form of the cone. -/
theorem isAsymptoticToConeForm_mixedForm (c : ℝ) :
    IsAsymptoticToConeForm fun y => standardForm c y + mixedForm := by
  obtain ⟨ε, hε, h⟩ := standardForm_isAsymptotic c
  refine ⟨min ε (1 / 2), lt_min hε one_half_pos, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h k
  have hK : IsCompact {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := by
    refine ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).of_isClosed_subset ?_
      (fun a ha => ⟨by simpa using ha.1.1, by simpa using ha.2⟩)
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hreg : ∀ a ∈ cotangentSphere, ‖a.2‖ = 1 → a ∈ regularSet := fun a ha hp =>
    mem_regularSet a ha fun h => by simp [h] at hp
  obtain ⟨D, hD⟩ := hK.bddAbove_image fun a ha =>
    ((contDiffAt_pulledMixedForm (hreg a ha.1 ha.2)).iteratedFDeriv_right (m := 0) (i := k)
      (by exact_mod_cast le_top)).continuousAt.norm.continuousWithinAt
  refine ⟨|C| + |D|, fun s hs a ha hp => ?_⟩
  have hr := hreg a ha hp
  have h1 : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy (standardForm c)) =ᶠ[𝓝 a]
      linePart c := by
    filter_upwards [isOpen_regularSet.mem_nhds hr] with b hb
    rw [← linePart_liouvilleFlow c s b hb, pullbackTwoForm, pullbackTwoForm,
      conifoldDiscrepancy_standardForm c _ ((liouvilleFlow_regularSet s b).2 hb)]
  have h2 : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun y =>
      standardForm c y + mixedForm) =ᶠ[𝓝 a] linePart c + exp (s / 2) • pulledMixedForm := by
    filter_upwards [h1, isOpen_regularSet.mem_nhds hr] with b h1 hb
    refine twoForm_ext fun u v => ?_
    have h3 : exp (s / 2) * pulledMixedForm b ![u, v] =
        pulledMixedForm (liouvilleFlow s b) ![fderiv ℝ (liouvilleFlow s) b u,
          fderiv ℝ (liouvilleFlow s) b v] := by
      rw [pulledMixedForm_eq, pulledMixedForm_eq, pullbackTwoForm_apply, pullbackTwoForm_apply,
        fderiv_retractedMap_liouvilleFlow s hb, fderiv_retractedMap_liouvilleFlow s hb,
        mixedForm_flow]
    rw [Pi.add_apply, ← h1, ContinuousAlternatingMap.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, h3]
    simp only [pullbackTwoForm_apply, conifoldDiscrepancy, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, pulledMixedForm_eq]
    exact add_sub_right_comm _ _ _
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hd := (contDiffAt_pulledMixedForm hr).of_le hk
  have hd' : ContDiffAt ℝ k (exp (s / 2) • pulledMixedForm) a := hd.const_smul (exp (s / 2))
  rw [(h2.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_add_apply ((contDiffAt_linePart c a hr).of_le hk) hd',
    iteratedFDeriv_const_smul_apply hd, ← (h1.iteratedFDeriv ℝ k).eq_of_nhds]
  have h3 := hC s hs a ha hp
  have h4 := (hD (mem_image_of_mem _ ⟨ha, hp⟩)).trans (le_abs_self D)
  have h5 (r : ℝ) (hr : min ε (1 / 2) ≤ r) :
      exp ((1 - r) * s) ≤ exp ((1 - min ε (1 / 2)) * s) := by gcongr
  have h6 := h5 _ (min_le_left _ _)
  have h7 := h5 _ (min_le_right _ _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_eq_abs, abs_exp, add_mul, mul_comm (exp (s / 2))]
  refine add_le_add (h3.trans ?_) ?_
  · exact (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le).trans (by gcongr)
  · rw [show s / 2 = (1 - 1 / 2) * s by ring]
    gcongr

/-- It is closed. -/
theorem extDeriv_mixedForm {c : ℝ} (hc : 0 < c) {y : Coord} {u v w : Coord}
    (hu : u ∈ resolvedConifoldTangent y) (hv : v ∈ resolvedConifoldTangent y)
    (hw : w ∈ resolvedConifoldTangent y) :
    extDeriv (fun y => standardForm c y + mixedForm) y ![u, v, w] = 0 := by
  have h := standardForm_isKahlerForm c hc
  have h0 : extDeriv (fun _ : Coord => mixedForm) y = 0 := by
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [extDeriv_fun_add (h.1.differentiable (by simp) y) (differentiableAt_const _), h0, add_zero]
  exact (h.2 y hu.1).1 u hu v hv w hw

/-- No Kähler form agrees with it on tangent vectors, as the complex structure does not preserve
it. -/
theorem not_isKahlerForm_of_mixedForm {c : ℝ} (hc : 0 < c) {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ y, ∀ v ∈ resolvedConifoldTangent y, ∀ w ∈ resolvedConifoldTangent y,
      η y ![v, w] = (standardForm c y + mixedForm) ![v, w]) : ¬ IsKahlerForm η := fun hη => by
  have hy := north_mem 0
  have hv : ((![1, 0, 0], 0) : Coord) ∈
      resolvedConifoldTangent (![0, 0, 1], ![![0, 0], ![0, 0]]) :=
    ⟨hy, by simp, by ext i j; fin_cases j <;> simp [Matrix.mul_apply]⟩
  have hw : ((0, ![![1, 0], ![0, 0]]) : Coord) ∈
      resolvedConifoldTangent (![0, 0, 1], ![![0, 0], ![0, 0]]) :=
    vertical_mem_tangent hy (north_mem 1).2
  have h1 := (hη.2 _ hy).2.1 _ hv _ hw
  have h2 := ((standardForm_isKahlerForm c hc).2 _ hy).2.1 _ hv _ hw
  rw [h _ _ (complexStructure_mem_tangent hv) _ (complexStructure_mem_tangent hw), h _ _ hv _ hw,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply, h2, add_right_inj,
    mixedForm_apply, mixedForm_apply] at h1
  simp [complexStructure, cross_apply] at h1

end SkeinCount

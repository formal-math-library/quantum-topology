/-
Means of a function over a circle in the strip.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Continuity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Means over a circle

The integral of a submersion along the values of a disc over a circle in the strip, and that of its
product with the coordinate of the strip, are conditions on a mean.

## Main result

* `SeidelSmith.MeanCondition.exists_overCircle`: the conditions.
-/

open Set Metric MeasureTheory FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **Means over a circle** of a function, and of its product with the coordinate of the strip. -/
theorem exists_overCircle {S : Set X} (hS : IsOpen S) {f : X → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f S)
    (hs : ∀ x ∈ S, Function.Surjective (derivAt (E := Fin d → ℂ) f x)) {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hre : ∀ z ∈ sphere a R, z.re ∈ Ioo (0 : ℝ) 1) (L : ℂ × ℂ →L[ℝ] (Fin k → ℝ)) :
    ∃ h : MeanCondition d X k, h.card = 2 ∧ h.support = Complex.equivRealProdCLM '' sphere a R ∧
      (∀ u, h.IsDefinedAt u ↔ ∀ z ∈ sphere a R, u (Complex.equivRealProdCLM z) ∈ S) ∧
      ∀ u : C(closedBall (0 : ℂ) 1, X), h.IsDefinedAt (stripForm u) → h.value (stripForm u) =
        L ((2 * π * Complex.I)⁻¹ * ∮ z in C(a, R), planeForm f (stripForm u) z,
          (2 * π * Complex.I)⁻¹ * ∮ z in C(a, R), z * planeForm f (stripForm u) z) := by
  have hK : IsCompact (Complex.equivRealProdCLM '' sphere a R) :=
    (isCompact_sphere a R).image Complex.equivRealProdCLM.continuous
  have hmeas : Measurable fun θ : ℝ => Complex.equivRealProdCLM (circleMap a R θ) :=
    (Complex.equivRealProdCLM.continuous.comp (continuous_circleMap a R)).measurable
  let h : MeanCondition d X k :=
    { card := 2
      support := Complex.equivRealProdCLM '' sphere a R
      weight := (volume.restrict (Ioc 0 (2 * π))).map fun θ =>
        Complex.equivRealProdCLM (circleMap a R θ)
      source := univ ×ˢ S
      toFun := fun q => Complex.basisOneI.equivFunL (f q.2)
      coeff := fun q => L.comp (((ContinuousLinearMap.mul ℝ ℂ ((2 * π : ℂ)⁻¹ *
        (Complex.equivRealProdCLM.symm q - a))).prod (ContinuousLinearMap.mul ℝ ℂ ((2 * π : ℂ)⁻¹ *
          (Complex.equivRealProdCLM.symm q - a) * Complex.equivRealProdCLM.symm q))).comp
            (Complex.basisOneI.equivFunL.symm : (Fin 2 → ℝ) →L[ℝ] ℂ))
      isCompact_support := hK
      support_subset := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨hre z hz, mem_univ _⟩
      weight_univ_lt_top := by
        rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
        exact measure_Ioc_lt_top
      weight_compl_support := by
        rw [Measure.map_apply hmeas hK.measurableSet.compl]
        refine measure_mono_null (fun θ hθ => ?_) measure_empty
        exact hθ ⟨_, circleMap_mem_sphere a hR.le θ, rfl⟩
      isOpen_source := isOpen_univ.prod hS
      contMDiffOn_toFun := fun q hq =>
        (Complex.basisOneI.equivFunL.contDiff.contMDiff.contMDiffAt.comp q
          ((hf.contMDiffAt (hS.mem_nhds hq.2)).comp q contMDiffAt_snd)).contMDiffWithinAt
      surjective_mfderiv := fun q hq => by
        rw [show (fun x => Complex.basisOneI.equivFunL (f x)) = Complex.basisOneI.equivFunL ∘ f
          from rfl, mfderiv_comp q.2 Complex.basisOneI.equivFunL.differentiableAt.mdifferentiableAt
            ((hf.contMDiffAt (hS.mem_nhds hq.2)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
          ContinuousLinearEquiv.fderiv]
        exact Complex.basisOneI.equivFunL.surjective.comp (hs q.2 hq.2)
      continuous_coeff := continuous_clm_apply.2 fun y => by
        have h := Complex.equivRealProdCLM.symm.continuous
        exact L.continuous.comp (((continuous_const.mul (h.sub continuous_const)).mul
          continuous_const).prodMk (((continuous_const.mul (h.sub continuous_const)).mul h).mul
            continuous_const)) }
  refine ⟨h, rfl, rfl, fun u => ⟨fun hu z hz => (hu _ ⟨z, hz, rfl⟩).2, ?_⟩, fun u hu => ?_⟩
  · rintro hu _ ⟨z, hz, rfl⟩
    exact ⟨mem_univ _, hu z hz⟩
  set F := planeForm f (stripForm u) with hF
  have hcont : Continuous fun θ : ℝ => F (circleMap a R θ) := by
    refine (hf.continuousOn.comp_continuous (f := fun θ => stripForm u
      (Complex.equivRealProdCLM (circleMap a R θ))) ?_ fun θ =>
        (hu _ ⟨_, circleMap_mem_sphere a hR.le θ, rfl⟩).2)
    refine (StripDisc.continuousOn_stripForm u).comp_continuous
      (Complex.equivRealProdCLM.continuous.comp (continuous_circleMap a R)) fun θ => ?_
    exact ⟨Ioo_subset_Icc_self (hre _ (circleMap_mem_sphere a hR.le θ)), mem_univ _⟩
  have key {p : ℂ → ℂ} (hp : Continuous p) :
      IntegrableOn (fun θ : ℝ => (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
        (p (circleMap a R θ) * F (circleMap a R θ))) (Ioc 0 (2 * π)) ∧
      ∫ θ in Ioc 0 (2 * π), (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
        (p (circleMap a R θ) * F (circleMap a R θ)) =
          (2 * π * Complex.I)⁻¹ * ∮ z in C(a, R), p z * F z := by
    refine ⟨(Continuous.integrableOn_Icc ((continuous_const.mul ((continuous_circleMap a R).sub
      continuous_const)).mul ((hp.comp (continuous_circleMap a R)).mul hcont))).mono_set
        Ioc_subset_Icc_self, ?_⟩
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [deriv_circleMap, smul_eq_mul, circleMap_sub_center, mul_inv]
    field_simp
  obtain ⟨hi1, h1⟩ := key (p := fun _ => 1) continuous_const
  obtain ⟨hi2, h2⟩ := key (p := fun z => z) continuous_id
  have hint := integrable_value hu
  have hval : ∀ θ : ℝ, h.coeff (Complex.equivRealProdCLM (circleMap a R θ))
      (h.toFun (Complex.equivRealProdCLM (circleMap a R θ), stripForm u (Complex.equivRealProdCLM
        (circleMap a R θ)))) =
      L ((2 * π : ℂ)⁻¹ * (circleMap a R θ - a) * (1 * F (circleMap a R θ)),
        (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) * (circleMap a R θ * F (circleMap a R θ))) :=
    fun θ => by
      change L (_ * Complex.basisOneI.equivFunL.symm (Complex.basisOneI.equivFunL
          (F (circleMap a R θ))), _ * Complex.basisOneI.equivFunL.symm
            (Complex.basisOneI.equivFunL (F (circleMap a R θ)))) = _
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      congr 2
      · ring
      · ring
  refine (integral_map hmeas.aemeasurable hint.aestronglyMeasurable).trans ?_
  simp only [hval]
  rw [L.integral_comp_comm (hi1.prodMk hi2), integral_pair hi1 hi2, h1, h2]
  simp

end SeidelSmith.MeanCondition

/-
Integrals over the configurations of points on the flat torus of forms with constant coefficients.
-/
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Jacobi.IntegralOverConfigurations
import Canon.Lemmas.Manifold3.KKT.Universality.Region

/-!
# Constant forms on configurations of the flat torus

The flat three-torus has volume one, and the configurations in which two points coincide have
measure zero.  So a form of top degree on the configurations of `m` points whose coefficient on
the standard frames is a constant has this constant as its integral.

## Main results

* `FurtherNotions.isIntegralOverConfigurations_flatTorus_const`: the integral of a constant form.
-/

open MeasureTheory Set Module Jacobi.Diagram
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

open Manifold (FlatTorus)

/-- The model space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {κ : ℝ} {F : (Fin m → FlatTorus 3) → (Fin m × Fin 3 → R3) → ℝ}

/-- The coefficient in a product of charts of a form with a constant coefficient. -/
private theorem weightedIntegrand_flatTorus
    (hF : ∀ x, Function.Injective x → F x (fun a => EuclideanSpace.single a.2 1) = κ)
    (ρ : FlatTorus 3 → FlatTorus 3 → ℝ) {c : Fin m → FlatTorus 3} {y : Fin m → R3}
    (hy : y ∈ configurationChartDomain c) :
    weightedIntegrand (FlatTorus.orientation 3) F ρ c y =
      κ * ∏ v, ρ (c v) ((extChartAt (𝓡 3) (c v)).symm (y v)) := by
  let b : Basis (Fin (finrank ℝ R3)) ℝ R3 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hsign : ∀ q, Manifold.frameSign ((FlatTorus.orientation 3).toFun q) ⇑b = 1 := fun q => by
    refine if_pos ⟨b, rfl, ?_⟩
    exact (Basis.orientation_reindex _ _).trans rfl
  have hfr : configurationChartFrame c (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) =
      fun a => EuclideanSpace.single a.2 1 := funext fun a => by
    rw [configurationChartFrame, FlatTorus.tangentCoordChange_eq_id
      ((extChartAt (𝓡 3) (c a.1)).map_target (hy.1 a.1)) (mem_extChartAt_source _)]
    rfl
  have hb : (fun i => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) : R3))
      = ⇑b := funext fun i => by simp [b, finCongr]
  simp only [weightedIntegrand, configurationSign, hfr, hF _ hy.2, hb, hsign,
    Finset.prod_const_one, mul_one]
  exact mul_comm _ _

/-- The integral over a chart of a function of a partition of unity. -/
private def chartMass (ρ : SmoothPartitionOfUnity (FlatTorus 3) (𝓡 3) (FlatTorus 3) univ)
    (a : FlatTorus 3) : ℝ :=
  ∫ z in (extChartAt (𝓡 3) a).target, ρ a ((extChartAt (𝓡 3) a).symm z)

variable {ρ : SmoothPartitionOfUnity (FlatTorus 3) (𝓡 3) (FlatTorus 3) univ}

private theorem integrableOn_chart
    (hρ : ρ.IsSubordinate fun c => (chartAt R3 c).source) (a : FlatTorus 3) :
    IntegrableOn (fun z => ρ a ((extChartAt (𝓡 3) a).symm z)) (extChartAt (𝓡 3) a).target := by
  have hsub : tsupport (ρ a) ⊆ (extChartAt (𝓡 3) a).source := by
    rw [extChartAt_source]
    exact hρ a
  have hK : IsCompact (extChartAt (𝓡 3) a '' tsupport (ρ a)) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt a).mono hsub)
  have hc : Continuous fun z => ρ a ((extChartAt (𝓡 3) a).symm z) := by
    simp only [FlatTorus.extChartAt_symm_apply]
    exact (ρ a).contMDiff.continuous.comp FlatTorus.continuous_proj
  refine (hc.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (isOpen_extChartAt_target a).measurableSet fun z hz => ?_
  refine image_eq_zero_of_notMem_tsupport fun hm => hz.2 ⟨_, hm, ?_⟩
  exact (extChartAt (𝓡 3) a).right_inv hz.1

private theorem restrict_regionBox (c : Fin m → FlatTorus 3) :
    (volume : Measure (Fin m → R3)).restrict (regionBox c fun _ => univ) =
      Measure.pi fun v => volume.restrict (extChartAt (𝓡 3) (c v)).target := by
  rw [← Measure.restrict_pi_pi]
  congr 1
  simp [regionBox, chartPiece]

/-- The sum over the products of charts, for a constant coefficient. -/
private theorem chartIntegrals
    (hF : ∀ x, Function.Injective x → F x (fun a => EuclideanSpace.single a.2 1) = κ)
    (hρ : ρ.IsSubordinate fun c => (chartAt R3 c).source) :
    (∀ c : Fin m → FlatTorus 3, IntegrableOn (weightedIntegrand (FlatTorus.orientation 3) F
        (fun a b => ρ a b) c) (configurationChartDomain c)) ∧
      ∑ᶠ c : Fin m → FlatTorus 3, ∫ y in configurationChartDomain c,
        weightedIntegrand (FlatTorus.orientation 3) F (fun a b => ρ a b) c y =
      κ * (∑ a ∈ activeIndices ρ, chartMass ρ a) ^ m := by
  have hmeas : ∀ c : Fin m → FlatTorus 3, MeasurableSet (configurationChartDomain c) := fun c =>
    (Jacobi.ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet
  have hint : ∀ c : Fin m → FlatTorus 3, ∫ y in configurationChartDomain c,
      weightedIntegrand (FlatTorus.orientation 3) F (fun a b => ρ a b) c y =
        κ * ∏ v, chartMass ρ (c v) := fun c => by
    rw [setIntegral_congr_fun (hmeas c) fun y hy => weightedIntegrand_flatTorus hF _ hy,
      integral_const_mul, setIntegral_congr_set (configurationChartDomain_ae_eq_regionBox c),
      restrict_regionBox,
      integral_fintype_prod_eq_prod fun v z => ρ (c v) ((extChartAt (𝓡 3) (c v)).symm z)]
    rfl
  refine ⟨fun c => ?_, ?_⟩
  · refine IntegrableOn.congr_fun ?_
      (fun y hy => (weightedIntegrand_flatTorus hF _ hy).symm) (hmeas c)
    refine IntegrableOn.congr_set_ae ?_ (configurationChartDomain_ae_eq_regionBox c)
    rw [IntegrableOn, restrict_regionBox]
    exact (Integrable.fintype_prod fun v => integrableOn_chart hρ (c v)).const_mul κ
  · simp only [hint]
    rw [finsum_eq_sum_of_support_subset (s := Fintype.piFinset fun _ => activeIndices ρ) _
      fun c hc => ?_, ← Finset.mul_sum, ← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    by_contra h
    obtain ⟨v, hv⟩ : ∃ v, c v ∉ activeIndices ρ := by simpa [Fintype.mem_piFinset] using h
    refine hc (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) ?_))
    simp [chartMass, eq_zero_of_notMem_activeIndices hv]

/-- The volume form. -/
private def volumeForm : R3 [⋀^Fin 3]→L[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.mkContinuous 1 fun v => by
    have : Fact (finrank ℝ R3 = 3) := ⟨finrank_euclideanSpace_fin⟩
    rw [one_mul, ← Orientation.volumeForm_robust _ _ rfl]
    exact Orientation.abs_volumeForm_apply_le _ v

/-- **A constant on the flat three-torus.**  The integral over the configurations of `m` distinct
points of a form with the constant coefficient `κ` is `κ`. -/
theorem isIntegralOverConfigurations_flatTorus_const
    (hF : ∀ x, Function.Injective x → F x (fun a => EuclideanSpace.single a.2 1) = κ) :
    IsIntegralOverConfigurations (FlatTorus.orientation 3) F κ := by
  intro ρ hρ
  refine ⟨(chartIntegrals hF hρ).1, (chartIntegrals hF hρ).2.trans ?_⟩
  have hvol : volumeForm (fun i => EuclideanSpace.single i (1 : ℝ)) = 1 := by
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_self
    simp
  have h := (isIntegralOverConfigurations_flatTorus_iff (α := fun _ => volumeForm) continuous_const
    (F := fun _ u => volumeForm fun i => u (0, i)) (fun x => rfl) 1).2 ?_
  · have h1 := (chartIntegrals (m := 1) (κ := 1) (F := fun _ u => volumeForm fun i => u (0, i))
      (fun _ _ => hvol) hρ).2.symm.trans (h ρ hρ).2
    rw [pow_one, one_mul] at h1
    rw [h1, one_pow, mul_one]
  · refine Eq.symm ((setIntegral_congr_fun (g := fun _ => (1 : ℝ))
      (Manifold.measurableSet_unitCube 3) fun _ _ => hvol).trans ?_)
    rw [setIntegral_const, measureReal_def, Manifold.volume_unitCube, ENNReal.toReal_one, one_smul]

end FurtherNotions

end

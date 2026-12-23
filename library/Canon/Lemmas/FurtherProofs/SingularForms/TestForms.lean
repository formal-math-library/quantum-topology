/-
The linear forms on sections over the cylinder of the three-sphere, over an orbifold.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.PathOperators
import Canon.Lemmas.FurtherProofs.SingularForms.SquareSpace
import Canon.Lemmas.FurtherProofs.SingularForms.TestSections
import Canon.Lemmas.FurtherProofs.SingularForms.Variation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Linear forms over an orbifold

The linear forms that integrate sections over `ℝ × S³` against smooth sections with compact support
are inner products with smooth sections over the cylinder of an orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_integralAgainst_eq`: the linear forms.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology RealInnerProductSpace
open SingularInstanton Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace
open FurtherProofs.InstantonKnot (imaginary pairsIn readPair valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}

/-- **Inner products** in the orthonormal frame. -/
private theorem inner_readPair (h : IsSphere V G A₀ R F r) {q : ℍ[ℝ]} (hq : q ∈ V) (η u : Pair) :
    √(G q).det * ⟪readPair R id ((fun x => (√(G x).det)⁻¹ • η.1 x),
      fun a x => ∑ c, ((√(G x).det)⁻¹ * G x a c) • η.2 c x) q, readPair R id u q⟫ =
        ⟪η.1 q, u.1 q⟫ + ∑ a, ⟪η.2 a q, u.2 a q⟫ := by
  have h1 : √(G q).det * (√(G q).det)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 (h.det_gram_pos hq)).ne'
  have h2 := h.isReading.mul_mul_transpose hq
  rw [mul_eq_one_comm] at h2
  have h3 (b : Fin 3) : ∑ i, (R q)ᵀ b i • ∑ c, (R q * G q) i c • η.2 c q = η.2 b q :=
    sum_smul_sum_smul h2 (fun c => η.2 c q) b
  have h4 (i : Fin 3) : ∑ a, R q i a • ∑ c, ((√(G q).det)⁻¹ * G q a c) • η.2 c q =
      (√(G q).det)⁻¹ • ∑ c, (R q * G q) i c • η.2 c q := by
    simp only [mul_smul, ← Finset.smul_sum, smul_comm _ (√(G q).det)⁻¹,
      InstantonKnot.sum_smul_sum_smul]
  have h5 : ∑ i, ⟪∑ c, (R q * G q) i c • η.2 c q, ∑ b, R q i b • u.2 b q⟫ =
      ∑ b, ⟪η.2 b q, u.2 b q⟫ := by
    simp only [inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← h3 b, sum_inner]
    exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
  have h6 : ⟪readPair R id ((fun x => (√(G x).det)⁻¹ • η.1 x),
      fun a x => ∑ c, ((√(G x).det)⁻¹ * G x a c) • η.2 c x) q, readPair R id u q⟫ =
      (√(G q).det)⁻¹ * (⟪η.1 q, u.1 q⟫ + ∑ a, ⟪η.2 a q, u.2 a q⟫) := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, mul_add, ← h5, Finset.mul_sum]
    refine congrArg₂ _ (real_inner_smul_left _ _ _) (Finset.sum_congr rfl fun i _ => ?_)
    exact (congrArg (⟪·, ∑ b, R q i b • u.2 b q⟫) (h4 i)).trans (real_inner_smul_left _ _ _)
  rw [h6, ← mul_assoc, h1, one_mul]

variable [I.Boundaryless] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **The linear forms** that integrate against test sections. -/
theorem exists_integralAgainst_eq (h : IsSphere V G A₀ R F r) {η : PairPath}
    (hη : η ∈ (cylinderData V G).testSections) :
    ∃ w : ℝ × X → pairsIn imaginary (valuesIn 3 imaginary), F.imaginaryPairs.cylinder.IsSmooth w ∧
      HasCompactSupport w ∧ ∀ u : SectionClass, integralAgainst η (ofClass u) =
        ∫ p, ⟪(w p).1, readPair R r (ofClass u p.1) p.2⟫ ∂T.cylinder.volume := by
  have hη₀ := testSections_cylinderData V G ▸ hη
  by_contra hG
  obtain ⟨h1, h2, -⟩ := smoothOn_sqrt_det h.isReading.smoothOn_gram fun q => h.det_gram_pos
  have hs {f : ℍ[ℝ] → ℝ} (hf : SmoothOn f V) (p : ℝ × ℍ[ℝ]) (hp : ‖p.2‖⁻¹ • p.2 ∈ V) :
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f (‖q.2‖⁻¹ • q.2)) p :=
    hf.contDiffAt_cylinder h.isReading.isOpen h.eq_inter p hp
  have hη' : (fun t => ((fun x => (√(G x).det)⁻¹ • (η t).1 x),
      fun a x => ∑ c, ((√(G x).det)⁻¹ * G x a c) • (η t).2 c x) : PairPath) ∈ testPairs V :=
    ⟨(HasAdjoint.fst.smul (c := fun _ x => (√(G x).det)⁻¹) (hs h2)).mapsTo η hη₀, fun a =>
      (HasAdjoint.sum fun c => (HasAdjoint.snd c).smul (c := fun _ x => (√(G x).det)⁻¹ * G x a c)
        (hs (f := fun x => (√(G x).det)⁻¹ * G x a c)
          (ContDiffOn.mul h2 (h.isReading.smoothOn_gram a c)))).mapsTo η hη₀⟩
  rw [← testSections_cylinderData V G] at hη'
  obtain ⟨w, hw, hc, he⟩ := h.exists_isSmooth_readPair hη'
  refine hG ⟨w, hw, hc, fun u => ?_⟩
  have hm : MeasurableSet (Prod.snd ⁻¹' {q | toQuaternion q ∈ V} :
      Set (ℝ × EuclideanSpace ℝ (Fin 4))) := measurable_snd h.measurableSet
  have hd : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ENNReal.ofReal √(G (toQuaternion p.2)).det)
        (cylinderMeasure.restrict (Prod.snd ⁻¹' {q | toQuaternion q ∈ V})) :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((h1.continuousOn h.subset_sphere).comp
      (continuous_toQuaternion.comp continuous_snd).continuousOn fun _ hp => hp)).aemeasurable hm
  let Φ (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
    ⟪readPair R id ((fun x => (√(G x).det)⁻¹ • (η p.1).1 x),
      fun a x => ∑ c, ((√(G x).det)⁻¹ * G x a c) • (η p.1).2 c x) (toQuaternion p.2),
        readPair R id (ofClass u p.1) (toQuaternion p.2)⟫
  have h3 := (MeasurableEmbedding.id.prodMap h.measurableEmbedding).integral_map
    (μ := T.cylinder.volume) Φ
  rw [h.map_volume_cylinder, integral_withDensity_eq_integral_toReal_smul₀ hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_indicator hm] at h3
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (h3.trans
    (integral_congr_ae (ae_of_all _ fun p => ?_)))
  · by_cases hp : toQuaternion p.2 ∈ V
    · rw [indicator_of_mem (s := Prod.snd ⁻¹' {q | toQuaternion q ∈ V}) hp, smul_eq_mul,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      exact (h.inner_readPair hp (η p.1) (ofClass u p.1)).symm
    · rw [indicator_of_notMem (s := Prod.snd ⁻¹' {q | toQuaternion q ∈ V}) hp]
      simp [SobolevData.valueAt_eq_zero_of_test hη hp]
  · exact congrArg (⟪·, readPair R r (ofClass u p.1) p.2⟫) (he p).symm

end FurtherProofs.Orbifold.IsSphere

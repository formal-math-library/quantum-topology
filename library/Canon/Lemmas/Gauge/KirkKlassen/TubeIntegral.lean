/-
The integral of a three-form carried by a tube, in the coordinates of the tube.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Gauge.KirkKlassen.CollarVolume
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Manifold3.OrientedSurgery
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integration in a tube

A continuous three-form on a closed oriented three-manifold which vanishes off the solid torus
`T (ℝ × D_r)` of an orientation preserving tube has as integral that of its values on the
coordinate frame of the tube over `[0, 2π) × D_r`.

## Main results

* `Gauge.integral_eq_setIntegral_tube`.
-/

open Set Function Module MeasureTheory Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Gauge

/-- Euclidean space as `ℝ × ℂ`, the first coordinate for the line. -/
def tubeCoord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv Manifold3.realComplexBasis
    (Equiv.refl _)).toContinuousLinearEquiv

/-- The coordinate map on the standard basis. -/
theorem tubeCoord_basisFun (i : Fin 3) :
    tubeCoord ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) = Manifold3.realComplexBasis i := by
  rw [tubeCoord, LinearEquiv.coe_toContinuousLinearEquiv', Basis.equiv_apply, Equiv.refl_apply]

/-- The coordinate map on the standard basis, indexed by the dimension. -/
theorem tubeCoord_collarBasis (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    tubeCoord (collarBasis i) =
      Manifold3.realComplexBasis (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i) := by
  have h : collarBasis i = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i) := by simp [collarBasis]
  rw [h, tubeCoord_basisFun]

/-- The coordinate map preserves volume. -/
theorem measurePreserving_tubeCoord :
    MeasurePreserving tubeCoord (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (volume : Measure (ℝ × ℂ)) := by
  have h1 := PiLp.volume_preserving_ofLp (ι := Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0
  have h3 : MeasurePreserving (Prod.map id Complex.measurableEquivPi.symm)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × ℂ)) :=
    (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi.symm
  have e : ⇑tubeCoord = Prod.map id ⇑Complex.measurableEquivPi.symm ∘
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘ WithLp.ofLp := by
    funext z
    have hz : z = ∑ i, z i • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := by
      simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr z).symm
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, tubeCoord_basisFun, Fin.sum_univ_three,
      Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two]
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> rfl
  rw [e]
  exact h3.comp (h2.comp h1)

/-- A linear isomorphism sends the frame of `ℝ × ℂ` to a frame of the transported orientation. -/
theorem frameSign_map_realComplexBasis {A : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))}
    (h : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A Manifold3.stdOrientationRealComplex) = o) :
    frameSign o (fun i => A (Manifold3.realComplexBasis
      (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i))) = 1 := by
  let B := ((Manifold3.realComplexBasis.reindex
    (finCongr Manifold3.finrank_real_prod_complex.symm)).map A).reindex (finCongr A.finrank_eq)
  rw [show (fun i => A (Manifold3.realComplexBasis
      (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i))) = ⇑B from funext fun i => by simp [B]]
  refine frameSign_basis_of_eq ?_
  simp only [B]
  rw [Basis.orientation_reindex, Basis.orientation_map, ← Manifold3.stdOrientationRealComplex_eq, h]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Integration in a tube.** -/
theorem integral_eq_setIntegral_tube (oY : Manifold.Orientation (𝓡 3) Y)
    {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) (hT : T.PreservesOrientation oY)
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 3]→L[ℝ] F}
    (hα : ContinuousInCharts (𝓡 3) α) {r : ℝ}
    (hsupp : ∀ y ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) r), α y = 0) :
    Manifold.integral (𝓡 3) oY α =
      ∫ p in Ico (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) r,
        α (T 0 p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p (0, 1),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p (0, Complex.I)] := by
  set S : Set (ℝ × ℂ) := Ico (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) r
  have hS : MeasurableSet S := measurableSet_Ico.prod Metric.isClosed_closedBall.measurableSet
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff' 0
  have hd : ∀ z, HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (T 0 ∘ tubeCoord) z
      ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (tubeCoord z)).comp
        (tubeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)) := fun z =>
    ((hTs _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z tubeCoord.hasFDerivAt.hasMFDerivAt
  have hinj : InjOn (T 0 ∘ tubeCoord) (tubeCoord ⁻¹' S) := by
    intro z hz y hy he
    have he' : T 0 ((tubeCoord z).1, (tubeCoord z).2) = T 0 ((tubeCoord y).1, (tubeCoord y).2) := he
    obtain ⟨-, hw, k, hk⟩ := T.injective he'
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hz.1.1, hy.1.2]
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hz.1.2, hy.1.1]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact tubeCoord.injective (Prod.ext hk hw)
  have h3 : (3 : ℕ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  rw [integral_eq_setIntegral_of_null (𝓡 3) oY hα h3 collarBasis
    (hS.preimage tubeCoord.continuous.measurable) (fun z _ => (hd z).mdifferentiableAt) hinj
    fun x => ?_]
  swap
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨-, hne, hout⟩ := hy
    obtain ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩ := not_not.1 (mt (hsupp _) hne)
    refine (hout ⟨tubeCoord.symm (toIcoMod Real.two_pi_pos 0 s, w), ?_, ?_⟩).elim
    · rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s, hw⟩
    · rw [comp_apply, ContinuousLinearEquiv.apply_symm_apply, ← he,
        ← self_sub_toIcoDiv_zsmul Real.two_pi_pos]
      exact (show Periodic (fun t => T 0 (t, w)) (2 * Real.pi) from
        fun t => T.periodic 0 t w).sub_zsmul_eq _
  rw [collarBasis_addHaar, ← measurePreserving_tubeCoord.setIntegral_preimage_emb
    tubeCoord.toHomeomorph.measurableEmbedding]
  refine setIntegral_congr_fun (hS.preimage tubeCoord.continuous.measurable) fun z _ => ?_
  obtain ⟨A, hA, hAo⟩ := hT 0 (tubeCoord z)
  have hval : ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (T 0 ∘ tubeCoord) z
      (collarBasis i) = A (Manifold3.realComplexBasis
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i)) := fun i => by
    rw [(hd z).mfderiv, ← tubeCoord_collarBasis]
    exact (hA _).symm
  have hsign : frameSign (oY.toFun (T 0 (tubeCoord z))) (fun i =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (T 0 ∘ tubeCoord) z (collarBasis i)) = 1 := by
    rw [funext hval]
    exact frameSign_map_realComplexBasis (A := A) hAo
  rw [comp_apply, hsign, one_smul]
  refine congrArg (α (T 0 (tubeCoord z))) (funext fun i => ?_)
  refine ((hval _).trans (hA _)).trans ?_
  fin_cases i <;> simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two]

end Gauge

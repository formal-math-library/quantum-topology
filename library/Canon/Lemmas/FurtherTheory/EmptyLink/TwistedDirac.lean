/-
The Dirac operator of the frame twisted by a connection with quaternionic values.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator

/-!
# The twisted Dirac operator

On a closed three-manifold with a frame `e`, an imaginary quaternionic one-form `b` acts on
quaternionic functions from the right and the units act from the left.  The operator
`q ↦ ∑ i, uᵢ (e i q - q bᵢ + ½ (div e i) q)` differs from the signature operator by a symmetric
term of order zero, so it is self-adjoint with compact resolvent.

* `FurtherTheory.EmptyLink.twistedDiracAt`: the operator on jets.
* `FurtherTheory.EmptyLink.exists_twistedDirac`: the operator between `L²_1` and `L²`.
-/

open Set MeasureTheory Manifold Manifold.FrameHodge
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherTheory.EmptyLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The Dirac operator twisted by `b`, on first-order jets. -/
def twistedDiracAt (he : IsLocalFrameOn I E ∞ e univ) (b : Fin 3 → M → ℍ[ℝ]) (x : M)
    (J : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℍ[ℝ] :=
  ∑ i, unitMul i (J.2 i - J.1 * b i x + (frameDivergence he i x / 2) • J.1)

/-- The failure of the part of order zero of the signature operator to be symmetric. -/
theorem inner_zeroOrder_sub (he : IsLocalFrameOn I E ∞ e univ) (x : M) (p q : ℍ[ℝ]) :
    ⟪zeroOrder he x p, q⟫ - ⟪p, zeroOrder he x q⟫ =
      ∑ i, frameDivergence he i x * ⟪unitMul i p, q⟫ := by
  have hs : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x := fun i j k => by
    simp only [structureFunction]
    rw [VectorField.mlieBracket_swap_apply, map_neg]
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hs i i k]
  simp only [inner_eq_coord, zeroOrder, _root_.sub_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_neg,
    map_sum, map_smul]
  simp [Fin.sum_univ_three, frameDivergence, reCoord_apply, imCoord_apply, unitMul_apply, unit,
    SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK, h0,
    hs 1 0, hs 2 0, hs 2 1]
  ring

/-- Multiplication by a unit from the left and by an imaginary quaternion from the right is
symmetric. -/
theorem inner_unitMul_mul (i : Fin 3) {b : ℍ[ℝ]} (hb : b.re = 0) (p q : ℍ[ℝ]) :
    ⟪unitMul i (p * b), q⟫ = ⟪p, unitMul i (q * b)⟫ := by
  fin_cases i <;> simp [unitMul_apply, unit, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
    SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK, Quaternion.inner_def, hb] <;> ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The twisted Dirac operator is self-adjoint with compact resolvent.** -/
theorem exists_twistedDirac (he : IsLocalFrameOn I E ∞ e univ) {b : Fin 3 → M → ℍ[ℝ]}
    (hb : ∀ i, Continuous (b i)) (hre : ∀ i x, (b i x).re = 0) :
    ∃ T : ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e),
      SpectralFlow.CompactResolvent (SeibergWitten.jetValue he ℍ[ℝ]) T ∧
        ∀ J, T J =ᵐ[frameVolume e] fun x => twistedDiracAt he b x (J.1 x) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e) he
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  set S : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun x => ∑ i, (unitMul i).comp ((frameDivergence he i x / 2) •
    ContinuousLinearMap.id ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (b i x)) - zeroOrder he x
  have hS : Continuous S := (continuous_finsetSum _ fun i _ => continuous_const.clm_comp
    ((((continuous_frameDivergence he i).div_const 2).smul continuous_const).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp (hb i)))).sub
    (contMDiff_zeroOrder he).1.continuous
  have hSs : ∀ x p q, ⟪S x p, q⟫ = ⟪p, S x q⟫ := fun x p q => by
    have h1 := inner_zeroOrder_sub he x p q
    have h2 : ∀ i, ⟪unitMul i ((frameDivergence he i x / 2) • p - p * b i x), q⟫ -
        ⟪p, unitMul i ((frameDivergence he i x / 2) • q - q * b i x)⟫ =
          frameDivergence he i x * ⟪unitMul i p, q⟫ := fun i => by
      rw [map_sub, map_sub, inner_sub_left, inner_sub_right, inner_unitMul_mul i (hre i x),
        map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
        ← neg_neg ⟪p, unitMul i q⟫, ← inner_unitMul]
      ring
    rw [← sub_eq_zero]
    simp only [S, _root_.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', inner_sub_left,
      inner_sub_right, sum_inner, inner_sum]
    rw [← Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib] at h1
    linarith
  obtain ⟨K, hK⟩ := SobolevEmbedding.exists_coefficientLp (ν := frameVolume e) hS
  have hJ := fun J => SeibergWitten.coeFn_jetValue he (V := ℍ[ℝ]) J
  refine ⟨signatureLp he + K ∘L SeibergWitten.jetValue he ℍ[ℝ],
    (compactResolvent_signatureLp he).add ((SeibergWitten.isCompactOperator_jetValue he).clm_comp K)
      fun a c => ?_, fun J => ?_⟩
  · rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK (SeibergWitten.jetValue he ℍ[ℝ] a), hK (SeibergWitten.jetValue he ℍ[ℝ] c)]
      with x h1 h2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, hSs]
  · filter_upwards [Lp.coeFn_add (signatureLp he J) (K (SeibergWitten.jetValue he ℍ[ℝ] J)),
      coeFn_signatureLp he J, hK (SeibergWitten.jetValue he ℍ[ℝ] J), hJ J] with x h1 h2 h3 h4
    rw [_root_.add_apply, ContinuousLinearMap.comp_apply, h1, Pi.add_apply, h2, h3, h4,
      signatureAt_apply]
    simp only [S, twistedDiracAt, _root_.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    rw [add_add_sub_cancel, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← map_add]
      congr 1
      abel

end FurtherTheory.EmptyLink

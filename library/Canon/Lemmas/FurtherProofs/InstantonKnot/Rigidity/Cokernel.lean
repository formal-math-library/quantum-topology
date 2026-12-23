/-
The cokernel of the deformation operator for two connections on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ChangeConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Basic

/-!
# Pairs which are orthogonal to the image of the deformation operator

The deformation operator for the homomorphisms between two connections on the projective plane has
the same index as for the endomorphisms of the standard connection.  This index is negative, so the
formal adjoint has a kernel.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.finite_parallelSections`: a bundle over a closed
  manifold has finitely many independent parallel sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_sum_adjoint_eq_zero`: the cokernel.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Parallel sections** of a bundle over a closed manifold form a space of finite dimension. -/
theorem MetricBundle.finite_parallelSections {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    FiniteDimensional ℝ F.parallelSections := by
  choose J hJ using fun w : F.parallelSections =>
    w.2.1.exists_isJet (HasCompactSupport.of_compactSpace _)
  have h1 (w : F.parallelSections) : F.jetGradient (J w) = 0 := Lp.ext <| by
    filter_upwards [(hJ w).snd_ae_eq, Lp.coeFn_zero (PiLp 2 fun _ : Fin n => V) 2 T.volume]
      with x h1 h2
    rw [h2]
    exact h1.trans (congrFun w.2.2 x)
  let Φ : F.parallelSections →ₗ[ℝ] F.jetGradient.ker :=
    { toFun := fun w => ⟨J w, h1 w⟩
      map_add' := fun w v => Subtype.ext <| Subtype.ext <| (hJ (w + v)).eq ((hJ w).add (hJ v))
      map_smul' := fun c w => Subtype.ext <| Subtype.ext <| (hJ (c • w)).eq ((hJ w).smul c) }
  have : FiniteDimensional ℝ F.jetGradient.ker :=
    (FloerAnalysis.semiFredholm_of_norm_le F.jetGradient F.jetValue F.isCompactOperator_jetValue
      (C := 1) fun K => by
        rw [one_mul]
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
        have h2 : ‖K‖ ^ 2 = ‖F.jetValue K‖ ^ 2 + ‖F.jetGradient K‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 K.1
        nlinarith [norm_nonneg (F.jetValue K), norm_nonneg (F.jetGradient K)]).1
  refine .of_injective Φ fun w v hwv => Subtype.ext ?_
  have h2 : J w = J v := congrArg Subtype.val hwv
  exact (hJ w).section_eq (h2 ▸ hJ v)

variable [Nonempty M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The cokernel.**  The homomorphisms between two connections on the projective plane have a
section and a self-dual form which are orthogonal to the image of the deformation operator. -/
theorem QuaternionBundle.exists_sum_adjoint_eq_zero (hT : T.IsFubiniStudy) (hF : F.IsKaehler)
    (hA : F.IsConnection A) (hB : F.IsConnection B) :
    ∃ w, (F.between hA hB).values.IsSmooth w ∧ w ≠ 0 ∧ ∀ x, ∑ i,
      (valueSymbol ℍ[ℝ] i).adjoint ((F.between hA hB).values.deriv i w x) = 0 := by
  set V := F.between hA hB
  have hV := V.isParallelSymbol_valueSymbol
  have hD := isDiracSymbol_valueSymbol (V := ℍ[ℝ])
  -- the index
  let b (i : Fin 4) (x : M) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    LinearMap.mulLeft ℝ (A x i) - LinearMap.mulRight ℝ (B x i)
  let Q (x : M) : (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ]
      PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i => (mapForm 4 (b i x)).toContinuousLinearMap
  have hQ (u : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) :
      V.forms.gradient u x = F.forms.gradient u x + Q x (u x) := PiLp.ext fun i => PiLp.ext fun j =>
    MetricBundle.forms_deriv_twist (QuaternionBundle.isSkewForm_between hA hB) i u x j
  have h1 : (V.forms.diracOperator (valueSymbol ℍ[ℝ]) 0).toLinearMap.index =
      -finrank ℝ F.parallelSections := by
    rw [← MetricBundle.index_valueSymbol_of_riemann (.inr rfl) hT hF 0]
    refine F.isParallelSymbol_valueSymbol.index_eq_of_gradient hD (fun u => Iff.rfl) (Q := Q)
      (fun u hu => ?_) fun u _ => hQ u
    have h2 : V.forms.forms.IsSmooth (V.forms.gradient u) := MetricBundle.isSmooth_gradient hu
    have h3 : F.forms.forms.IsSmooth (V.forms.gradient u) := h2
    exact (congrArg F.forms.forms.IsSmooth (funext fun x => sub_eq_iff_eq_add'.2 (hQ u x))).mp
      (h3.sub (MetricBundle.isSmooth_gradient hu))
  have := F.finite_parallelSections
  have h2 : 0 < finrank ℝ F.parallelSections := by
    refine finrank_pos_iff_exists_ne_zero.2 ⟨⟨fun _ => 1, F.isSmooth_one, funext fun x =>
      PiLp.ext fun i => F.deriv_one⟩, fun h => ?_⟩
    exact one_ne_zero (congrFun (congrArg Subtype.val h) (Classical.arbitrary M))
  obtain ⟨-, h3⟩ := hV.isFredholm_of_compactSpace hD 0
  have h4 : 0 < finrank ℝ (V.values.formalAdjoint (valueSymbol ℍ[ℝ]) 0).ker := by omega
  have := finite_of_finrank_pos h4
  obtain ⟨⟨K, hK⟩, hK0⟩ := finrank_pos_iff_exists_ne_zero.1 h4
  -- the kernel consists of smooth sections
  obtain ⟨w, hw, hw'⟩ := hV.adjoint.exists_isJet hD.adjoint T.finrank_eq (κ := 0) (J := K)
    MetricBundle.isSmooth_zero (by
      have h5 : V.values.diracOperator (fun i => -(valueSymbol ℍ[ℝ] i).adjoint) 0 K = 0 := by
        simpa [MetricBundle.formalAdjoint] using hK
      rw [h5]
      exact Lp.coeFn_zero _ _ _)
  refine ⟨w, hw.isSmooth, fun h => hK0 (Subtype.ext (Subtype.ext ?_)), fun x => ?_⟩
  · exact (h ▸ hw).eq .zero
  · simpa using hw' x

end FurtherProofs.InstantonKnot

/-
The adjoint of a linearised equation which is onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound

/-!
# The adjoint of a linearised equation which is onto

If the linearised equation at a connection is onto, it has solutions which are bounded in terms of
the right-hand side.  So its adjoint is bounded below.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.IsOntoAt.exists_hasDualBound`: the lower bound.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

/-- If the square of the norm of a vector is an inner product of bounded vectors, then the vector is
bounded. -/
private theorem norm_le_of_inner_eq {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {y : Y} {z z' : Z} {c : ℝ} (hc : 0 ≤ c)
    (h : ⟪y, y⟫ = ⟪z, z'⟫) (hz : ‖z‖ ≤ c * ‖y‖) : ‖y‖ ≤ c * ‖z'‖ := by
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  refine le_of_mul_le_mul_left ?_ h0
  rw [← real_inner_self_eq_norm_mul_norm, h]
  refine (real_inner_le_norm _ _).trans ?_
  rw [← mul_assoc, mul_comm ‖y‖]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {B : M → FormSpace} {C : ℝ≥0}

/-- The linearised equation at smooth forms. -/
private theorem toForm_sliceDeriv (hB : F.IsConnection B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂T.volume,
      toForm (P.sliceDeriv hB hb hC 0 J x) = F.deformation B (fun y => toForm (w y)) x +
        P.deriv B (fun y => toForm (w y)) x := by
  have h1 : P.sliceDeriv hB hb hC 0 J =
      F.deformationOperator hB hb J + P.jetDeriv hB hC 0 J := by simp [sliceDeriv]
  have h2 := toForm_jetDeriv (P := P) hB hC (J := 0) .zero hJ
  rw [show (B + fun y => toForm ((0 : M → ImaginaryForm 4) y)) = B from
    funext fun y => (congrArg (B y + ·) (map_zero toForm)).trans (add_zero _)] at h2
  filter_upwards [QuaternionBundle.toForm_deformationOperator hB hb hJ, h2,
    Lp.coeFn_add (F.deformationOperator hB hb J) (P.jetDeriv hB hC 0 J)] with x h3 h4 h5
  rw [h1, h5, Pi.add_apply, map_add, h3, h4]

/-- The inner product with a one-form with imaginary values. -/
private theorem inner_imaginaryPart (a : ImaginaryForm 4) (b : FormSpace) :
    ⟪a, imaginaryPart b⟫ = ⟪toForm a, b⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := valuesIn 4 imaginary) a b

/-- The adjoint of the linearised equation on forms of class `L²_1`. -/
private theorem inner_sliceDeriv (hB : F.IsConnection B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {η q : M → FormSpace}
    (hη : MemLp (fun x => imaginaryPart (η x)) 2 T.volume)
    (hq : MemLp (fun x => imaginaryPart (q x)) 2 T.volume)
    (h : ∀ a, F.IsConnection a → HasCompactSupport a →
      ∫ x, ⟪F.deformation B a x + P.deriv B a x, η x⟫ ∂T.volume = ∫ x, ⟪a x, q x⟫ ∂T.volume)
    (J : F.imaginaryForms.jets) :
    ⟪P.sliceDeriv hB hb hC 0 J, hη.toLp⟫ = ⟪F.imaginaryForms.jetValue J, hq.toLp⟫ := by
  refine MetricBundle.jets_induction (P := fun J => ⟪P.sliceDeriv hB hb hC 0 J, hη.toLp⟫ =
    ⟪F.imaginaryForms.jetValue J, hq.toLp⟫)
      (isClosed_eq ((P.sliceDeriv hB hb hC 0).continuous.inner continuous_const)
        (F.imaginaryForms.jetValue.continuous.inner continuous_const)) (fun J w hw hJ => ?_) J
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) ((h _ (QuaternionBundle.isConnection_toForm hJ.isSmooth)
    (hw.comp_left (map_zero toForm))).trans (integral_congr_ae ?_))
  · filter_upwards [toForm_sliceDeriv (P := P) hB hb hC hJ, hη.coeFn_toLp] with x h3 h4
    rw [h4, inner_imaginaryPart, h3]
  · filter_upwards [hJ.fst_ae_eq, hq.coeFn_toLp] with x h3 h4
    rw [h4, inner_imaginaryPart]
    exact congrArg (fun a => ⟪toForm a, q x⟫) h3.symm

/-- **The adjoint of a linearised equation which is onto** is bounded below. -/
theorem IsOntoAt.exists_hasDualBound [BoundarylessManifold I M] [T2Space M] (h : P.IsOntoAt B)
    (hC : F.imaginaryForms.IsEmbedded C) : ∃ c, P.HasDualBound B univ c := by
  obtain ⟨hB, hb, h⟩ := h
  obtain ⟨c, hc, h⟩ := (P.sliceDeriv hB hb hC 0).exists_preimage_norm_le (h C hC)
  lift c to ℝ≥0 using hc.le
  refine ⟨c, fun η q hη hη0 hηc _ hq hηq => ?_⟩
  have h1 : MemLp (fun x => imaginaryPart (η x)) 2 T.volume :=
    imaginaryPart.comp_memLp' (hη.memLp 2 hηc)
  have h2 : MemLp (fun x => imaginaryPart (q x)) 2 T.volume := imaginaryPart.comp_memLp' hq
  obtain ⟨J, hJ, hJc⟩ := h h1.toLp
  have h3 := inner_sliceDeriv hB hb hC h1 h2 hηq J
  rw [hJ] at h3
  have h4 := norm_le_of_inner_eq hc.le h3 ((MetricBundle.norm_jetValue_le J).trans hJc)
  have h5 : ‖h1.toLp‖ₑ ≤ c * ‖h2.toLp‖ₑ := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact h4
  rw [Lp.enorm_toLp, Lp.enorm_toLp] at h5
  refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le (h5.trans
    (mul_le_mul_right (eLpNorm_mono fun x => norm_imaginaryPart_le _) _))
  rw [← toForm.norm_map, toForm_imaginaryPart (hη0 x)]

end FurtherProofs.InstantonKnot.Perturbation

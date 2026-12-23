/-
The linearised equations of a family at two connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily

/-!
# Linearised equations at two connections

The linearised equations of a family at two bounded connections differ by the bracket with the
difference of the connections and by the derivatives of the perturbation.  Both are operators on
square integrable forms.

## Main result

* `FurtherProofs.Orbifold.Family.exists_operator_sub_eq`: **the difference is of order
  zero.**
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket norm_formBracket_le)

noncomputable section

namespace FurtherProofs.Orbifold.Family

open FurtherProofs.InstantonKnot (ImaginaryForm Represents)

open FurtherProofs.InstantonKnot (toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {l : Λ} {A B : M → FormSpace} {C : ℝ≥0}

/-- The linearised equations at two connections differ by a bracket and by the derivatives of the
perturbation. -/
private theorem represents_sub {Q : Perturbation F} (hQ : Q.toFun = P.term l)
    (hA : F.theory.IsField A) (hB : F.theory.IsField B) (hC : F.imaginaryForms.IsEmbedded C)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w) :
    Represents ((P.operator l B - P.operator l A -
      (Q.valueDeriv hB.1 hC - Q.valueDeriv hA.1 hC) ∘L F.imaginaryForms.jetValue) J) fun x =>
        formBracket ((P.metric l).components (B - A) x)
          ((P.metric l).components (fun y => toForm (w y)) x) := by
  have h {A : M → FormSpace} (hA : F.theory.IsField A) : Represents (P.operator l A J)
      (((F.stretch (P.metric l)).deformation ((P.metric l).components A)
        ((P.metric l).components fun y => toForm (w y))) + Q.deriv A fun y => toForm (w y)) := by
    obtain ⟨L, hL, h⟩ := P.exists_operator_eq l hA hC
    rw [h]
    exact toForm_linearization hQ hA.1 hL hJ
  have h1 {A : M → FormSpace} (hA : F.theory.IsField A) :
      Represents (Q.valueDeriv hA.1 hC (F.imaginaryForms.jetValue J))
        (Q.deriv A fun y => toForm (w y)) := Perturbation.toForm_valueDeriv hA.1 hC hJ
  refine (((h hB).sub (h hA)).sub ((h1 hB).sub (h1 hA))).mono fun x hx => Eq.trans hx ?_
  have h2 : (P.metric l).components (B - A) =
      (P.metric l).components B - (P.metric l).components A := by
    rw [sub_eq_add_neg B, ← neg_one_smul ℝ A, (P.metric l).components_add,
      (P.metric l).components_smul, neg_one_smul, ← sub_eq_add_neg]
  simp only [Pi.sub_apply, Pi.add_apply, QuaternionBundle.deformation_eq, h2, map_sub,
    _root_.sub_apply]
  abel

/-- **The linearised equations at two connections** differ by an operator of order zero. -/
theorem exists_operator_sub_eq (P : Family F Λ) (l : Λ) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ U : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      P.operator l B - P.operator l A = U ∘L F.imaginaryForms.jetValue := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  obtain ⟨D, hD⟩ := (P.metric l).exists_enorm_components_le ℍ[ℝ] P.isCompact_core fun _ hx =>
    P.metric_eq_one l hx
  have hD (a : M → FormSpace) (x : M) : ‖(P.metric l).components a x‖ ≤ D * ‖a x‖ := by
    have h1 := hD a x
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h1
    exact h1
  obtain ⟨a, ha⟩ := hA.2
  obtain ⟨b, hb⟩ := hB.2
  let V := Q.valueDeriv hB.1 hC - Q.valueDeriv hA.1 hC
  let S := P.operator l B - P.operator l A - V ∘L F.imaginaryForms.jetValue
  have h1 (J : F.imaginaryForms.jets) :
      ‖S J‖ ≤ 32 * (D * (b + a) * D) * ‖F.imaginaryForms.jetValue J‖ := by
    refine MetricBundle.jets_induction (P := fun J => ‖S J‖ ≤ 32 * (D * (b + a) * D) *
      ‖F.imaginaryForms.jetValue J‖) (isClosed_le (by fun_prop) (by fun_prop))
        (fun J w _ hJ => Lp.norm_le_mul_norm_of_ae_le_mul ?_) J
    filter_upwards [represents_sub hQ hA hB hC hJ, hJ.fst_ae_eq] with x h1 h2
    rw [show F.imaginaryForms.jetValue J x = w x from h2, ← toForm.norm_map, h1,
      ← toForm.norm_map (w x)]
    have h3 : ‖(B - A) x‖ ≤ b + a := (norm_sub_le _ _).trans (add_le_add (hb x) (ha x))
    have h4 := mul_le_mul ((hD (B - A) x).trans (mul_le_mul_of_nonneg_left h3 D.2))
      (hD (fun y => toForm (w y)) x) (norm_nonneg _) (mul_nonneg D.2 ((norm_nonneg _).trans h3))
    refine (norm_formBracket_le _ _).trans ?_
    linarith
  refine ⟨V + S.toLinearMap.extendOfNorm F.imaginaryForms.jetValue.toLinearMap,
    ContinuousLinearMap.ext fun J => ?_⟩
  have h2 := LinearMap.extendOfNorm_eq F.imaginaryForms.denseRange_jetValue ⟨_, h1⟩ J
  refine Eq.trans ?_ (congrArg (V (F.imaginaryForms.jetValue J) + ·) h2.symm)
  exact (add_sub_cancel _ _).symm

end FurtherProofs.Orbifold.Family

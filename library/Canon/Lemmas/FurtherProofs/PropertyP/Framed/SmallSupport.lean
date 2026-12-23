/-
Perturbations with a smaller support.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# The support of a perturbation

## Main results

* `FurtherProofs.PropertyP.Perturbation.exists_support_eq`: the support of a perturbation may be
  taken to be any set off which it vanishes at all connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

open scoped Classical in
/-- **A smaller support** for a perturbation. -/
theorem Perturbation.exists_support_eq (P : Perturbation (I := I) e q) {Z : Set M}
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hZ : ∀ A, IsConnection I q A → ∀ i, ∀ x ∉ Z, P.toFun A i x = 0) :
    ∃ Q : Perturbation (I := I) e q, (∀ A, IsConnection I q A → Q.toFun A = P.toFun A) ∧
      Q.deriv = P.deriv ∧ Q.majorant = P.majorant ∧ Q.support = Z := by
  set F : (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ] := fun A =>
    if IsConnection I q A then P.toFun A else 0
  have hF : ∀ {A}, IsConnection I q A → F A = P.toFun A := fun hA => if_pos hA
  refine ⟨⟨F, P.deriv, P.majorant, P.bound, Z, fun i hA => hF hA ▸ P.contMDiff i hA,
    fun i x hA => hF hA ▸ P.re_eq_zero i x hA, fun i hA => hF hA ▸ P.isTwisted i hA,
    fun {A} i x hx => ?_, fun {A u} i x hA hu => ?_, fun {A B f} x hA hB hf hft => ?_,
    fun x hA => hF hA ▸ P.formSize_le x hA, fun x hA => hF hA ▸ P.jetSize_le x hA,
    P.contMDiff_deriv, P.deriv_add, P.deriv_smul, P.formSize_deriv_le, fun x hA ha => ?_,
    P.formSize_deriv_sub_le, P.jetSize_deriv_le, P.formSize_secondDifference_le,
    P.exists_isCompact, P.eLpNorm_six_le, fun m he => ?_, P.orderSize_deriv_le⟩, fun A hA => hF hA,
    rfl, rfl, rfl⟩
  · by_cases hA : IsConnection I q A
    · rw [hF hA, hZ A hA i x hx]
    · exact congrFun₂ (if_neg hA : F A = 0) i x
  · rw [hF hA, hF (hA.gaugeTransform ht he hu)]
    exact P.gaugeTransform i x hA hu
  · rw [hF hA, hF hB]
    exact P.formSize_mul_sub_le x hA hB hf hft
  · rw [hF hA, hF (hA.add ha)]
    exact P.formSize_sub_le x hA ha
  · obtain ⟨C, hC⟩ := P.orderSize_le m he
    exact ⟨C, fun A x R hA hR h => hF hA ▸ hC A x R hA hR h⟩

end FurtherProofs.PropertyP

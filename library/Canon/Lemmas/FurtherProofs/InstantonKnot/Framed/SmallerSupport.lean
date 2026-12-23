/-
Perturbations of the equation of anti-self-duality with a smaller support.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Perturbation

/-!
# Perturbations with a smaller support

A perturbation can have as its support every set outside of which the terms of all connections
vanish.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.withSupport`: the perturbation with this support.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (FormSpace)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

namespace Perturbation

variable (P : Perturbation F) {C : Set M}
  (h : ∀ A, F.IsConnection A → ∀ x ∉ C, P.toFun A x = 0)

include h in
private theorem indicator_toFun {A : M → FormSpace} (hA : F.IsConnection A) :
    C.indicator (P.toFun A) = P.toFun A :=
  indicator_eq_self.2 fun x hx => by_contra fun hxC => hx (h A hA x hxC)

/-- A perturbation with a smaller support. -/
def withSupport : Perturbation F :=
  { P with
    toFun := fun A => C.indicator (P.toFun A)
    support := C
    isSmooth := fun hA => by
      rw [P.indicator_toFun h hA]
      exact P.isSmooth hA
    apply_zero := fun x hA => by
      rw [P.indicator_toFun h hA]
      exact P.apply_zero x hA
    re_eq_zero := fun x i hA => by
      rw [P.indicator_toFun h hA]
      exact P.re_eq_zero x i hA
    eq_zero := fun hx => indicator_of_notMem hx _
    enorm_mul_sub_le := fun x hA hB hf => by
      rw [P.indicator_toFun h hA, P.indicator_toFun h hB]
      exact P.enorm_mul_sub_le x hA hB hf
    enorm_le := fun x hA => by
      rw [P.indicator_toFun h hA]
      exact P.enorm_le x hA
    enorm_gradient_le := fun x hA => by
      rw [P.indicator_toFun h hA]
      exact P.enorm_gradient_le x hA
    enorm_sub_le := fun x hA ha => by
      rw [P.indicator_toFun h hA, P.indicator_toFun h (hA.add ha)]
      exact P.enorm_sub_le x hA ha
    orderSize_le := fun m => by
      obtain ⟨c, hc⟩ := P.orderSize_le m
      refine ⟨c, fun A x R hA => ?_⟩
      rw [P.indicator_toFun h hA]
      exact hc A x R hA }

theorem withSupport_toFun {A : M → FormSpace} (hA : F.IsConnection A) :
    (P.withSupport h).toFun A = P.toFun A := P.indicator_toFun h hA

end Perturbation

end FurtherProofs.InstantonKnot

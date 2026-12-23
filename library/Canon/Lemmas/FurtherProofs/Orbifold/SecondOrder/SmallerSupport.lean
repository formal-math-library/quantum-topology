/-
Perturbations with a smaller support over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SmoothTerm

/-!
# The support of a perturbation over an orbifold

Only the values of a perturbation at connections matter.  So its support may be any set outside of
which these vanish.

## Main result

* `FurtherProofs.Orbifold.Perturbation.exists_support_eq`
-/

open scoped Manifold
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The support of a perturbation** may be any set outside of which it vanishes at connections. -/
theorem exists_support_eq (P : Perturbation F) {C : Set M}
    (h : ∀ A, F.IsConnection A → ∀ x ∉ C, P.toFun A x = 0) :
    ∃ P' : Perturbation F, P'.support = C ∧ P'.majorant = P.majorant ∧
      (∀ A, F.IsConnection A → P'.toFun A = P.toFun A) ∧
        (P.HasSmoothBounds → P'.HasSmoothBounds) := by
  have e {A} (hA : F.IsConnection A) : C.indicator (P.toFun A) = P.toFun A :=
    indicator_eq_self.2 fun x hx => by_contra fun hxC => hx (h A hA x hxC)
  refine ⟨{ P with
    toFun := fun A => C.indicator (P.toFun A)
    support := C
    isSmooth := fun hA => (e hA).symm ▸ P.isSmooth hA
    apply_zero := fun x hA => (e hA).symm ▸ P.apply_zero x hA
    re_eq_zero := fun x i hA => (e hA).symm ▸ P.re_eq_zero x i hA
    eq_zero := fun hx => indicator_of_notMem hx _
    enorm_mul_sub_le := fun x hA hB hf => by
      rw [e hA, e hB]
      exact P.enorm_mul_sub_le x hA hB hf
    enorm_le := fun x hA => (e hA).symm ▸ P.enorm_le x hA
    enorm_gradient_le := fun x hA => (e hA).symm ▸ P.enorm_gradient_le x hA
    enorm_sub_le := fun x hA ha => by
      rw [e hA, e (hA.add ha)]
      exact P.enorm_sub_le x hA ha
    orderSize_le := fun m => (P.orderSize_le m).imp fun c hc A x R hA hR h => by
      rw [e hA]
      exact hc A x R hA hR h }, rfl, rfl, fun A hA => e hA, fun hP => ?_⟩
  have e' {A a : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a) (s : ℝ) :
      C.indicator (P.toFun (A + s • a)) = P.toFun (A + s • a) := e (hA.add (ha.const_smul s))
  exact
    { isSmoothFamily := fun hA hc => by
        simpa only [e (hc _)] using hP.isSmoothFamily hA hc
      exists_isCompact := hP.exists_isCompact
      exists_iteratedDeriv_le := fun m =>
        (hP.exists_iteratedDeriv_le m).imp fun c hc A a x hA ha => by
          simpa only [e' hA ha] using hc A a x hA ha
      exists_gradient_iteratedDeriv_le := fun m =>
        (hP.exists_gradient_iteratedDeriv_le m).imp fun c hc A a x hA ha => by
          simpa only [e' hA ha] using hc A a x hA ha
      exists_majorant_le := hP.exists_majorant_le }

end FurtherProofs.Orbifold.Perturbation

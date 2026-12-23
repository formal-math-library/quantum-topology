/-
The linearised equations of a family whose parameters depend on others, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Family

/-!
# Parameters which depend on others, over orbifolds

The metrics and perturbations of a family may have parameters which are smooth functions of others.
Then the chain rule gives the linearised equations.

## Main result

* `FurtherProofs.Orbifold.Family.isLinearization_comp`
-/

open scoped Manifold ContDiff NNReal
open Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Λ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] {P : Family F Λ} {C : ℝ≥0}

/-- **The linearised problem for parameters which depend on others.** -/
theorem Family.isLinearization_comp (hC : F.imaginaryForms.IsEmbedded C) {f : Λ' → Λ}
    (hf : ContDiff ℝ ∞ f) {l : Λ'} {A : M → FormSpace}
    (hz : (P.problem fun _ _ => ()).IsSolution (f l, A))
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (f l, A) L) :
    ((P.comp hf).problem fun _ _ => ()).IsLinearization (l, A)
      (L ∘L (fderiv ℝ f l).prodMap (.id ℝ F.imaginaryForms.jets)) := by
  obtain ⟨S, hS, hS'⟩ := P.exists_isSliceMap (F.theory.isCondition_of_contDiff (f := fun _ => ())
    contDiff_const) hz.isField (by rw [hz.equation_eq_zero]; exact MemLp.zero) hC
  have h1 := (hS.differentiable two_ne_zero).differentiableAt (x := 0)
  rw [hL.eq (P.isLinearization hz.isField hS' h1)]
  let φ (x : Λ' × F.imaginaryForms.jets) : Λ × F.imaginaryForms.jets := (f (l + x.1) - f l, x.2)
  have h2 : φ 0 = 0 := by simp [φ]
  have h3 : HasFDerivAt φ ((fderiv ℝ f l).prodMap (.id ℝ F.imaginaryForms.jets)) 0 := by
    have h3 : HasFDerivAt (fun x => f (l + x)) (fderiv ℝ f l) (0 : Λ') := by
      rw [hasFDerivAt_comp_add_left, add_zero]
      exact (hf.differentiable (by simp) l).hasFDerivAt
    exact (h3.sub_const (f l)).prodMap (0 : Λ' × F.imaginaryForms.jets)
      (hasFDerivAt_id (0 : F.imaginaryForms.jets))
  have h4 : HasFDerivAt (S ∘ φ) (fderiv ℝ S 0 ∘L (fderiv ℝ f l).prodMap (.id ℝ _)) 0 :=
    HasFDerivAt.comp 0 (h2.symm ▸ h1.hasFDerivAt) h3
  suffices h5 : ((P.comp hf).problem fun _ _ => ()).IsSliceMap (l, A) (S ∘ φ) from
    h4.fderiv ▸ (P.comp hf).isLinearization (z := (l, A)) hz.isField h5 h4.differentiableAt
  refine ⟨?_, fun l' J w hJ => ?_⟩
  · have := hf.continuous
    exact hS.continuous.comp (by fun_prop)
  · obtain ⟨h5, h6⟩ := hS'.apply_eq (f (l + l') - f l) hJ
    exact ⟨h5.mono fun x hx => hx.trans (congrArg
      (fun m => (P.problem fun _ _ => ()).equation (m, A + fun x => toForm (w x)) x +
        F.theory.fixing (P.metric (f l)) A (fun x => toForm (w x)) x) (add_sub_cancel _ _)), h6⟩

end FurtherProofs.Orbifold

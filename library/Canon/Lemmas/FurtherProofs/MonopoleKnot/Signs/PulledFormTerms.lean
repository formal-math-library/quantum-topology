/-
Limits of operators on forms over slices which are identified.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LineIdentification

/-!
# Limits on forms and identifications

Two slices are identified, for example one slice with different gauges.  Then the limits on forms
over them correspond, and so do the operators over the cylinders.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.FormTerm.pull`: the limits which correspond.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexField.comp`: complex structures of bundles.
* `FurtherProofs.InstantonKnot.MetricFrame.FormTerm.operator_pull`: the operators.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N' : Type} [TopologicalSpace N']
  [ChartedSpace H' N'] [IsManifold I' ∞ N'] {n : ℕ} {T : MetricFrame I N n}
  {T' : MetricFrame I' N' n} {σ : OpenPartialHomeomorph N' N}

/-- Complex structures of bundles which are identified. -/
theorem IsComplexField.comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {β : Fin n → V →L[ℝ] V}
    {Y : N → V →L[ℝ] V} (hY : IsComplexField F β Y) (h : F'.IsIdentification F σ)
    (hs : σ.source = univ) (ht : σ.target = univ) : IsComplexField F' β fun x => Y (σ x) where
  isSmooth {u} hu := MetricBundle.isSmooth_iff.2 fun x => by
    have h1 : F.IsSmooth (u ∘ σ.symm) := MetricBundle.isSmooth_iff.2 fun y =>
      (h.symm.isSmoothAt_comp_iff (ht.ge (mem_univ y))).2 (hu.isSmoothAt _)
    have h2 : (fun x => Y (σ x) (u x)) = (fun y => Y y ((u ∘ σ.symm) y)) ∘ σ := funext fun x => by
      simp [σ.left_inv (hs ▸ mem_univ x)]
    rw [h2]
    exact (h.isSmoothAt_comp_iff (hs ▸ mem_univ x)).2 ((hY.isSmooth h1).isSmoothAt _)
  apply_apply x := hY.apply_apply (σ x)
  norm_apply x := hY.norm_apply (σ x)
  symbol_apply i x := hY.symbol_apply i (σ x)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {T : MetricFrame I N 3}
  {T' : MetricFrame I' N' 3}

private theorem isIdentification_sliceForms (h : T'.IsIdentification T σ) :
    T'.sliceForms.IsIdentification T.sliceForms σ := h.trivial.prod h.trivial.forms

/-- The one-forms over the cylinders over slices which are identified. -/
theorem MetricFrame.IsIdentification.lineForms (h : T'.IsIdentification T σ) :
    T'.lineForms.IsIdentification T.lineForms ((OpenPartialHomeomorph.refl ℝ).prod σ) :=
  h.cylinder.trivial.forms

end Fields

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {T : MetricFrame I Y 3}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace H' Y'] [IsManifold I' ∞ Y'] [T2Space Y'] [CompactSpace Y'] [MeasurableSpace Y']
  [BorelSpace Y'] {T' : MetricFrame I' Y' 3} {σ : OpenPartialHomeomorph Y' Y}
  (h : T'.IsIdentification T σ) (hs : σ.source = univ) (ht : σ.target = univ)

private theorem exists_isComplexField {b : Completion (SmoothSection T.sliceForms) →L[ℝ]
      Completion (SmoothSection T.sliceForms)}
    (hb : ∃ hI : IsComplexField T.sliceForms (hessianSymbol ℝ)
      fun _ => (formI ℝ).toContinuousLinearMap, hI.IsLinearTerm T.isParallelSymbol_sliceForms b) :
    ∃ hI : IsComplexField T'.sliceForms (hessianSymbol ℝ)
      fun _ => (formI ℝ).toContinuousLinearMap, hI.IsLinearTerm T'.isParallelSymbol_sliceForms
        (termCongr ((isIdentification_sliceForms h).sectionEquiv hs ht) b) := by
  obtain ⟨hI, hb⟩ := hb
  have hI' : IsComplexField T'.sliceForms (hessianSymbol ℝ)
    fun _ => (formI ℝ).toContinuousLinearMap := hI.comp (isIdentification_sliceForms h) hs ht
  exact ⟨hI', (isIdentification_sliceForms h).isLinearTerm_termCongr T'.isParallelSymbol_sliceForms
    hI' (fun _ => rfl) hb⟩

private theorem formLine_eq (hs' : ((OpenPartialHomeomorph.refl ℝ).prod σ).source = univ)
    (ht' : ((OpenPartialHomeomorph.refl ℝ).prod σ).target = univ)
    (b : Completion (SmoothSection T.sliceForms) →L[ℝ] Completion (SmoothSection T.sliceForms)) :
    T'.formLine (.const ℝ (termCongr ((isIdentification_sliceForms h).sectionEquiv hs ht) b)) =
      (h.lineForms.toIsIdentification.lpEquiv (PiLp 2 fun _ : Fin 4 => ℝ) hs'
        ht').toContinuousLinearEquiv.toContinuousLinearMap ∘L T.formLine (.const ℝ b) ∘L
          (h.lineForms.jetEquiv hs' ht').toContinuousLinearEquiv.symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun K => ?_
  let a := (h.lineForms.jetEquiv hs' ht').toContinuousLinearEquiv
  have h1 := (isIdentification_sliceForms h).pathOperator_jetEquiv hs' ht' h.lineForms (hs := hs)
    (ht := ht) (γ := valueSymbol ℝ) (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := (consForm 3 ℝ).toContinuousLinearEquiv) (c := .const ℝ b)
    (c' := .const ℝ (termCongr ((isIdentification_sliceForms h).sectionEquiv hs ht) b))
    (fun _ => rfl) (a.symm K)
  exact (congrArg _ (a.apply_symm_apply K)).symm.trans h1

private theorem isInvertible_formLine
    {b : Completion (SmoothSection T.sliceForms) →L[ℝ] Completion (SmoothSection T.sliceForms)}
    (hb : (T.formLine (.const ℝ b)).IsInvertible) :
    (T'.formLine (.const ℝ
      (termCongr ((isIdentification_sliceForms h).sectionEquiv hs ht) b))).IsInvertible := by
  have hs' : ((OpenPartialHomeomorph.refl ℝ).prod σ).source = univ := by simp [hs]
  have ht' : ((OpenPartialHomeomorph.refl ℝ).prod σ).target = univ := by simp [ht]
  obtain ⟨e, he⟩ := hb
  rw [formLine_eq h hs ht hs' ht', ← he]
  exact ⟨((h.lineForms.jetEquiv hs' ht').toContinuousLinearEquiv.symm.trans e).trans
    (h.lineForms.toIsIdentification.lpEquiv _ hs' ht').toContinuousLinearEquiv, rfl⟩

/-- **Limits on forms** for another slice which is identified, for example for other gauges. -/
def FormTerm.pull (s : T.FormTerm) : T'.FormTerm :=
  ⟨termCongr ((isIdentification_sliceForms h).sectionEquiv hs ht) s.1,
    exists_isComplexField h hs ht s.2.1, isInvertible_formLine h hs ht s.2.2⟩

/-- Nothing changes along the identity. -/
theorem FormTerm.pull_refl (h : T.IsIdentification T (.refl Y)) (s : T.FormTerm) :
    s.pull h rfl rfl = s := Subtype.ext <| ContinuousLinearMap.ext fun x => by
  let U := (isIdentification_sliceForms h).sectionEquiv rfl rfl
  have hU (x : Completion (SmoothSection T.sliceForms)) : completionCongr U x = x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih v => exact (completionCongr_coe U v).trans (congrArg _ (DFunLike.ext _ _ fun _ => rfl))
  have h1 := termCongr_apply U s.1 x
  rwa [hU, hU] at h1

/-- **The operators** over the cylinders correspond. -/
theorem FormTerm.operator_pull (hs' : ((OpenPartialHomeomorph.refl ℝ).prod σ).source = univ)
    (ht' : ((OpenPartialHomeomorph.refl ℝ).prod σ).target = univ) (s : T.FormTerm) :
    (s.pull h hs ht).operator =
      (h.lineForms.toIsIdentification.lpEquiv (PiLp 2 fun _ : Fin 4 => ℝ) hs'
        ht').toContinuousLinearEquiv.toContinuousLinearMap ∘L s.operator ∘L
          (h.lineForms.jetEquiv hs' ht').toContinuousLinearEquiv.symm.toContinuousLinearMap :=
  formLine_eq h hs ht hs' ht' s.1

end MetricFrame

end FurtherProofs.InstantonKnot

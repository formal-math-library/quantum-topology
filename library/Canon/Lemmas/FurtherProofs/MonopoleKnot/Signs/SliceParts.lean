/-
Operators on forms and on spinors over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceLines

/-!
# Forms and spinors over a cylinder

Operators over a cylinder may act on forms and on spinors separately.  They are given by terms of
order zero on the forms and on the spinors of the slice.  We are interested in limits which are
complex linear and have invertible operators over the cylinder.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.pathOperator`: the operator over the cylinder over a
  slice, for one symbol and a path of terms.
* `FurtherProofs.InstantonKnot.MetricFrame.FormTerm`: limits on forms.
* `FurtherProofs.InstantonKnot.MetricFrame.formLines`: the operators on forms with two limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.SpinorTerm`: limits on spinors.
* `FurtherProofs.MonopoleKnot.SliceDatum.spinorLines`: the operators on spinors.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

namespace MetricBundle

variable {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {n : ℕ}

section Slice

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {T : MetricFrame I Y n}
  (F : MetricBundle T V) (F' : MetricBundle T.cylinder V') (γ : Fin (n + 1) → V' →L[ℝ] W)
  (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)

/-- The operator over the cylinder over a slice with the symbol `γ` and the slice terms `b`. -/
def pathOperator (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F'.jets →L[ℝ] Lp W 2 T.cylinder.volume :=
  F'.diracOperator γ (L'.compLpL 2 _ ∘L F.sliceTerm b ∘L L.compLpL 2 _)

/-- The operators over the cylinder over an end of the sign `ε` whose slice terms converge to `β₁`
towards the end and to `β₀` in the other direction. -/
def pathOperators (ε : ℝ)
    (β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    Set (F'.jets →L[ℝ] Lp W 2 T.cylinder.volume) :=
  {K | ∃ b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
    Tendsto (fun t => b (ε * t)) atBot (𝓝 β₀) ∧ Tendsto (fun t => b (ε * t)) atTop (𝓝 β₁) ∧
      K = F.pathOperator F' γ L L' b}

end Slice

section End

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {T : MetricFrame J M (n + 1)} {Ψ : T.End I} {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W}

/-- Operators over the cylinder over an end. -/
theorem lineOperator_eq (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.lineOperator F' γ L L' b = F.pathOperator F' γ L L' b := rfl

theorem lineOperators_eq (β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.lineOperators F' γ L L' β₀ β₁ = F.pathOperators F' γ L L' Ψ.sign β₀ β₁ := rfl

end End

end MetricBundle

namespace MetricFrame

section Forms

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (T : MetricFrame I Y 3)

/-- The functions and the one-forms on a slice. -/
def sliceForms : MetricBundle T (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) :=
  (MetricBundle.trivial T ℝ).prod (MetricBundle.trivial T ℝ).forms

/-- The one-forms over the cylinder. -/
def lineForms : MetricBundle T.cylinder (PiLp 2 fun _ : Fin 4 => ℝ) :=
  (MetricBundle.trivial T.cylinder ℝ).forms

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] in
theorem isParallelSymbol_sliceForms :
    IsParallelSymbol T.sliceForms T.sliceForms (hessianSymbol ℝ) :=
  isParallelSymbol_hessianSymbol (MetricBundle.trivial T ℝ)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] in
theorem isIdentification_lineForms (c : ℝ) :
    T.lineForms.IsIdentification T.lineForms (translate Y c) :=
  (T.isIdentification_translate c).trivial.forms

omit [MeasurableSpace E] [BorelSpace E] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] in
/-- One-forms over the cylinder are paths of functions and one-forms on the slice. -/
theorem isParallel_lineForms :
    IsParallel T.lineForms T.sliceForms.cylinder (consForm 3 ℝ).symm.toLinearEquiv.toLinearMap := by
  have h := (MetricBundle.trivial T ℝ).isParallel_consForm.symm
  rwa [MetricBundle.cylinder_trivial] at h

/-- The operator on forms over the cylinder with the slice terms `b`. -/
def formLine (b : ℝ →ᵇ Completion (SmoothSection T.sliceForms) →L[ℝ]
    Completion (SmoothSection T.sliceForms)) :
    T.lineForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.cylinder.volume :=
  T.sliceForms.pathOperator T.lineForms (valueSymbol ℝ)
    (consForm 3 ℝ).symm.toContinuousLinearEquiv (consForm 3 ℝ).toContinuousLinearEquiv b

/-- **Limits on forms**: complex linear terms of order zero for which the operator over the cylinder
is invertible. -/
def FormTerm : Type :=
  {β : Completion (SmoothSection T.sliceForms) →L[ℝ] Completion (SmoothSection T.sliceForms) //
    (∃ hI : IsComplexField T.sliceForms (hessianSymbol ℝ) fun _ => (formI ℝ).toContinuousLinearMap,
      hI.IsLinearTerm T.isParallelSymbol_sliceForms β) ∧ (T.formLine (.const ℝ β)).IsInvertible}

variable {T} in
/-- The operator over the cylinder at a limit. -/
def FormTerm.operator (s : T.FormTerm) :
    T.lineForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.cylinder.volume :=
  T.formLine (.const ℝ s.1)

/-- The operators on forms over the cylinder over an end of the sign `ε` whose terms tend to `s` and
to `t`. -/
def formLines (ε : ℝ) (s t : T.FormTerm) :
    Set (T.lineForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.cylinder.volume) :=
  T.sliceForms.pathOperators T.lineForms (valueSymbol ℝ)
    (consForm 3 ℝ).symm.toContinuousLinearEquiv (consForm 3 ℝ).toContinuousLinearEquiv ε s.1 t.1

end Forms

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {T : MetricFrame J M 4}

/-- One-forms over the cylinder over an end are cut into one-forms over two cylinders. -/
def End.formCuts (Ψ : T.End I) (a : ℝ) : Ioi (0 : ℝ) → Pieces Ψ.frame.lineForms.jets
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 Ψ.frame.cylinder.volume)
    (Ψ.frame.lineForms.jets × Ψ.frame.lineForms.jets)
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 Ψ.frame.cylinder.volume ×
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 Ψ.frame.cylinder.volume) :=
  End.laterPieces (PiLp 2 fun _ : Fin 4 => ℝ) Ψ.frame.isIdentification_lineForms a

end MetricFrame

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable (N : SliceDatum)

/-- The spinors on the slice. -/
def spinors : MetricBundle N.metric ℍ[ℝ] :=
  (sliceSpinors N.isLocalFrameOn N.contMDiff_field N.field_ne_zero).toMetricBundle

theorem isComplexField_sliceForms : IsComplexField N.metric.sliceForms (hessianSymbol ℝ)
    fun _ => (formI ℝ).toContinuousLinearMap :=
  N.isComplexField.of_isParallel (F' := N.metric.sliceForms) isParallel_lpInl isParallel_fstL
    (fun _ => rfl) (fun p => by simp [lpInl, prod_norm_eq_of_L2])
    (fun _ _ => ofLp_injective 2 (Prod.ext rfl (map_zero (phase Complex.I)).symm)) fun i p => by
      refine ((slicePairSymbol_apply i (lpInl _ _ p)).trans ?_).symm
      exact ofLp_injective 2 (Prod.ext rfl (map_zero (cliffordSymbol i.succ)))

theorem isComplexField_spinors : IsComplexField N.spinors (fun i : Fin 3 => cliffordSymbol i.succ)
    fun _ => (phase Complex.I).toContinuousLinearMap :=
  N.isComplexField.of_isParallel (F' := N.spinors) isParallel_lpInr isParallel_sndL
    (fun _ => rfl) (fun p => by simp [lpInr])
    (fun _ _ => ofLp_injective 2 (Prod.ext (map_zero (formI ℝ)).symm rfl)) fun i p => by
      refine ((slicePairSymbol_apply i (lpInr _ _ p)).trans ?_).symm
      exact ofLp_injective 2 (Prod.ext (map_zero (hessianSymbol ℝ i)) rfl)

/-- Spinors over the cylinder are paths of spinors on the slice. -/
theorem isParallel_plus : IsParallel N.spinc.plus N.spinors.cylinder
    (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).toLinearEquiv.toLinearMap where
  turn _ _ := rfl
  form _ i _ := Fin.cases rfl (fun _ => rfl) i

/-- The values of the Dirac operator over the cylinder are paths of spinors on the slice. -/
theorem isParallel_minus : IsParallel N.spinc.minus N.spinors.cylinder
    (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).toLinearEquiv.toLinearMap where
  turn hk p := (N.isParallel_plus.turn hk p).trans (by
    simpa [cliffordSymbol_apply, clifford_single_zero] using
      (N.spinc.isParallelSymbol_cliffordSymbol.isParallel_zero.turn hk p).symm)
  form hk i p := (N.isParallel_plus.form hk i p).trans (by
    simpa [cliffordSymbol_apply, clifford_single_zero] using
      (N.spinc.isParallelSymbol_cliffordSymbol.isParallel_zero.form hk i p).symm)

theorem isParallelSymbol_spinors :
    IsParallelSymbol N.spinors N.spinors fun i : Fin 3 => cliffordSymbol i.succ :=
  N.spinc.isParallelSymbol_cliffordSymbol.of_cylinder N.isParallel_plus N.isParallel_minus
    fun _ _ => rfl

/-- The operator on spinors over the cylinder with the slice terms `b`. -/
def spinorLine (b : ℝ →ᵇ Completion (SmoothSection N.spinors) →L[ℝ]
    Completion (SmoothSection N.spinors)) :
    N.spinc.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 N.metric.cylinder.volume :=
  N.spinors.pathOperator N.spinc.plus cliffordSymbol (.id ℝ ℍ[ℝ]) (.id ℝ ℍ[ℝ]) b

/-- **Limits on spinors**: complex linear terms of order zero for which the operator over the
cylinder is invertible. -/
def SpinorTerm : Type :=
  {β : Completion (SmoothSection N.spinors) →L[ℝ] Completion (SmoothSection N.spinors) //
    N.isComplexField_spinors.IsLinearTerm N.isParallelSymbol_spinors β ∧
      (N.spinorLine (.const ℝ β)).IsInvertible}

variable {N} in
/-- The operator over the cylinder at a limit. -/
def SpinorTerm.operator (s : N.SpinorTerm) :
    N.spinc.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 N.metric.cylinder.volume :=
  N.spinorLine (.const ℝ s.1)

/-- The operators on spinors over the cylinder over an end of the sign `ε` whose terms tend to `s`
and to `t`. -/
def spinorLines (ε : ℝ) (s t : N.SpinorTerm) :
    Set (N.spinc.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 N.metric.cylinder.volume) :=
  N.spinors.pathOperators N.spinc.plus cliffordSymbol (.id ℝ ℍ[ℝ]) (.id ℝ ℍ[ℝ]) ε s.1 t.1

/-- Spinors over the cylinder over an end of the sign `ε` are cut into spinors over two
cylinders. -/
def spinorCuts (ε : ℝ) (hε : ε * ε = 1) (a : ℝ) : Ioi (0 : ℝ) → Pieces N.spinc.plus.jets
    (Lp ℍ[ℝ] 2 N.metric.cylinder.volume) (N.spinc.plus.jets × N.spinc.plus.jets)
    (Lp ℍ[ℝ] 2 N.metric.cylinder.volume × Lp ℍ[ℝ] 2 N.metric.cylinder.volume) :=
  MetricFrame.End.laterPieces (Ψ := N.metric.cylinderEnd ε hε) ℍ[ℝ]
    (fun c => N.spinors.isIdentification_translate c) a

end SliceDatum

end FurtherProofs.MonopoleKnot

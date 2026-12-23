/-
The complex structures of forms and of spinors over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexCylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartComplex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumLines

/-!
# Complex structures of forms and spinors over a cylinder

The complex structure of the linearised Seiberg-Witten equations over a cylinder acts on one-forms
and on spinors separately.  Operators on forms or on spinors with two complex linear limits are
complex linear up to limits of operators of finite rank.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.formJetsI`,
  `FurtherProofs.InstantonKnot.MetricFrame.formLpI`: the complex structures of one-forms.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isAlmostComplex_of_mem_formLines`: operators on forms.
* `FurtherProofs.MonopoleKnot.SliceDatum.isAlmostComplex_of_mem_spinorLines`: operators on
  spinors.
* `FurtherProofs.MonopoleKnot.SliceDatum.prodJets_jetsI`: the complex structure acts on both.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp
open FurtherProofs.PropertyP (IsAlmostComplex)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {n : ℕ} {T : MetricFrame I Y n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W}
  {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

/-- Operators over the cylinder with complex linear limits. -/
private theorem isAlmostComplex_of_mem_pathOperators
    (hF' : ∀ c, F'.IsIdentification F' (translate Y c)) {A : F'.jets →L[ℝ] F'.jets}
    {y : V' →L[ℝ] V'} {y' : W →L[ℝ] W}
    (hA : ∀ u, F'.jetValue (A u) = y.compLpL 2 T.cylinder.volume (F'.jetValue u))
    (hAA : A ∘L A = -.id ℝ F'.jets)
    (hAA' : y'.compLpL 2 T.cylinder.volume ∘L y'.compLpL 2 T.cylinder.volume = -.id ℝ _)
    {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h₀ : F.pathOperator F' γ L L' (.const ℝ β₀) ∘L A =
      y'.compLpL 2 T.cylinder.volume ∘L F.pathOperator F' γ L L' (.const ℝ β₀))
    (h₁ : F.pathOperator F' γ L L' (.const ℝ β₁) ∘L A =
      y'.compLpL 2 T.cylinder.volume ∘L F.pathOperator F' γ L L' (.const ℝ β₁)) {ε : ℝ}
    (hε : ε * ε = 1) {K : F'.jets →L[ℝ] Lp W 2 T.cylinder.volume}
    (hK : K ∈ F.pathOperators F' γ L L' ε β₀ β₁) :
    IsAlmostComplex A (y'.compLpL 2 T.cylinder.volume) K := by
  borelize Y
  have h2 (u : F'.jets) : F'.jetValue (A u) =ᵐ[T.cylinder.volume] fun p => y (F'.jetValue u p) := by
    rw [hA]
    exact y.coeFn_compLpL _
  exact MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := T.cylinderEnd ε hε) hF'
    (Y := fun _ => y) (Y' := fun _ => y') h2 (fun f => y'.coeFn_compLpL f) hAA hAA' h₀ h₁ hK

end Path

/-- The complex structure of one-forms over a cylinder. -/
def lineI : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  (consForm 3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (formI ℝ).toContinuousLinearMap ∘L
      (consForm 3 ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem consForm_symm_lineI (p : PiLp 2 fun _ : Fin 4 => ℝ) :
    (consForm 3 ℝ).symm (lineI p) = formI ℝ ((consForm 3 ℝ).symm p) :=
  (consForm 3 ℝ).symm_apply_apply _

theorem lineI_lineI (p : PiLp 2 fun _ : Fin 4 => ℝ) : lineI (lineI p) = -p :=
  (consForm 3 ℝ).symm.injective <| by
    rw [consForm_symm_lineI, consForm_symm_lineI, formI_formI, map_neg]

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (T : MetricFrame I Y 3)

private theorem exists_formJetsI (hI : IsComplexField T.sliceForms (hessianSymbol ℝ)
    fun _ => (formI ℝ).toContinuousLinearMap) : ∃ A : T.lineForms.jets →L[ℝ] T.lineForms.jets,
      (∀ u, T.lineForms.jetValue (A u) =
        lineI.compLpL 2 T.cylinder.volume (T.lineForms.jetValue u)) ∧
      ∀ b, hI.IsLinearTerm T.isParallelSymbol_sliceForms b → ∀ u, T.formLine (.const ℝ b) (A u) =
        lineI.compLpL 2 T.cylinder.volume (T.formLine (.const ℝ b) u) := by
  have h1 (i : Fin 4) (p : PiLp 2 fun _ : Fin 4 => ℝ) : (consForm 3 ℝ).symm (valueSymbol ℝ i p) =
      cylinderSymbol (hessianSymbol ℝ) i ((consForm 3 ℝ).symm p) :=
    Fin.cases (by rw [valueSymbol_zero]; rfl) (fun i => consForm_symm_valueSymbol i p) i
  have h := hI.exists_jetMap (F' := T.lineForms)
    (γ := valueSymbol ℝ) (ρ := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (σ := (consForm 3 ℝ).symm.toContinuousLinearEquiv) (y' := lineI) (z := lineI)
    T.isParallelSymbol_sliceForms inner_hessianMap hessianMap_hessianMap T.isParallel_lineForms
    T.isParallel_lineForms.symm h1 consForm_symm_lineI consForm_symm_lineI
  exact h.imp fun A hA => ⟨hA.1, fun b hb => hA.2 (.const ℝ b) fun _ => hb⟩

open Classical in
/-- The complex structure of the one-forms of class `L²_1` over the cylinder.  It is zero if that of
the values does not keep smooth forms. -/
def formJetsI : T.lineForms.jets →L[ℝ] T.lineForms.jets :=
  if h : IsComplexField T.sliceForms (hessianSymbol ℝ) fun _ => (formI ℝ).toContinuousLinearMap then
    (T.exists_formJetsI h).choose else 0

/-- The complex structure of the square integrable one-forms over the cylinder. -/
def formLpI : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.cylinder.volume →L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.cylinder.volume := lineI.compLpL 2 T.cylinder.volume

variable {T} (hI : IsComplexField T.sliceForms (hessianSymbol ℝ)
  fun _ => (formI ℝ).toContinuousLinearMap)
include hI

theorem jetValue_formJetsI (u : T.lineForms.jets) :
    T.lineForms.jetValue (T.formJetsI u) = T.formLpI (T.lineForms.jetValue u) := by
  rw [formJetsI, dif_pos hI]
  exact (T.exists_formJetsI hI).choose_spec.1 u

/-- **The operators on forms** over the cylinder are complex linear if their terms are. -/
theorem formLine_comp_formJetsI {b : Completion (SmoothSection T.sliceForms) →L[ℝ]
    Completion (SmoothSection T.sliceForms)}
    (hb : hI.IsLinearTerm T.isParallelSymbol_sliceForms b) :
    T.formLine (.const ℝ b) ∘L T.formJetsI = T.formLpI ∘L T.formLine (.const ℝ b) := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [formJetsI, dif_pos hI]
  exact (T.exists_formJetsI hI).choose_spec.2 b hb u

omit hI [I.Boundaryless] [T2Space Y] [CompactSpace Y] in
theorem formLpI_comp_formLpI : T.formLpI ∘L T.formLpI = -.id ℝ _ :=
  ContinuousLinearMap.ext fun f => Lp.ext <| by
    have h := lineI.coeFn_compLpL (p := 2) (μ := T.cylinder.volume)
    filter_upwards [h (T.formLpI f), h f, Lp.coeFn_neg f] with x h1 h2 h3
    exact h1.trans ((congrArg lineI h2).trans ((lineI_lineI _).trans h3.symm))

theorem formJetsI_comp_formJetsI : T.formJetsI ∘L T.formJetsI = -.id ℝ T.lineForms.jets :=
  ContinuousLinearMap.ext fun u => T.lineForms.injective_jetValue <|
    ((jetValue_formJetsI hI _).trans (congrArg T.formLpI (jetValue_formJetsI hI u))).trans
      ((DFunLike.congr_fun formLpI_comp_formLpI _).trans (map_neg T.lineForms.jetValue u).symm)

omit hI in
/-- **Operators on forms with two limits** are complex linear up to limits of operators of finite
rank. -/
theorem isAlmostComplex_of_mem_formLines {ε : ℝ} (hε : ε * ε = 1) {s t : T.FormTerm}
    {K : T.lineForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.cylinder.volume}
    (hK : K ∈ T.formLines ε s t) : IsAlmostComplex T.formJetsI T.formLpI K := by
  obtain ⟨hI, hs⟩ := s.2.1
  obtain ⟨hI', ht⟩ := t.2.1
  exact isAlmostComplex_of_mem_pathOperators T.isIdentification_lineForms (jetValue_formJetsI hI)
    (formJetsI_comp_formJetsI hI) formLpI_comp_formLpI (formLine_comp_formJetsI hI hs)
    (formLine_comp_formJetsI hI' ht) hε hK

end MetricFrame

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {N : SliceDatum}

private theorem inner_cliffordSymbol (i : Fin 3) (p q : ℍ[ℝ]) :
    ⟪cliffordSymbol i.succ p, q⟫ = -⟪p, cliffordSymbol i.succ q⟫ := by
  have h := isDiracSymbol_cliffordSymbol.inner_add_inner i.succ 0 p q
  rw [if_neg (Fin.succ_ne_zero i)] at h
  simp only [cliffordSymbol_apply 0, clifford_single_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem cliffordSymbol_cliffordSymbol (i j : Fin 3) (p : ℍ[ℝ]) :
    cliffordSymbol i.succ (cliffordSymbol j.succ p) +
      cliffordSymbol j.succ (cliffordSymbol i.succ p) = (if i = j then (-2 : ℝ) else 0) • p := by
  refine ext_inner_right ℝ fun q => ?_
  have h := isDiracSymbol_cliffordSymbol.inner_add_inner i.succ j.succ p q
  rw [inner_add_left, inner_cliffordSymbol i (cliffordSymbol j.succ p),
    inner_cliffordSymbol j (cliffordSymbol i.succ p), real_inner_smul_left]
  simp only [Fin.succ_inj] at h
  split_ifs at h ⊢ <;> linarith

private theorem exists_jetMap (N : SliceDatum) :
    ∃ A : N.spinc.plus.jets →L[ℝ] N.spinc.plus.jets,
      (∀ u, N.spinc.plus.jetValue (A u) =
        spinorI N.metric.cylinder.volume (N.spinc.plus.jetValue u)) ∧
      ∀ b : ℝ →ᵇ _, (∀ t, N.isComplexField_spinors.IsLinearTerm N.isParallelSymbol_spinors (b t)) →
        ∀ u, N.spinorLine b (A u) = spinorI N.metric.cylinder.volume (N.spinorLine b u) := by
  have h := N.isComplexField_spinors.exists_jetMap (F' := N.spinc.plus) (γ := cliffordSymbol)
    (ρ := .refl ℝ ℍ[ℝ]) (σ := .refl ℝ ℍ[ℝ])
    (y' := (phase Complex.I).toContinuousLinearMap) (z := (phase Complex.I).toContinuousLinearMap)
    N.isParallelSymbol_spinors inner_cliffordSymbol cliffordSymbol_cliffordSymbol N.isParallel_plus
    N.isParallel_plus.symm (fun i p => Fin.cases (clifford_single_zero p) (fun _ => rfl) i)
    (fun _ => rfl) fun _ => rfl
  exact h

/-- **The operators on spinors** over the cylinder are complex linear if their terms are. -/
theorem spinorLine_comp_jetsI_of_forall {b : ℝ →ᵇ Completion (SmoothSection N.spinors) →L[ℝ]
    Completion (SmoothSection N.spinors)}
    (hb : ∀ t, N.isComplexField_spinors.IsLinearTerm N.isParallelSymbol_spinors (b t)) :
    N.spinorLine b ∘L N.spinc.jetsI = spinorI N.metric.cylinder.volume ∘L N.spinorLine b := by
  obtain ⟨A, hA, hA'⟩ := N.exists_jetMap
  have h1 : A = N.spinc.jetsI := ContinuousLinearMap.ext fun u =>
    N.spinc.plus.injective_jetValue ((hA u).trans (N.spinc.jetValue_jetsI u).symm)
  subst h1
  exact ContinuousLinearMap.ext (hA' b hb)

theorem spinorLine_comp_jetsI {b : Completion (SmoothSection N.spinors) →L[ℝ]
    Completion (SmoothSection N.spinors)}
    (hb : N.isComplexField_spinors.IsLinearTerm N.isParallelSymbol_spinors b) :
    N.spinorLine (.const ℝ b) ∘L N.spinc.jetsI =
      spinorI N.metric.cylinder.volume ∘L N.spinorLine (.const ℝ b) :=
  spinorLine_comp_jetsI_of_forall fun _ => hb

/-- **Operators on spinors with two limits** are complex linear up to limits of operators of finite
rank. -/
theorem isAlmostComplex_of_mem_spinorLines {ε : ℝ} (hε : ε * ε = 1) {s t : N.SpinorTerm}
    {K : N.spinc.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 N.metric.cylinder.volume}
    (hK : K ∈ N.spinorLines ε s t) :
    IsAlmostComplex N.spinc.jetsI (spinorI N.metric.cylinder.volume) K :=
  isAlmostComplex_of_mem_pathOperators (fun c => N.spinors.isIdentification_translate c)
    N.spinc.jetValue_jetsI N.spinc.jetsI_comp_jetsI (spinorI_comp_spinorI _)
    (spinorLine_comp_jetsI s.2.1) (spinorLine_comp_jetsI t.2.1) hε hK

theorem lpProd_lpI (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume (N.lpI f) =
      N.metric.formLpI.prodMap (spinorI N.metric.cylinder.volume)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume f) :=
  MetricBundle.lpProd_compLpL (fun _ => rfl) f

/-- The complex structure over the cylinder acts on forms and on spinors. -/
theorem prodJets_jetsI (u : N.spinc.pairs.jets) :
    MetricBundle.prodJets N.metric.lineForms N.spinc.plus (N.jetsI u) =
      N.metric.formJetsI.prodMap N.spinc.jetsI
        (MetricBundle.prodJets N.metric.lineForms N.spinc.plus u) := by
  have h1 := (congrArg (lpProd _ _ _) (jetValue_jetsI u)).trans
    (lpProd_lpI (N.spinc.pairs.jetValue u))
  refine Prod.ext (N.metric.lineForms.injective_jetValue ?_)
    (N.spinc.plus.injective_jetValue ?_)
  · refine (MetricBundle.jetValue_mapJets _ _).trans ((congrArg Prod.fst h1).trans ?_)
    refine Eq.trans ?_ (MetricFrame.jetValue_formJetsI N.isComplexField_sliceForms _).symm
    exact congrArg N.metric.formLpI (MetricBundle.jetValue_mapJets isParallel_fstL u).symm
  · refine (MetricBundle.jetValue_mapJets _ _).trans ((congrArg Prod.snd h1).trans ?_)
    refine Eq.trans ?_ (N.spinc.jetValue_jetsI _).symm
    exact congrArg (spinorI _) (MetricBundle.jetValue_mapJets isParallel_sndL u).symm

end FurtherProofs.MonopoleKnot.SliceDatum

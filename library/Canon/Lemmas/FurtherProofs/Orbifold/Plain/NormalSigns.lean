/-
Normal form of signs over closed three-manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NormalSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedNormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceTransposed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightedLabels
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Labels
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Signs

/-!
# Signs in normal form over manifolds and orbifolds

If a closed orbifold of dimension three with a bundle is a manifold with a bundle, then the signs in
normal form are the same.

## Main result

* `FurtherProofs.Orbifold.exists_isNormal_plainSigns`: **the signs of a manifold** are in normal
  form.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsMultiple IsOperatorClass Orients
  carried carried_symm_carried complexSigns corner corner_carried hull isInvertible_carried)
open FurtherProofs.PropertyP (FormSpace comp_mem_approximable mem_approximable_comp)

set_option maxSynthPendingDepth 3

attribute [local instance] plainSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : InstantonKnot.SliceDatum I} {v : (plainSlice N).UnitForm} {v₀ : N.UnitForm}
  (hv : v.toFun = v₀.toFun)

private theorem isOperatorClass_lines (hN : N.term.IsRegular)
    (s t : InstantonKnot.SliceDatum.Label v₀) : IsOperatorClass (N.lines (-1) s.term t.term) :=
  (InstantonKnot.SliceDatum.isGlueing_lines (ε := -1) (by norm_num)
    (InstantonKnot.SliceDatum.Label.isInvertible_line hN) 0 s s t).second

private theorem mem_lines (s t : SliceDatum.Label v)
    {K : (plainSlice N).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (plainSlice N).frame.cylinder.volume}
    (hK : K ∈ (plainSlice N).lines (-1) s.term t.term) :
    isPlain_cylinderBundle.formLp.toContinuousLinearMap ∘L K ∘L
      isPlain_cylinderBundle.formJets.symm.toContinuousLinearMap ∈
        N.lines (-1) (plainLabel hv s).term (plainLabel hv t).term := by
  rw [term_plainLabel, term_plainLabel]
  exact mem_lines_plainTerm hK

private theorem mem_hull (s t : SliceDatum.Label v)
    {K : (plainSlice N).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (plainSlice N).frame.cylinder.volume}
    (hK : K ∈ hull ((plainSlice N).lines (-1) s.term t.term)) :
    isPlain_cylinderBundle.formLp.toContinuousLinearMap ∘L K ∘L
      isPlain_cylinderBundle.formJets.symm.toContinuousLinearMap ∈
        hull (N.lines (-1) (plainLabel hv s).term (plainLabel hv t).term) := by
  obtain ⟨K₀, hK₀, h1⟩ := hK
  refine ⟨_, mem_lines hv s t hK₀, ?_⟩
  have h2 := comp_mem_approximable isPlain_cylinderBundle.formLp.toContinuousLinearMap
    (mem_approximable_comp h1 isPlain_cylinderBundle.formJets.symm.toContinuousLinearMap)
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub] at h2

include hv in
/-- **The complex signs** are the same. -/
private theorem isMultiple_complexSigns (C C' : SliceDatum.ComplexTerm v) :
    IsMultiple 1 ((plainSlice N).lines (-1) C.1 C'.1) (complexSigns v.jetStructure v.lpStructure)
      ((complexSigns v₀.jetStructure v₀.lpStructure).carried isPlain_cylinderBundle.formJets.symm
        isPlain_cylinderBundle.formLp.symm) := by
  intro p q S hS i
  have h1 := mem_lines hv (.inr C) (.inr C') hS
  have h2 := InstantonKnot.isMultiple_complexSigns (J := v₀.jetStructure) (J' := v₀.lpStructure)
    (K := v.jetStructure) (K' := v.lpStructure) (a := isPlain_cylinderBundle.formJets.symm)
    (b := isPlain_cylinderBundle.formLp.symm)
    (𝒟 := N.lines (-1) (plainLabel hv (.inr C)).term (plainLabel hv (.inr C')).term)
    v₀.jetStructure_comp_self v₀.lpStructure_comp_self (fun u => ?_) (fun w => ?_) (fun T hT => ?_)
    (carried isPlain_cylinderBundle.formJets isPlain_cylinderBundle.formLp S)
    (by rw [corner_carried]; exact h1) (isInvertible_carried i)
  · rw [one_mul] at h2 ⊢
    refine h2.symm.trans (congrArg (fun S => complexSigns v.jetStructure v.lpStructure S) ?_)
    exact carried_symm_carried S
  · rw [ContinuousLinearEquiv.symm_apply_eq, ← jetStructure_formJets hv,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [ContinuousLinearEquiv.symm_apply_eq, ← lpStructure_formLp hv,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [InstantonKnot.SliceDatum.lines_neg] at hT
    exact InstantonKnot.SliceDatum.isAlmostComplex_of_mem_lines_one hT

/-- The signs of a connection with given limits. -/
private theorem sign_plainSigns (o : N.Signs) (B B' : {B // (plainSlice N).term.IsCritical B})
    {A : ℝ × N.Slice → FormSpace}
    (hA : A ∈ (plainSlice N).cylinder.withLimits (SliceDatum.limits ⟦B⟧ ⟦B'⟧))
    (hA' : A ∈ N.cylinder.withLimits (InstantonKnot.SliceDatum.limits
      ⟦⟨B.1, isCritical_plainSlice.1 B.2⟩⟧ ⟦⟨B'.1, isCritical_plainSlice.1 B'.2⟩⟧)) {p q : ℕ}
    (S : (plainSlice N).bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (plainSlice N).frame.cylinder.volume × (Fin q → ℝ)) :
    (plainSigns o (SliceDatum.limits ⟦B⟧ ⟦B'⟧)).sign ⟨((), A), hA⟩ S =
      (o (InstantonKnot.SliceDatum.limits ⟦⟨B.1, isCritical_plainSlice.1 B.2⟩⟧
        ⟦⟨B'.1, isCritical_plainSlice.1 B'.2⟩⟧)).sign ⟨((), A), hA'⟩
          (carried isPlain_cylinderBundle.formJets isPlain_cylinderBundle.formLp S) := by
  have key {x y : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass}
      (hxy : x = y) (hx : A ∈ N.cylinder.withLimits x) (hy : A ∈ N.cylinder.withLimits y) :
      (o x).sign ⟨((), A), hx⟩
        (carried isPlain_cylinderBundle.formJets isPlain_cylinderBundle.formLp S) =
        (o y).sign ⟨((), A), hy⟩
          (carried isPlain_cylinderBundle.formJets isPlain_cylinderBundle.formLp S) := by
    subst hxy
    rfl
  exact key (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) _ _

attribute [local instance] plainAction in
/-- **The signs of a closed three-manifold** are in normal form over the orbifold, too. -/
theorem exists_isNormal_plainSigns {N : InstantonKnot.FloerSlice}
    {v : (plainSlice N.datum).UnitForm} (hv : v.toFun = N.unitForm.toFun) {o : N.datum.Signs}
    {σ : InstantonKnot.SliceDatum.Label N.unitForm → InstantonKnot.SliceDatum.Label N.unitForm →
      BorderFunction N.datum.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume)} (h : N.IsNormal o σ) :
    ∃ σ', SliceDatum.IsNormal v (plainSigns o) σ' := by
  refine ⟨fun s t => (σ (plainLabel hv s) (plainLabel hv t)).carried
    isPlain_cylinderBundle.formJets.symm isPlain_cylinderBundle.formLp.symm, ?_, fun s t => ?_,
    fun B B' A hA hAB p q S hS i => ?_⟩
  · refine h.isNormalLine.carried (isOperatorClass_lines N.isRegular)
      (fun i j => isCarried_cuts _ _ _) (fun s t _ => mem_lines hv s t) (φ := plainGauge)
      (smul_plainLabel hv) (fun g => (conjugate_plainGauge g).1)
      (fun g => (conjugate_plainGauge g).2) ?_ ?_
    · rintro _ ⟨C, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨C, rfl⟩ _ ⟨C', rfl⟩
      exact isMultiple_complexSigns hv C C'
  · have h1 := (h.orients (plainLabel hv s) (plainLabel hv t)).carried
      (a := isPlain_cylinderBundle.formJets.symm) (b := isPlain_cylinderBundle.formLp.symm)
      (isOperatorClass_lines N.isRegular _ _).hull
    exact ⟨fun hS hS' => h1.mul_eq_sign (mem_hull hv s t hS) (mem_hull hv s t hS')⟩
  · have hW := SliceDatum.isPlain_cylinder N.datum
    have h1 : A ∈ N.datum.cylinder.withLimits (InstantonKnot.SliceDatum.limits
        ⟦⟨B.1, isCritical_plainSlice.1 B.2⟩⟧ ⟦⟨B'.1, isCritical_plainSlice.1 B'.2⟩⟧) := by
      refine (congrArg N.datum.cylinder.withLimits (funext ?_)).subset
        ((hW.withLimits_eq isPlain_cylinderBundle _).subset hA)
      exact Sum.rec (fun _ => rfl) fun _ => rfl
    refine (sign_plainSigns o B B' hA h1 S).trans (h.sign_eq _ _ h1 ?_ ?_ (isInvertible_carried i))
    · refine (congrArg N.datum.cylinder.near (funext ?_)).subset
        ((hW.near_eq isPlain_cylinderBundle _).subset hAB)
      exact Sum.rec (fun _ => rfl) fun _ => rfl
    · exact InstantonKnot.Orientation.corner_carried_eq
        (D := fun _ : Unit =>
          (((plainSlice N.datum).family Unit).problem fun _ _ => ()).fieldOperator ((), A))
        (D' := fun _ : Unit => ((N.datum.family Unit).problem fun _ _ => ()).fieldOperator ((), A))
        (z := ()) (z' := ()) (isPlain_sliceFamily.fieldOperator_apply isPlain_cylinderBundle) hS

end FurtherProofs.Orbifold

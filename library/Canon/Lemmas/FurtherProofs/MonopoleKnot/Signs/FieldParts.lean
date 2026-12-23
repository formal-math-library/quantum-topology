/-
Forms and spinors for a field of complex structures on forms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexStructures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldCylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceComplex

/-!
# Forms and spinors for a field of complex structures

A field of complex structures on the functions and one-forms of a slice acts on the fields over the
cylinder, together with the complex structure of spinors.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.fieldI G`: the structure on the fibres.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.line_comp_fieldJetsI`
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFormStructure`
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

variable {N : SliceDatum} {G : N.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
  WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}

variable (G) in
/-- The complex structure `G` on a one-form and a spinor over the cylinder. -/
def fieldI (y : N.Slice) : PairSpace →L[ℝ] PairSpace :=
  slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L structureOf G y ∘L
    slicePair.toContinuousLinearEquiv.toContinuousLinearMap

variable (hG : IsComplexField N.pairs slicePairSymbol (structureOf G))

theorem coeFn_fieldLpI (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    fieldLpI hG f =ᵐ[N.metric.cylinder.volume] fun p => fieldI G p.2 (f p) :=
  coeFn_compLpL_conj hG.coeFn_lpI f

theorem coeFn_jetValue_fieldJetsI (K : N.spinc.pairs.jets) :
    N.spinc.pairs.jetValue (fieldJetsI hG K) =ᵐ[N.metric.cylinder.volume] fun p =>
      fieldI G p.2 (N.spinc.pairs.jetValue K p) := by
  have h1 := hG.coeFn_jetValue_jetsI (N.pairJets K)
  rw [jetValue_pairJets] at h1
  refine ae_eq_of_compLpL (ρ := slicePair.toContinuousLinearEquiv)
    (Y := fun p : ℝ × N.Slice => structureOf G p.2) ?_ h1
  exact (jetValue_pairJets _).symm.trans (congrArg N.pairs.cylinder.jetValue
    (N.pairJets.apply_symm_apply _))

/-- **The operators over the cylinder** are complex linear if their terms are. -/
theorem line_comp_fieldJetsI {b : ℝ →ᵇ N.ZeroTerm}
    (hb : ∀ t, hG.IsLinearTerm N.isParallelSymbol_slicePairSymbol (b t)) :
    N.line b ∘L fieldJetsI hG = fieldLpI hG ∘L N.line b :=
  comp_conj (evolution_pairJets b) (hG.evolution_jetsI N.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hb)

include hG in
theorem fieldI_fieldI (y : N.Slice) (p : PairSpace) : fieldI G y (fieldI G y p) = -p :=
  slicePair.injective <| by
    have h (p : PairSpace) : slicePair (fieldI G y p) = structureOf G y (slicePair p) :=
      slicePair.apply_symm_apply _
    rw [h, h, hG.apply_apply, map_neg]

theorem fieldLpI_comp_fieldLpI : fieldLpI hG ∘L fieldLpI hG = -.id ℝ _ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_fieldLpI hG (fieldLpI hG f), coeFn_fieldLpI hG f, Lp.coeFn_neg f]
    with p h1 h2 h3
  exact h1.trans ((congrArg (fieldI G p.2) h2).trans ((fieldI_fieldI hG _ _).trans h3.symm))

theorem jetValue_fieldJetsI (K : N.spinc.pairs.jets) :
    N.spinc.pairs.jetValue (fieldJetsI hG K) = fieldLpI hG (N.spinc.pairs.jetValue K) :=
  Lp.ext ((coeFn_jetValue_fieldJetsI hG K).trans (coeFn_fieldLpI hG _).symm)

theorem fieldJetsI_comp_fieldJetsI :
    fieldJetsI hG ∘L fieldJetsI hG = -.id ℝ N.spinc.pairs.jets := by
  refine ContinuousLinearMap.ext fun K => N.spinc.pairs.injective_jetValue ?_
  exact (jetValue_fieldJetsI hG _).trans ((congrArg (fieldLpI hG) (jetValue_fieldJetsI hG K)).trans
    ((DFunLike.congr_fun (fieldLpI_comp_fieldLpI hG) _).trans
      (map_neg N.spinc.pairs.jetValue K).symm))

include hG in
/-- The complex structure of the functions and one-forms on the slice. -/
theorem isComplexField_forms : IsComplexField N.metric.sliceForms (hessianSymbol ℝ) G :=
  hG.of_isParallel (F' := N.metric.sliceForms) isParallel_lpInl isParallel_fstL
    (fun _ => rfl) (fun p => by simp [lpInl, prod_norm_eq_of_L2])
    (fun _ _ => ofLp_injective 2 (Prod.ext rfl (map_zero (phase Complex.I)).symm)) fun i p => by
      refine ((slicePairSymbol_apply i (lpInl _ _ p)).trans ?_).symm
      exact ofLp_injective 2 (Prod.ext rfl (map_zero (cliffordSymbol i.succ)))

include hG in
/-- **Limits on forms exist.** -/
theorem exists_formTerm : ∃ b, (isComplexField_forms hG).IsLinearTerm
    N.metric.isParallelSymbol_sliceForms b ∧ (N.metric.formLine (.const ℝ b)).IsInvertible :=
  exists_isInvertible_pathOperator (σ := (consForm 3 ℝ).symm) (isComplexField_forms hG)
    isDiracSymbol_valueSymbol (fun p => by rw [valueSymbol_zero])
    N.metric.isParallelSymbol_sliceForms consForm_symm_valueSymbol N.metric.isParallel_lineForms

variable (G) in
/-- The complex structure `G` on a one-form over the cylinder. -/
def formFieldI (y : N.Slice) : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  (consForm 3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L G y ∘L
    (consForm 3 ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

include hG in
theorem formFieldI_formFieldI (y : N.Slice) (p : PiLp 2 fun _ : Fin 4 => ℝ) :
    formFieldI G y (formFieldI G y p) = -p :=
  (consForm 3 ℝ).symm.injective <| by
    have h (p : PiLp 2 fun _ : Fin 4 => ℝ) :
        (consForm 3 ℝ).symm (formFieldI G y p) = G y ((consForm 3 ℝ).symm p) :=
      (consForm 3 ℝ).symm_apply_apply _
    rw [h, h, (isComplexField_forms hG).apply_apply, map_neg]

/-- The complex structure of square integrable fields acts on forms and on spinors. -/
private theorem lpProd_fieldLpI {K : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume}
    (hK : ∀ f, K f =ᵐ[N.metric.cylinder.volume] fun p => formFieldI G p.2 (f p))
    (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume (fieldLpI hG f) =
      K.prodMap (spinorI N.metric.cylinder.volume)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume f) := by
  have h1 := coeFn_fieldLpI hG f
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · have h2 := (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).coeFn_compLpL (p := 2)
      (μ := N.metric.cylinder.volume)
    filter_upwards [h1, h2 (fieldLpI hG f), h2 f, hK ((fstL 2 ℝ _ ℍ[ℝ]).compLpL 2 _ f)]
      with p h1 h2 h3 h4
    refine h2.trans (Eq.trans ?_ (h4.trans (congrArg (formFieldI G p.2) h3)).symm)
    exact congrArg (fstL 2 ℝ _ ℍ[ℝ]) h1
  · have h2 := (sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).coeFn_compLpL (p := 2)
      (μ := N.metric.cylinder.volume)
    have h3 := (phase Complex.I).toContinuousLinearMap.coeFn_compLpL (p := 2)
      ((sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).compLpL 2 N.metric.cylinder.volume f)
    filter_upwards [h1, h2 (fieldLpI hG f), h2 f, h3] with p h1 h2 h3 h4
    refine h2.trans (Eq.trans ?_ (h4.trans (congrArg (phase Complex.I) h3)).symm)
    exact congrArg (sndL 2 ℝ _ ℍ[ℝ]) h1

/-- The complex structures `J` and `K` of one-forms over the cylinder belong to the field `G`. -/
structure IsFormStructure (J : N.metric.lineForms.jets →L[ℝ] N.metric.lineForms.jets)
    (K : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume) : Prop where
  coeFn_jetValue (u : N.metric.lineForms.jets) : N.metric.lineForms.jetValue (J u)
    =ᵐ[N.metric.cylinder.volume] fun p => formFieldI G p.2 (N.metric.lineForms.jetValue u p)
  coeFn (f : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume) :
    K f =ᵐ[N.metric.cylinder.volume] fun p => formFieldI G p.2 (f p)
  jets_comp_jets : J ∘L J = -.id ℝ _
  lp_comp_lp : K ∘L K = -.id ℝ _
  line_comp {b : Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
      Completion (SmoothSection N.metric.sliceForms)} :
    (isComplexField_forms hG).IsLinearTerm N.metric.isParallelSymbol_sliceForms b →
      N.metric.formLine (.const ℝ b) ∘L J = K ∘L N.metric.formLine (.const ℝ b)
  prodJets_apply (u : N.spinc.pairs.jets) :
    prodJets N.metric.lineForms N.spinc.plus (fieldJetsI hG u) =
      J.prodMap N.spinc.jetsI (prodJets N.metric.lineForms N.spinc.plus u)
  lpProd_apply (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume (fieldLpI hG f) =
      K.prodMap (spinorI N.metric.cylinder.volume)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume f)

/-- **The complex structure of one-forms** over the cylinder exists. -/
theorem exists_isFormStructure : ∃ J K, IsFormStructure hG J K := by
  have h1 (i : Fin 4) (p : PiLp 2 fun _ : Fin 4 => ℝ) : (consForm 3 ℝ).symm (valueSymbol ℝ i p) =
      cylinderSymbol (hessianSymbol ℝ) i ((consForm 3 ℝ).symm p) :=
    Fin.cases (by rw [valueSymbol_zero]; rfl) (fun i => consForm_symm_valueSymbol i p) i
  have h := (isComplexField_forms hG).exists_lineStructure (F' := N.metric.lineForms)
    (γ := valueSymbol ℝ) (ρ := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (σ := (consForm 3 ℝ).symm.toContinuousLinearEquiv) N.metric.isParallelSymbol_sliceForms
    inner_hessianMap hessianMap_hessianMap N.metric.isParallel_lineForms
    N.metric.isParallel_lineForms.symm h1
  obtain ⟨J, K, hJ, hK, h⟩ := h
  have h2 (u) : N.metric.lineForms.jetValue (J u) = K (N.metric.lineForms.jetValue u) :=
    Lp.ext ((hJ u).trans (hK _).symm)
  have h3 : K ∘L K = -.id ℝ _ := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [hK (K f), hK f, Lp.coeFn_neg f] with p h1 h2 h3
    exact h1.trans ((congrArg (formFieldI G p.2) h2).trans
      ((formFieldI_formFieldI hG _ _).trans h3.symm))
  refine ⟨J, K, hJ, hK, ContinuousLinearMap.ext fun u => N.metric.lineForms.injective_jetValue ?_,
    h3, h _, fun u => ?_, lpProd_fieldLpI hG hK⟩
  · exact (h2 _).trans ((congrArg K (h2 u)).trans ((DFunLike.congr_fun h3 _).trans
      (map_neg N.metric.lineForms.jetValue u).symm))
  have h4 := (congrArg (lpProd _ _ _) (jetValue_fieldJetsI hG u)).trans
    (lpProd_fieldLpI hG hK (N.spinc.pairs.jetValue u))
  refine Prod.ext (N.metric.lineForms.injective_jetValue ?_)
    (N.spinc.plus.injective_jetValue ?_)
  · refine (jetValue_mapJets _ _).trans ((congrArg Prod.fst h4).trans (Eq.trans ?_ (h2 _).symm))
    exact congrArg K (jetValue_mapJets isParallel_fstL u).symm
  · refine (jetValue_mapJets _ _).trans ((congrArg Prod.snd h4).trans ?_)
    refine Eq.trans ?_ (N.spinc.jetValue_jetsI _).symm
    exact congrArg (spinorI _) (jetValue_mapJets isParallel_sndL u).symm

end FurtherProofs.MonopoleKnot.SliceDatum

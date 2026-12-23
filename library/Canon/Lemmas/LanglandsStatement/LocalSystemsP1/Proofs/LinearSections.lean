import Canon.Lemmas.InfinityCat.RelativeNerveSectionsKernel
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.LinearSectionsEvaluation

/-!
# Sections of a crystal over a chart are connected

A simplicial crystal on the points with sheets is the fibre over zero of the derivative on its
series, and sections of series are its value at a chart sheet.  So if there loops bound and
vertices are joined, the sections of the crystal are connected.  This holds in particular for the
tensor product of a crystal of modules, such as an adjoint bundle with connection on a chart with
an étale coordinate, with a simplicial module that vanishes below dimension two, and for the
coefficients `z.alg ⊗ P`.

## Main results

* `LanglandsStatement.FormalLine.exists_comp_eq_crystalSections`
* `LanglandsStatement.FormalLine.exists_comp_eq_crystalSections_of_subsingleton`
* `LanglandsStatement.FormalLine.subsingleton_π₀_tensorSections`
* `LanglandsStatement.FormalLine.exists_comp_eq_coefficientSections_of_subsingleton`
-/

noncomputable section

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Monadicity
open scoped TensorProduct

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine
open Export (relativeNerve)

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)} {t : SheetsOf J}

section Crystal

variable {V : SheetsOf J ⥤ SimplicialObject AddCommGrpCat.{u + 1}}
  [∀ (z : SheetsOf J) (n : SimplexCategoryᵒᵖ), Module (sheetAlg z) ((V.obj z).obj n)]

attribute [local instance] ratModule

/-- **Sections of a crystal are connected** when at a chart sheet vertices are joined and loops
bound. -/
theorem exists_comp_eq_crystalSections (hV : IsThickeningCrystal hQ V) (ht : IsChartSheet t hQ)
    (h₁ : ∀ a : (∂Δ[1] : SSet.{u + 1}) ⟶ (V ⋙ underlyingSSet).obj t, ∃ τ, ∂Δ[1].ι ≫ τ = a)
    (h₂ : ∀ a : (∂Δ[2] : SSet.{u + 1}) ⟶ (V ⋙ underlyingSSet).obj t, ∃ τ, ∂Δ[2].ι ≫ τ = a)
    (a : (∂Δ[1] : SSet.{u + 1}) ⟶
      mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj (V ⋙ underlyingSSet))) :
    ∃ τ, ∂Δ[1].ι ≫ τ = a := by
  choose p hp using ht.exists_hom
  let c : V ⋙ underlyingSSet ⟶ seriesGroup hV ⋙ underlyingSSet :=
    Functor.whiskerRight (constantSeries hV) underlyingSSet
  let d : seriesGroup hV ⋙ underlyingSSet ⟶ seriesGroup hV ⋙ underlyingSSet :=
    Functor.whiskerRight (derivativeSeries hV) underlyingSSet
  refine RelativeNerve.exists_comp_eq_kernelSections c d ?_ ?_ (kanComplex_seriesDiagram hV)
    (fun z => fibration_derivativeSeries hV z) ?_
    (fun a => exists_comp_eq_seriesSections hV t hp ht.hom_ext _ h₁ a)
    (fun a => exists_comp_eq_seriesSections hV t hp ht.hom_ext _ h₂ a) a
  · intro z n (x : ℕ → (V.obj z).obj n) (g : (V.obj z).obj n) h
    exact ⟨x 0, (eq_const_of_deriv_eq_zero (B := sheetAlg z) x (h.trans (deriv_const (B := sheetAlg z) g))).symm⟩
  · intro z n (g : (V.obj z).obj n) (g' : (V.obj z).obj n)
    exact (deriv_const (B := sheetAlg z) g).trans (deriv_const (B := sheetAlg z) g').symm
  · intro z n (g : (V.obj z).obj n) (g' : (V.obj z).obj n) h
    have h0 : (if (0 : ℕ) = 0 then g else 0) = if (0 : ℕ) = 0 then g' else 0 := congrFun h 0
    exact (if_pos rfl).symm.trans (h0.trans (if_pos rfl))

/-- **Sections of a crystal with nothing below dimension two at a chart sheet are connected.** -/
theorem exists_comp_eq_crystalSections_of_subsingleton (hV : IsThickeningCrystal hQ V)
    (ht : IsChartSheet t hQ) [Subsingleton ((V.obj t).obj (op ⦋0⦌))]
    [Subsingleton ((V.obj t).obj (op ⦋1⦌))]
    (a : (∂Δ[1] : SSet.{u + 1}) ⟶
      mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj (V ⋙ underlyingSSet))) :
    ∃ σ, ∂Δ[1].ι ≫ σ = a := by
  let X := (V ⋙ underlyingSSet).obj t
  have : Subsingleton (X.obj (op ⦋0⦌)) := inferInstanceAs (Subsingleton ((V.obj t).obj (op ⦋0⦌)))
  have : Subsingleton (X.obj (op ⦋1⦌)) := inferInstanceAs (Subsingleton ((V.obj t).obj (op ⦋1⦌)))
  refine exists_comp_eq_crystalSections hV ht
    (fun b => (boundary_one_extension_iff b).2 ⟨Edge.mk (X.σ 0 (b.app _ (boundaryVertex 0 0)))
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩)
    (fun b => (boundary_two_extension_iff b).2 ⟨Edge.CompStruct.mk
      (X.σ 0 (boundaryTwoEdge₀₁ b).edge) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩) a

/-- The sections of a crystal with nothing below dimension two at a chart sheet have at most one
component. -/
theorem subsingleton_π₀_crystalSections (hV : IsThickeningCrystal hQ V) (ht : IsChartSheet t hQ)
    [Subsingleton ((V.obj t).obj (op ⦋0⦌))] [Subsingleton ((V.obj t).obj (op ⦋1⦌))] :
    Subsingleton (SSet.π₀
      (mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj (V ⋙ underlyingSSet)))) := by
  refine ⟨fun a b => ?_⟩
  induction a with | mk x => ?_
  induction b with | mk y => ?_
  obtain ⟨e, rfl, rfl⟩ : ∃ e : (∂Δ[1] : SSet.{u + 1}) ⟶ _,
      e.app _ (boundaryVertex 0 0) = x ∧ e.app _ (boundaryVertex 0 1) = y :=
    exists_boundary_one x y
  obtain ⟨σ, hσ⟩ := exists_comp_eq_crystalSections_of_subsingleton hV ht e
  obtain ⟨E⟩ := (boundary_one_extension_iff e).1 ⟨σ, hσ⟩
  exact SSet.π₀.sound E

end Crystal

/-- **The second cohomology of a crystal of modules on a chart vanishes**: the sections of its
tensor product with a simplicial module that vanishes below dimension two are connected. -/
theorem subsingleton_π₀_tensorSections {C : Type u} [CommRing C]
    {E : SheetsOf J ⥤ ModuleCat.{u} C} [∀ z, Module (sheetAlg z) (E.obj z)]
    [∀ z, SMulCommClass C (sheetAlg z) (E.obj z)] (P : SimplicialObject (ModuleCat.{u + 1} C))
    (hE : IsModuleCrystal hQ (fun z => E.obj z) fun _ _ f => (E.map f).hom.toAddMonoidHom)
    (ht : IsChartSheet t hQ) [Subsingleton (P.obj (op ⦋0⦌))] [Subsingleton (P.obj (op ⦋1⦌))] :
    Subsingleton (SSet.π₀ (mapOver (𝟙 (nerve (SheetsOf J)))
      (Export.relativeNerve.proj (tensorGroup E P ⋙ underlyingSSet)))) := by
  have h (n : SimplexCategoryᵒᵖ) [Subsingleton (P.obj n)] :
      Subsingleton (((tensorGroup E P).obj t).obj n) :=
    inferInstanceAs (Subsingleton (E.obj t ⊗[C] P.obj n))
  have := h (op ⦋0⦌)
  have := h (op ⦋1⦌)
  exact subsingleton_π₀_crystalSections (hE.isThickeningCrystal_tensorGroup P) ht

/-- The coefficients `z.alg ⊗ P` on the points with sheets. -/
abbrev coefficientDiagram (J : Q.FullSubcategory ⥤ Type u)
    (P : SimplicialObject (ModuleCat.{u + 1} k)) : SheetsOf J ⥤ SSet.{u + 1} :=
  sheetsIncl J ⋙ coefficientGroup P ⋙ underlyingSSet

omit [Algebra ℚ k] in
/-- The coefficients are Kan complexes. -/
theorem kanComplex_coefficientDiagram (J : Q.FullSubcategory ⥤ Type u)
    (P : SimplicialObject (ModuleCat.{u + 1} k)) (z : SheetsOf J) :
    KanComplex ((coefficientDiagram J P).obj z) :=
  DerivedGeometry.kanComplex_simplicialAddCommGrp _

/-- **Sections of coefficients with nothing below dimension two are connected.** -/
theorem exists_comp_eq_coefficientSections_of_subsingleton
    (P : SimplicialObject (ModuleCat.{u + 1} k)) (ht : IsChartSheet t hQ)
    [Subsingleton (P.obj (op ⦋0⦌))] [Subsingleton (P.obj (op ⦋1⦌))]
    (a : (∂Δ[1] : SSet.{u + 1}) ⟶
      mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj (coefficientDiagram J P))) :
    ∃ σ, ∂Δ[1].ι ≫ σ = a := by
  have h (n : SimplexCategoryᵒᵖ) [Subsingleton (P.obj n)] :
      Subsingleton (((tensorGroup (sheetsIncl J ⋙ algebraModules k) P).obj t).obj n) :=
    inferInstanceAs (Subsingleton ((sheetAlg t) ⊗[k] P.obj n))
  have := h (op ⦋0⦌)
  have := h (op ⦋1⦌)
  exact exists_comp_eq_crystalSections_of_subsingleton
    (isThickeningCrystal_coefficientGroup P) ht a

end LanglandsStatement.FormalLine

end

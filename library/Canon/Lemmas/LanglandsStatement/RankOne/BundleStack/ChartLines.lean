import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.ChartValues
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.FamilyLines

/-!
# Line bundles on a curve are lines on its charts

The inverse images of a line bundle on a curve over an algebra `R` at the two charts and at their
overlap are its modules of sections.  So maps of these lines that commute with restriction are maps
of line bundles, and lines on the charts that agree on the overlap come from a line bundle.

## Main results

* `LanglandsStatement.exists_map_chartLines`
* `LanglandsStatement.exists_chartLines_iso`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsStatement.RankOne (curveChartFamily)

noncomputable section

namespace LanglandsStatement

section Algebras

variable {k : Type u} [Field k] (C : TwoChartCurve k) {R R' : CommAlgCat.{u} k}

/-- Restriction from the first chart over an algebra. -/
theorem tensor_map_res₀ {f : R ⟶ R} (hf : f = 𝟙 R) :
    (tensor (CommAlgCat.{u} k)).map ((f, CommAlgCat.ofHom C.i₀) :
      (R, CommAlgCat.of k C.A₀) ⟶ (R, CommAlgCat.of k C.A)) =
      CommAlgCat.ofHom ((C.res₀ R).restrictScalars k) := by
  subst hf
  rfl

/-- Restriction from the second chart over an algebra. -/
theorem tensor_map_res₁ {f : R ⟶ R} (hf : f = 𝟙 R) :
    (tensor (CommAlgCat.{u} k)).map ((f, CommAlgCat.ofHom C.i₁) :
      (R, CommAlgCat.of k C.A₁) ⟶ (R, CommAlgCat.of k C.A)) =
      CommAlgCat.ofHom ((C.res₁ R).restrictScalars k) := by
  subst hf
  rfl

end Algebras

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) (E : (picardPrestack X).obj)

open TwoChartLines

/-- The lines at the charts lie over the tensor products. -/
theorem forget_map_chartLines {d e : (picardPrestack X).obj × CoverVertex.{u}} (f : d ⟶ e) :
    (LinePoint.forget k).map ((chartLines C).map f) = (pairAlgebras (coverPoints C)).map f :=
  ClassicalPrestack.map_pushedMap (V := picardPrestack X) _ _ _ _ f

/-- The sections over the first chart are the line there. -/
def chartIso₀ : first (chartBundle C E) ≅ (chartLines C).obj (E, .first) :=
  LinePoint.isoOfEquiv (chartValue₀ C E) (chartValue₀_smul C)

/-- The sections over the second chart are the line there. -/
def chartIso₁ : second (chartBundle C E) ≅ (chartLines C).obj (E, .second) :=
  LinePoint.isoOfEquiv (chartValue₁ C E) (chartValue₁_smul C)

/-- The sections over the overlap are the line there. -/
def chartIso : overlap (chartBundle C E) ≅ (chartLines C).obj (E, .overlap) :=
  LinePoint.isoOfEquiv (chartValue C E) (chartValue_smul C)

/-- Restriction from the first chart is that of lines. -/
theorem fromFirst_comp_chartIso : fromFirst (chartBundle C E) ≫ (chartIso C E).hom =
    (chartIso₀ C E).hom ≫ (chartLines C).map ((𝟙 E, CoverVertex.fromFirst) :
      (E, CoverVertex.first) ⟶ (E, CoverVertex.overlap)) := by
  have hb := (forget_map_chartLines C ((𝟙 E, CoverVertex.fromFirst) :
    (E, CoverVertex.first) ⟶ (E, CoverVertex.overlap))).trans
      (tensor_map_res₀ C.toTwoChartCurve ((picardPrestack X).p.map_id E))
  exact LinePoint.comp_eq_comp (a := (chartBundle C E).ι₀) (b := chartValue₀ C E)
    (c := chartValue C E) ((Category.comp_id _).trans (hb.symm.trans (Category.id_comp _).symm))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (chartLines_map_fromFirst C (E := E) :)

/-- Restriction from the second chart is that of lines. -/
theorem fromSecond_comp_chartIso : fromSecond (chartBundle C E) ≫ (chartIso C E).hom =
    (chartIso₁ C E).hom ≫ (chartLines C).map ((𝟙 E, CoverVertex.fromSecond) :
      (E, CoverVertex.second) ⟶ (E, CoverVertex.overlap)) := by
  have hb := (forget_map_chartLines C ((𝟙 E, CoverVertex.fromSecond) :
    (E, CoverVertex.second) ⟶ (E, CoverVertex.overlap))).trans
      (tensor_map_res₁ C.toTwoChartCurve ((picardPrestack X).p.map_id E))
  exact LinePoint.comp_eq_comp (a := (chartBundle C E).ι₁) (b := chartValue₁ C E)
    (c := chartValue C E) ((Category.comp_id _).trans (hb.symm.trans (Category.id_comp _).symm))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (chartLines_map_fromSecond C (E := E) :)

/-- **The lines at the charts are the sections over the charts.** -/
def chartLinesIso : bundleLines (chartBundle C E) ≅ (Functor.curry.obj (chartLines C)).obj E :=
  bundleLinesIsoCurry (chartIso₀ C E) (chartIso₁ C E) (chartIso C E)
    (fromFirst_comp_chartIso C E) (fromSecond_comp_chartIso C E)

section Maps

variable {E} {E' : (picardPrestack X).obj} (φ : E ⟶ E')

/-- The sections over the first chart are natural in the line bundle. -/
theorem firstMap_comp_chartIso₀ : firstMap (k := k) (chartBundleMap C φ) ≫ (chartIso₀ C E').hom =
    (chartIso₀ C E).hom ≫ (chartLines C).map
      ((φ, 𝟙 CoverVertex.first) : (E, CoverVertex.first) ⟶ (E', CoverVertex.first)) :=
  LinePoint.comp_eq_comp (a := (chartBundleMap C φ).map₀) (b := chartValue₀ C E)
    (c := chartValue₀ C E') ((Category.comp_id _).trans ((forget_map_chartLines C
      ((φ, 𝟙 CoverVertex.first) : (E, CoverVertex.first) ⟶ (E', CoverVertex.first))).symm.trans
        (Category.id_comp _).symm))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (chartLines_map_chartValue₀ C φ :)

/-- The sections over the second chart are natural in the line bundle. -/
theorem secondMap_comp_chartIso₁ : secondMap (k := k) (chartBundleMap C φ) ≫
    (chartIso₁ C E').hom = (chartIso₁ C E).hom ≫ (chartLines C).map
      ((φ, 𝟙 CoverVertex.second) : (E, CoverVertex.second) ⟶ (E', CoverVertex.second)) :=
  LinePoint.comp_eq_comp (a := (chartBundleMap C φ).map₁) (b := chartValue₁ C E)
    (c := chartValue₁ C E') ((Category.comp_id _).trans ((forget_map_chartLines C
      ((φ, 𝟙 CoverVertex.second) : (E, CoverVertex.second) ⟶ (E', CoverVertex.second))).symm.trans
        (Category.id_comp _).symm))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (chartLines_map_chartValue₁ C φ :)

/-- The sections over the overlap are natural in the line bundle. -/
theorem overlapMap_comp_chartIso : overlapMap (k := k) (chartBundleMap C φ) ≫ (chartIso C E').hom =
    (chartIso C E).hom ≫ (chartLines C).map
      ((φ, 𝟙 CoverVertex.overlap) : (E, CoverVertex.overlap) ⟶ (E', CoverVertex.overlap)) :=
  LinePoint.comp_eq_comp (a := (chartBundleMap C φ).map) (b := chartValue C E)
    (c := chartValue C E') ((Category.comp_id _).trans ((forget_map_chartLines C
      ((φ, 𝟙 CoverVertex.overlap) : (E, CoverVertex.overlap) ⟶
        (E', CoverVertex.overlap))).symm.trans (Category.id_comp _).symm))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (chartLines_map_chartValue C φ :)

/-- **The sections over the charts are natural in the line bundle.** -/
theorem bundleLinesMap_comp_chartLinesIso :
    bundleLinesMap (k := k) (chartBundleMap C φ) ≫ (chartLinesIso C E').hom =
      (chartLinesIso C E).hom ≫ (Functor.curry.obj (chartLines C)).map φ :=
  bundleLinesMap_comp_isoCurry _ φ (firstMap_comp_chartIso₀ C φ) (secondMap_comp_chartIso₁ C φ)
    (overlapMap_comp_chartIso C φ)

end Maps

variable {E} in
/-- **Maps of the lines at the charts that commute with restriction are maps of line bundles.** -/
theorem exists_map_chartLines {E' : (picardPrestack X).obj}
    (χ : (picardPrestack X).p.obj E ⟶ (picardPrestack X).p.obj E')
    (θ : ∀ v, (chartLines C).obj (E, v) ⟶ (chartLines C).obj (E', v))
    (hθ : ∀ {v w : CoverVertex.{u}} (f : v ⟶ w),
      (chartLines C).map ((𝟙 E, f) : (E, v) ⟶ (E, w)) ≫ θ w =
        θ v ≫ (chartLines C).map ((𝟙 E', f) : (E', v) ⟶ (E', w)))
    (hb : ∀ v, (LinePoint.forget k).map (θ v) = (tensor (CommAlgCat.{u} k)).map
      ((χ, 𝟙 ((coverPoints C).obj v).1) : (_, ((coverPoints C).obj v).1) ⟶ (_, _))) :
    ∃ φ : E ⟶ E', (picardPrestack X).p.map φ = χ ∧
      ∀ v, (chartLines C).map ((φ, 𝟙 v) : (E, v) ⟶ (E', v)) = θ v := by
  refine exists_map_of_bundleLines (k := k) (F := chartLines C) (σ := χ)
    (P := fun φ => (picardPrestack X).p.map φ = χ) (chartLinesIso C E) (chartLinesIso C E')
    (fun G => ?_) θ hθ ?_ ?_ ?_
  · obtain ⟨φ, hφ, hm⟩ := (curveChartFamily C).exists_hom_of_semilinearMap χ G
    subst hφ
    exact ⟨φ, rfl, (congrArg (· ≫ (chartLinesIso C E').hom) (bundleLinesMap_eq hm).symm).trans
      (bundleLinesMap_comp_chartLinesIso C φ)⟩
  · exact (Category.id_comp _).trans ((Category.comp_id _).trans (hb .first))
  · exact (Category.id_comp _).trans ((Category.comp_id _).trans (hb .second))
  · exact (Category.id_comp _).trans ((Category.comp_id _).trans (hb .overlap))

/-- The algebras of the charts over an algebra. -/
theorem valuesAt_coverPoints (R : CommAlgCat.{u} k) :
    valuesAt (coverPoints C ⋙ CategoryOfElements.π _) R = chartAlgebras C.toTwoChartCurve R :=
  (CoverVertex.eq_diagram _).trans (congrArg₂ (CoverVertex.diagram (D := CommAlgCat.{u} k))
    (tensor_map_res₀ C.toTwoChartCurve rfl) (tensor_map_res₁ C.toTwoChartCurve rfl))

/-- The lines at the charts and the sections lie over the same algebras. -/
theorem base_chartLines (v : CoverVertex.{u}) :
    (LinePoint.forget k).obj (((Functor.curry.obj (chartLines C)).obj E).obj v) =
      (LinePoint.forget k).obj ((bundleLines (k := k) (chartBundle C E)).obj v) := by
  cases v <;> rfl

/-- The comparison of lines and sections is the identity on algebras. -/
theorem forget_chartLinesIso_inv (v : CoverVertex.{u}) :
    (LinePoint.forget k).map ((chartLinesIso C E).inv.app v) = eqToHom (base_chartLines C E v) := by
  cases v <;> rfl

/-- **Lines on the charts that agree on the overlap come from a line bundle.** -/
theorem exists_chartLines_iso (R : CommAlgCat.{u} k) (S : CoverVertex.{u} ⥤ LinePoint k)
    (hS : S ⋙ LinePoint.forget k = valuesAt (coverPoints C ⋙ CategoryOfElements.π _) R) :
    ∃ (E : (picardPoints X).obj ⟨R⟩)
      (η : (Functor.curry.obj (chartLines C)).obj
        (⟨R, E⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ≅ S),
      ∀ v, (LinePoint.forget k).map (η.hom.app v) = eqToHom (Functor.congr_obj hS v).symm := by
  obtain ⟨L, η, h⟩ := exists_bundleLines_iso S (hS.trans (valuesAt_coverPoints C R))
  obtain ⟨L₁, hL₁, ⟨e⟩⟩ := ((curveChartFamily C).model R).exists_toBundle_iso L
  refine ⟨⟨⟨L₁, hL₁⟩⟩, (chartLinesIso C _).symm ≪≫ bundleLinesIso (k := k) e.symm ≪≫ η,
    fun v => ?_⟩
  have h₁ := forget_chartLinesIso_inv C
    (⟨R, ⟨⟨L₁, hL₁⟩⟩⟩ : Pseudofunctor.Grothendieck (picardPoints X)) v
  exact LinePoint.forget_map_trans _ _ _ v h₁ (forget_bundleLinesIso (k := k) e.symm v) (h v)

end LanglandsStatement

end

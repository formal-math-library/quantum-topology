import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.BundleTorsors
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ChartRestrictions
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.RingTheory.SmoothReduced

/-!
# Restrictions of a bundle with connection to two charts

The torsors of a bundle with connection at the classical points of two reduced charts and their
overlap are its restrictions: a family on the two charts with these torsors realises the bundle.

## Main results

* `LanglandsSpectral.PoleChart.pointLift_chartPoint`: the lift of the point of a chart is the chart.
* `LanglandsSpectral.exists_model_of_restrictions`: the family realises the bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open BeilinsonDrinfeldGrassmannian ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open DeRhamCrystal LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (AffineTorsor)

namespace LanglandsSpectral

section

open AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {S : Type u} [CommRing S] [Algebra k S] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}

/-- The point of an affine restriction makes its torsor a base change. -/
theorem isBaseChange_point (r : AffineRestriction P j) :
    IsBaseChange r.torsor.torsor P j r.point := by
  have := r.torsor.isTorsor.finitePresentation
  let e := (SchemeTorsor.isModel_ofAlgebra r.torsor.isAlgebraCoaction
    r.torsor.isTorsor).isoOfEquivariant
    r.isModel AlgEquiv.refl (fun _ => rfl) (LinearMap.ext fun x => by simp)
  have h := (isBaseChange_hom e.hom).comp (isBaseChange_pullbackFst P j)
  rw [Category.id_comp] at h
  have he : e.hom.hom = r.iso.inv :=
    (Category.id_comp _).trans ((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _))
  rw [he] at h
  exact h

end

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A point on a reduced chart lifts uniquely to the chart. -/
theorem PoleChart.pointLift_chartPoint [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    (ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) :
    pointLift (PoleChart.chartPoint ι A (AlgHom.id k A)) = ι :=
  have := epi_reductionInclusion (CommAlgCat.of k A)
  (cancel_epi (ReductionPoint.reductionInclusion (CommAlgCat.of k A))).1
    (reductionInclusion_pointLift (PoleChart.chartPoint ι A (AlgHom.id k A)))

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

attribute [local instance] ClassicalLanglands.Picard.TwoChartCurve.finiteType₀
  ClassicalLanglands.Picard.TwoChartCurve.finiteType₁
    ClassicalLanglands.Picard.TwoChartCurve.finiteType

/-- **A family with the torsors of a bundle with connection at two reduced charts and their
overlap realises the bundle.** -/
theorem exists_model_of_restrictions
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra)
    [IsReduced C.toTwoChartCurve.A₀] [IsReduced C.toTwoChartCurve.A₁]
    [IsReduced C.toTwoChartCurve.A]
    (f₀ : PoleChart.chartPoint C.ι₀ C.toTwoChartCurve.A₀ (AlgHom.id k _) ⟶
      PoleChart.chartPoint (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) C.toTwoChartCurve.A
        (AlgHom.id k _))
    (f₁ : PoleChart.chartPoint C.ι₁ C.toTwoChartCurve.A₁ (AlgHom.id k _) ⟶
      PoleChart.chartPoint (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) C.toTwoChartCurve.A
        (AlgHom.id k _))
    (hf₀ : f₀.1.hom.hom = C.toTwoChartCurve.i₀) (hf₁ : f₁.1.hom.hom = C.toTwoChartCurve.i₁)
    (θ₀ : (connectionTorsors k H X).obj
      (A, PoleChart.chartPoint C.ι₀ C.toTwoChartCurve.A₀ (AlgHom.id k _)) ⟶ torsorOver T.P₀)
    (θ₁ : (connectionTorsors k H X).obj
      (A, PoleChart.chartPoint C.ι₁ C.toTwoChartCurve.A₁ (AlgHom.id k _)) ⟶ torsorOver T.P₁)
    (θ : (connectionTorsors k H X).obj (A, PoleChart.chartPoint
      (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) C.toTwoChartCurve.A (AlgHom.id k _)) ⟶
        torsorOver T.P)
    (b₀ : θ₀.base = 𝟙 _) (b₁ : θ₁.base = 𝟙 _)
    (c₀ : θ₀ ≫ restriction₀ (⟨A.toBunPoint.algebra, T⟩ : ChartFamily H C.toTwoChartCurve) =
      (connectionTorsors k H X).map ((𝟙 A, f₀) : (A, _) ⟶ (A, _)) ≫ θ)
    (c₁ : θ₁ ≫ restriction₁ (⟨A.toBunPoint.algebra, T⟩ : ChartFamily H C.toTwoChartCurve) =
      (connectionTorsors k H X).map ((𝟙 A, f₁) : (A, _) ⟶ (A, _)) ≫ θ) :
    ∃ M : Model T, M.E = A.toBunPoint.torsor := by
  let C' := C.toTwoChartCurve
  let x₀ := PoleChart.chartPoint C.ι₀ C'.A₀ (AlgHom.id k _)
  let x₁ := PoleChart.chartPoint C.ι₁ C'.A₁ (AlgHom.id k _)
  let x := PoleChart.chartPoint (algHomEquivSpec C'.i₀ ≫ C.ι₀) C'.A (AlgHom.id k _)
  have h₀ : pointLift x₀ = C.ι₀ := PoleChart.pointLift_chartPoint C.ι₀
  have h₁ : pointLift x₁ = C.ι₁ := PoleChart.pointLift_chartPoint C.ι₁
  have h : pointLift x = algHomEquivSpec C'.i₀ ≫ C.ι₀ := PoleChart.pointLift_chartPoint _
  refine ⟨⟨A.toBunPoint.torsor, θ₀.map.specMap ≫ (pointRestriction A x₀).point,
    θ₁.map.specMap ≫ (pointRestriction A x₁).point, ⟨?_, ?_, ?_⟩⟩, rfl⟩
  · have h' := θ₀.map.isBaseChange.comp (isBaseChange_point (pointRestriction A x₀))
    have e : algHomEquivSpec θ₀.base.hom ≫ parameterLift x₀ A.toBunPoint.algebra =
        C.chart₀ A.toBunPoint.algebra :=
      (congrArg (fun β => algHomEquivSpec (CommAlgCat.Hom.hom β) ≫ _) b₀).trans
        ((congrArg (· ≫ _) algHomEquivSpec_id).trans ((Category.id_comp _).trans
          (congrArg (fun j => prodChart j A.toBunPoint.algebra) h₀)))
    exact e ▸ h'
  · have h' := θ₁.map.isBaseChange.comp (isBaseChange_point (pointRestriction A x₁))
    have e : algHomEquivSpec θ₁.base.hom ≫ parameterLift x₁ A.toBunPoint.algebra =
        C.chart₁ A.toBunPoint.algebra :=
      (congrArg (fun β => algHomEquivSpec (CommAlgCat.Hom.hom β) ≫ _) b₁).trans
        ((congrArg (· ≫ _) algHomEquivSpec_id).trans ((Category.id_comp _).trans
          (congrArg (fun j => prodChart j A.toBunPoint.algebra) h₁)))
    exact e ▸ h'
  · have key : ∀ {x' : ReductionPoint X} {Q : LocallyTrivialTorsor k H}
        (θ' : (connectionTorsors k H X).obj (A, x') ⟶ Q) (ρ : Q ⟶ torsorOver T.P) (f : x' ⟶ x),
        algHomEquivSpec f.1.hom.hom ≫ pointLift x' = pointLift x →
        θ' ≫ ρ = (connectionTorsors k H X).map ((𝟙 A, f) : (A, x') ⟶ (A, x)) ≫ θ →
        algHomEquivSpec ρ.map.toAlgHom ≫ algHomEquivSpec θ'.map.toAlgHom ≫
            (pointRestriction A x').point =
          algHomEquivSpec θ.map.toAlgHom ≫ (pointRestriction A x).point := by
      intro x' Q θ' ρ f hf e
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (algHomEquivSpec_comp _ _).symm).trans ?_)
      refine (congrArg (fun m : (connectionTorsors k H X).obj (A, x') ⟶ torsorOver T.P =>
        algHomEquivSpec m.map.toAlgHom ≫ (pointRestriction A x').point) e).trans ?_
      refine (congrArg (· ≫ _) (algHomEquivSpec_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (algHomEquivSpec θ.map.toAlgHom ≫ ·)
        (point_transportedMap_of_comp_eq (𝟙 A) f hf)).trans ?_
      exact congrArg (algHomEquivSpec θ.map.toAlgHom ≫ ·) (Category.comp_id _)
    have e₀' := key (x' := x₀) (Q := torsorOver T.P₀) θ₀
      (restriction₀ (⟨A.toBunPoint.algebra, T⟩ : ChartFamily H C.toTwoChartCurve)) f₀
      ((congrArg (algHomEquivSpec · ≫ pointLift x₀) hf₀).trans
        ((congrArg (algHomEquivSpec _ ≫ ·) h₀).trans h.symm)) c₀
    have e₁' := key (x' := x₁) (Q := torsorOver T.P₁) θ₁
      (restriction₁ (⟨A.toBunPoint.algebra, T⟩ : ChartFamily H C.toTwoChartCurve)) f₁
      ((congrArg (algHomEquivSpec · ≫ pointLift x₁) hf₁).trans
        ((congrArg (algHomEquivSpec _ ≫ ·) h₁).trans (C.isPullback_ι.w.symm.trans h.symm))) c₁
    exact e₀'.trans e₁'.symm

end

end LanglandsSpectral

end

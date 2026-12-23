import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartSquare
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.BundleDictionary
import Canon.Lemmas.LanglandsSpectral.ICN.PoleChartExists
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.MeetsLocalSystems
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover

/-!
# The data of a presentation from a chart of bundles

A chart of bundles, affine and smooth over the stack, to which every bundle with connection over a
field maps is the bundle of a family on two coordinate charts; for a large enough pole their
fields make the scaled Čech map of its adjoint rows surjective, and the stack of bundles on the two
charts has a point at the family that meets every local system.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main definitions

* `LanglandsSpectral.adjointRowMatrix`: the comatrix of the adjoint rows.

## Main results

* `LanglandsSpectral.exists_presentationData_of_cover`: the charts, the family and its point on a
  given cover.
* `LanglandsSpectral.exists_presentationData`: the same on some cover.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open DeRhamCrystal (IsCoordinateChart)

namespace LanglandsSpectral

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A basis of the Lie algebra. -/
abbrev adjointBasis :=
  Module.finBasis k (HopfAlgebra.adjointComodule k H)

/-- The comatrix of the adjoint rows in that basis. -/
abbrev adjointRowMatrix := fun i l ↦
  HopfAlgebra.antipode k (FDComod.coeff (HopfAlgebra.adjointComodule k H) (adjointBasis k H) l i)

attribute [local instance] TwoChartCurve.finiteType₀ TwoChartCurve.finiteType₁
  TwoChartCurve.finiteType

variable {k H}

/-- **The data of the presentation on a given cover by coordinate charts.** -/
theorem exists_presentationData_of_cover [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {BG : DerivedGeometry.Prestack k}
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (C : TwoChartCover X.hom) (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    {R : Type u} [CommRing R] [Algebra k R]
    (P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))
    (hP : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) ⟨(Spec (.of R)).asOver (Spec (.of k)), P₀⟩)
    (hfields : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶
            ⟨(Spec (.of R)).asOver (Spec (.of k)), P₀⟩)) :
    ∃ (TR : TwoChartTorsor H C.toTwoChartCurve R) (M : Model TR)
      (F : C.toTwoChartCurve.CoordinateFields) (h : C.toTwoChartCurve.A₀)
      (dvd : ∀ a, h ∣ F.D₀ a),
      let P : PoleChart X := ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
      P.IsAdapted ∧ Function.Surjective (TR.scaledCech (adjointRowMatrix k H) F.g) ∧
      (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
        (@IsAffineHom ⊓ @Smooth) M.obj ∧
      (∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
        IsField A.toBunPoint.algebra →
          Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
            A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj)) ∧
      ∃ f : (chartFamilies H C.toTwoChartCurve).animatedPoints ⟶
          (diagramStack P.bundleDiagram BG).obj,
        IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H C.toTwoChartCurve) ψ
            (PoleChart.bundleTorsors H P) f ∧
          (∀ S : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
            (pullback.map (chartFamilies H C.toTwoChartCurve).pointsProjection
              (SSet.const (X := Δ[0]) (nerveEquiv.symm S))
              (diagramStack P.bundleDiagram BG).obj.hom
              (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm S)))
              f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
              ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) ∧
          P.MeetsLocalSystems BG (fun _ : PUnit.{u + 2} => f.left.app _ (nerveEquiv.symm
            (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve))) := by
  obtain ⟨TR, M, e, -, hM⟩ := exists_model_isSchematicAt C P₀ hP
  have hc := (FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H)
    (adjointBasis k H)).transpose_antipode
  obtain ⟨F, h, dvd, hA, hsurj⟩ := exists_isAdapted_poleChart C h₀ h₁ TR hc
  let P : PoleChart X := ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
  have hM' : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj) :=
    fun A hA => (hfields A hA).map (· ≫ e.inv)
  obtain ⟨f, hf, hw⟩ := PoleChart.exists_bundleDictionary P ψ hψ
  exact ⟨TR, M, F, h, dvd, hA, hsurj, hM, hM', f, hf, hw,
    PoleChart.meetsLocalSystems_of_chart hψ M hM' f hf⟩

/-- **The data of the presentation.** -/
theorem exists_presentationData [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {BG : DerivedGeometry.Prestack k}
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {R : Type u} [CommRing R] [Algebra k R]
    (P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))
    (hP : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) ⟨(Spec (.of R)).asOver (Spec (.of k)), P₀⟩)
    (hfields : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶
            ⟨(Spec (.of R)).asOver (Spec (.of k)), P₀⟩)) :
    ∃ (C : TwoChartCover X.hom) (TR : TwoChartTorsor H C.toTwoChartCurve R) (M : Model TR)
      (F : C.toTwoChartCurve.CoordinateFields) (h : C.toTwoChartCurve.A₀)
      (dvd : ∀ a, h ∣ F.D₀ a),
      let P : PoleChart X := ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
      P.IsAdapted ∧ Function.Surjective (TR.scaledCech (adjointRowMatrix k H) F.g) ∧
      (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
        (@IsAffineHom ⊓ @Smooth) M.obj ∧
      (∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
        IsField A.toBunPoint.algebra →
          Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
            A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj)) ∧
      ∃ f : (chartFamilies H C.toTwoChartCurve).animatedPoints ⟶
          (diagramStack P.bundleDiagram BG).obj,
        IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H C.toTwoChartCurve) ψ
            (PoleChart.bundleTorsors H P) f ∧
          (∀ S : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
            (pullback.map (chartFamilies H C.toTwoChartCurve).pointsProjection
              (SSet.const (X := Δ[0]) (nerveEquiv.symm S))
              (diagramStack P.bundleDiagram BG).obj.hom
              (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm S)))
              f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
              ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) ∧
          P.MeetsLocalSystems BG (fun _ : PUnit.{u + 2} => f.left.app _ (nerveEquiv.symm
            (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve))) :=
  have ⟨C, h₀, h₁, _⟩ := exists_coordinateChartCover (X := X)
  ⟨C, exists_presentationData_of_cover ψ hψ C h₀ h₁ P₀ hP hfields⟩

end LanglandsSpectral

end

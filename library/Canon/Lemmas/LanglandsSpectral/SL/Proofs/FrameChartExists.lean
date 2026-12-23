import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Family
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PresentationData
import Canon.Lemmas.LanglandsSpectral.LS.FamilyFrames

/-!
# A twist with a pole chart for local systems

On a curve with coordinate charts there is one twist at which all bundles with connection over
fields have frames; a chart of bundles on such a cover carries an adapted chart with poles along
which its connections exist to first order, and gives a presentation at its own point.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.exists_coordinateCover_frames`: the cover and the twist.
* `LanglandsSpectral.exists_presentation_at_family`: the presentation at a chart on the cover.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open Function
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open DeRhamCrystal (IsCoordinateChart)
open DerivedGeometry InfinityCat Simplicial
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The cover and the twist**: coordinate charts, a self-paired comatrix of determinant one
generating the functions on the group and a twist at which local systems over fields have
frames. -/
theorem exists_coordinateCover_frames [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H)) :
    ∃ (C : TwoChartCover X.hom) (_ : IsCoordinateChart C.ι₀) (_ : IsCoordinateChart C.ι₁)
      (μ : H →ₗ[k] k) (_ : RightComodule.IsNormalizedIntegral μ) (n : ℕ)
      (c : Fin n → Fin n → H) (σ : Equiv.Perm (Fin n)) (_ : FDComod.IsComatrix (k := k) c)
      (_ : HopfAlgebra.IsSelfPairing c σ) (_ : (Matrix.of c).det = 1)
      (_ : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) (a : ℕ),
      ∀ (L : CommAlgCat.{u} k) (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op L))), E.ConnectionAlongFst → IsField L →
        ∃ (T : TwoChartTorsor H C.toTwoChartCurve L) (M : Model T)
          (_ : (⟨(Spec (.of L)).asOver (Spec (.of k)), E⟩ :
            Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj)
          (w : Fin a → T.P₀.rows c × T.P₁.rows c),
          Surjective (T.cech c (m - 1)) ∧ T.IsFrame c m w := by
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨C, h₀, h₁, -⟩ := exists_coordinateChartCover (X := X)
  obtain ⟨n, c, σ, hc, hσ, hdet, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  obtain ⟨m, a, hfr⟩ := exists_forall_localSystem_frame_of_descend C hc hdet
    fun _ _ _ T ↦ T.exists_descend hc hμ htop
  exact ⟨C, h₀, h₁, μ, hμ, n, c, σ, hc, hσ, hdet, htop, m, a, hfr⟩

/-- **The presentation at a chart on the cover.**  A family on a given coordinate cover whose
bundle is affine and smooth over bundles and is met by all bundles with connection over fields
gives a presentation of local systems at its own point. -/
theorem exists_presentation_at_family {BG : DerivedGeometry.Prestack k}
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {C : TwoChartCover X.hom} (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    {R : Type u} [CommRing R] [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}
    (M : Model TR)
    (hlift : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj)) :
    ∃ (K : C.toTwoChartCurve.CoordinateFields) (h : C.toTwoChartCurve.A₀)
      (dvd : ∀ x, h ∣ K.D₀ x),
      let P : PoleChart X := ⟨C.toTwoChartCurve, K, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
      P.IsAdapted ∧ Surjective (TR.scaledCech (adjointRowMatrix k H) K.g) ∧
      ∃ f : (chartFamilies H C.toTwoChartCurve).animatedPoints ⟶
          (diagramStack P.bundleDiagram BG).obj,
        IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H C.toTwoChartCurve) ψ
            (PoleChart.bundleTorsors H P) f ∧
          (∀ S : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
            (Limits.pullback.map (chartFamilies H C.toTwoChartCurve).pointsProjection
              (SSet.const (X := Δ[0]) (nerveEquiv.symm S))
              (diagramStack P.bundleDiagram BG).obj.hom
              (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm S)))
              f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
              ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) ∧
          P.MeetsLocalSystems BG (fun _ : PUnit.{u + 2} => f.left.app _ (nerveEquiv.symm
            (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve))) := by
  obtain ⟨K, h, dvd, hK, hs⟩ := exists_isAdapted_poleChart C h₀ h₁ TR
    (FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H)
      (adjointBasis k H)).transpose_antipode
  obtain ⟨f, hf, hw⟩ := PoleChart.exists_bundleDictionary
    (⟨C.toTwoChartCurve, K, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ : PoleChart X) ψ hψ
  exact ⟨K, h, dvd, hK, hs, f, hf, hw, PoleChart.meetsLocalSystems_of_chart hψ M hlift f hf⟩

end LanglandsSpectral

end

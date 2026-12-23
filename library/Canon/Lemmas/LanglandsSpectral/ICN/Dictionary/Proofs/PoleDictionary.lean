import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ConnectionPrestack
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleEquivalence
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.BundleDictionary
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.Presentation

/-!
# The dictionaries of connections with poles and of polar parts

The prestacks in groupoids of families with connections with poles and with polar parts map to
the stacks of maps out of their diagrams by weak equivalences of the fibres over ordinary
algebras, and forgetting the connection agrees, up to homotopy over the base, with restricting
to the diagram of bundles.

## Main results

* `LanglandsSpectral.PoleChart.exists_homotopy_forget`
* `LanglandsSpectral.PoleChart.exists_polarDictionary`,
  `LanglandsSpectral.PoleChart.exists_poleDictionary`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj}

/-- **Restricting a classifying map to the bundle vertices forgets the connection**, up to
homotopy over the base. -/
theorem exists_homotopy_forget {J : Type (u + 1)} [Category.{u} J] {ι : J ⥤ PoleVertex.{u}}
    {f : (connectionFamilies H P ι).animatedPoints ⟶
      (diagramStack (ι ⋙ P.poleDiagram) BG).obj}
    (hf : IsDiagramFamily (ι ⋙ P.poleDiagram)
      (ConnectionFamily.forget H P ι ⋙ ChartFamily.algebra H P.C) ψ
      (connectionTorsors H P ι) f)
    (hfX : IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX)
    (G : IsBundleVertex.{u}.FullSubcategory ⥤ J)
    (hG : G ⋙ ι ⋙ P.poleDiagram = P.bundleDiagram)
    (θ : (𝟭 (ConnectionFamily H P ι)).prod G ⋙ connectionTorsors H P ι ≅
      (ConnectionFamily.forget H P ι).prod (𝟭 _) ⋙ bundleTorsors H P)
    (hθ : ∀ z, ∃ e, (θ.hom.app z).base = eqToHom e) :
    ∃ K : nerve (ConnectionFamily H P ι) ⊗ Δ[1] ⟶ (P.bundleStack BG).obj.left,
      SSet.ι₀ ≫ K = nerveMap (ConnectionFamily.forget H P ι) ≫ fX.left ∧
      SSet.ι₁ ≫ K = (f ≫ diagramRestrict BG G hG).left ∧
      K ≫ (P.bundleStack BG).obj.hom = fst _ _ ≫
        nerveMap (ConnectionFamily.forget H P ι ⋙ ChartFamily.algebra H P.C) ≫
          animatedAlgebras.ofAlgebraFunctor k := by
  have hΦ := connectionTorsors_forget (H := H) (P := P) (ι := ι)
  have hl := hf.diagramRestrict hΦ G hG
  have hr := isClassifyingFamily_comp_index (bundleTorsors_forget (H := H) P)
    (ConnectionFamily.forget H P ι) rfl hfX
  let r := ConnectionFamily.forget H P ι ⋙ ChartFamily.algebra H P.C
  have hG₁ : ((𝟭 _).prod G ⋙ connectionTorsors H P ι) ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) :=
    (congrArg ((𝟭 _).prod G ⋙ ·) hΦ).trans (by rw [← hG]; rfl)
  have hG₂ : ((ConnectionFamily.forget H P ι).prod (𝟭 _) ⋙ bundleTorsors H P) ⋙
      LocallyTrivialTorsor.forget k H =
      r.prod (P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) :=
    congrArg ((ConnectionFamily.forget H P ι).prod (𝟭 _) ⋙ ·)
      (bundleTorsors_forget (H := H) P)
  exact exists_homotopy_of_isDiagramFamily (F := P.bundleDiagram) hG₂ hG₁
    (π₀_mk_torsorPoints_eq_of_natTrans hG₁ hG₂ θ.hom fun z ↦ (hθ z).choose_spec).symm
    hr hl

variable (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
  (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
    (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
    (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
    ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

include hψ

/-- **The dictionary of bundles with a polar part.** -/
theorem exists_polarDictionary :
    ∃ f : (connectionFamilies H P IsPolarVertex.{u}.ι).animatedPoints ⟶ (P.polarStack BG).obj,
      IsDiagramFamily P.polarDiagram
        (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C) ψ (polarTorsors H P) f ∧
      (∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (connectionFamilies H P IsPolarVertex.{u}.ι).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.polarStack BG).obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
          f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) ∧
      ∀ {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj},
        IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX →
        ∃ K : nerve (PolarFamily H P) ⊗ Δ[1] ⟶ (P.bundleStack BG).obj.left,
          SSet.ι₀ ≫ K = nerveMap (ConnectionFamily.forget H P _) ≫ fX.left ∧
          SSet.ι₁ ≫ K = (f ≫ P.forgetPolar BG).left ∧
          K ≫ (P.bundleStack BG).obj.hom = fst _ _ ≫
            nerveMap (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C) ≫
              animatedAlgebras.ofAlgebraFunctor k := by
  obtain ⟨f, hf⟩ := exists_isDiagramFamily P.polarDiagram
    (ConnectionFamily.forget H P IsPolarVertex.{u}.ι ⋙ ChartFamily.algebra H P.C) ψ
    (polarTorsors H P) (polarTorsors_forget H P)
  refine ⟨f, hf, fun R ↦ isWeakEquivalence_fibre_of_fibreFamily
    (P := connectionFamilies H P IsPolarVertex.{u}.ι) f R
    (hf.isWeakEquivalence_familyAt (polarTorsors_forget H P) hψ R
      (Functor.Fiber.fiberInclusion
        (p := ConnectionFamily.forget H P IsPolarVertex.{u}.ι ⋙ ChartFamily.algebra H P.C)
        (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const
      (isEquivalence_curried_polarTorsors P R)), fun hfX ↦ ?_⟩
  obtain ⟨θ, hθ, -⟩ := exists_connectionTorsors_bundleIso (H := H) (P := P)
  exact exists_homotopy_forget P ψ (ι := IsPolarVertex.{u}.ι) hf hfX bundleToPolar rfl
    (Functor.isoWhiskerLeft
      ((ConnectionFamily.restrict H P IsPolarVertex.{u}.ι bundleToPolar).prod (𝟭 _)) θ)
    fun z ↦ ⟨Eq.trans (b := (connectionAlgebras H P IsBundleVertex.{u}.ι).obj
      ((ConnectionFamily.restrict H P _ bundleToPolar).obj z.1, z.2)) rfl rfl, hθ _⟩

/-- **The dictionary of connections with poles.** -/
theorem exists_poleDictionary :
    ∃ f : (connectionFamilies H P (𝟭 PoleVertex.{u})).animatedPoints ⟶ (P.poleStack BG).obj,
      IsDiagramFamily P.poleDiagram
        (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C) ψ (poleTorsors H P) f ∧
      (∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (connectionFamilies H P (𝟭 PoleVertex.{u})).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.poleStack BG).obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
          f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) ∧
      ∀ {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj},
        IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX →
        ∃ K : nerve (PoleFamily H P) ⊗ Δ[1] ⟶ (P.bundleStack BG).obj.left,
          SSet.ι₀ ≫ K = nerveMap (ConnectionFamily.forget H P _) ≫ fX.left ∧
          SSet.ι₁ ≫ K = (f ≫ P.polarPart BG ≫ P.forgetPolar BG).left ∧
          K ≫ (P.bundleStack BG).obj.hom = fst _ _ ≫
            nerveMap (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C) ≫
              animatedAlgebras.ofAlgebraFunctor k := by
  obtain ⟨f, hf⟩ := exists_isDiagramFamily P.poleDiagram
    (ConnectionFamily.forget H P (𝟭 PoleVertex.{u}) ⋙ ChartFamily.algebra H P.C) ψ
    (poleTorsors H P) (poleTorsors_forget H P)
  refine ⟨f, hf, fun R ↦ isWeakEquivalence_fibre_of_fibreFamily
    (P := connectionFamilies H P (𝟭 PoleVertex.{u})) f R
    (hf.isWeakEquivalence_familyAt (poleTorsors_forget H P) hψ R
      (Functor.Fiber.fiberInclusion
        (p := ConnectionFamily.forget H P (𝟭 PoleVertex.{u}) ⋙ ChartFamily.algebra H P.C)
        (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const
      (isEquivalence_curried_poleTorsors P R)), fun hfX ↦ ?_⟩
  obtain ⟨θ, hθ, -⟩ := exists_connectionTorsors_bundleIso (H := H) (P := P)
  have h : P.polarPart BG ≫ P.forgetPolar BG =
      diagramRestrict BG (F := P.poleDiagram) IsBundleVertex.{u}.ι rfl :=
    diagramRestrict_comp BG IsPolarVertex.ι rfl bundleToPolar P.bundleToPolar_polarDiagram
  rw [h]
  exact exists_homotopy_forget P ψ (ι := 𝟭 PoleVertex.{u}) hf hfX IsBundleVertex.{u}.ι rfl
    (Functor.isoWhiskerLeft
      ((ConnectionFamily.restrict H P (𝟭 PoleVertex.{u})
        IsBundleVertex.{u}.ι).prod (𝟭 _)) θ)
    fun z ↦ ⟨Eq.trans (b := (connectionAlgebras H P IsBundleVertex.{u}.ι).obj
      ((ConnectionFamily.restrict H P _ IsBundleVertex.{u}.ι).obj z.1, z.2)) rfl rfl, hθ _⟩

end LanglandsSpectral.PoleChart

end

import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPresentation

/-!
# Local systems as the zero locus over the bundles met by a chart

If local systems are the fibre product of the zero section and the polar part over all bundles,
and every bundle of a local system is met by a family, they are that fibre product over the
bundles met by the family: all its points lie over them.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.isEquivalence_openToZeroLocus`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PoleChart X} {Z : Prestack k} {ι : Type (u + 1)}
  {u : ι → (P.bundleStack Z).points _⦋0⦌}

omit [CharZero k] in
/-- **The transfer to the bundles met by the family.** -/
theorem isEquivalence_openToZeroLocus (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left) :
    InfinityCat.IsEquivalence (Prestack.Hom.points (openToZeroLocus h)) := by
  let σ := P.zeroPolar Z
  let γ := P.polarPart Z
  have hfwd : ∀ z : (pathFibreProduct σ γ).left _⦋0⦌,
      (pathFibreProduct.fst σ γ).left.app _ z ∈ coveredPoints (D := P.bundleStack Z)
          (W := P.bundleStack Z) (𝟙 _) u ∧
        (pathFibreProduct.snd σ γ).left.app _ z ∈ coveredPoints (D := P.poleStack Z)
          (W := P.bundleStack Z) (P.polarPart Z ≫ P.forgetPolar Z) u := fun z => by
    obtain ⟨t, j, -⟩ := hG.exists_invertible_edge_to z
    have hp := pathFibreProduct.lift_projections (f := σ) (g := γ)
      (restrictToDiagram P.bundleDiagram Z) (restrictToDiagram P.poleDiagram Z)
      (P.restrictToDiagram_zeroPolar Z)
    refine ⟨coveredPoints_forward _ u _ _ (j.map (pathFibreProduct.fst σ γ).left) ?_,
      coveredPoints_forward _ u _ _ (j.map (pathFibreProduct.snd σ γ).left) ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hp.1 (op ⦋0⦌)) t).symm ▸ h t
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hp.2.1 (op ⦋0⦌)) t).symm ▸
        mem_openPole_of_meets h t
  let M := pathFibreProductOfParts σ γ
    (P := coveredPoints (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u)
    (Q := coveredPoints (D := P.poleStack Z) (W := P.bundleStack Z)
      (P.polarPart Z ≫ P.forgetPolar Z) u)
    (R := coveredPoints (D := P.polarStack Z) (W := P.bundleStack Z) (P.forgetPolar Z) u)
    (fun x hx => by
      have e : P.zeroPolar Z ≫ P.forgetPolar Z = 𝟙 _ := P.zeroPolar_forgetPolar Z
      exact mem_coveredPoints_of_comp_eq e x hx)
    (fun _ hx => hx)
  have : IsIso M := isIso_pathFibreProductOfParts σ γ _ _ (fun z => (hfwd z).1) fun z => (hfwd z).2
  have e : (openToZeroLocus h).hom ≫ M = P.toZeroLocus Z := by
    have hl := pathFibreProduct.lift_projections (f := (P.openZero Z u).hom)
      (g := (P.openPolarPart Z u).hom) (openRestrictBundle h) (openRestrictPole h)
        (openRestrict_comm h)
    have hp := pathFibreProduct.lift_projections (f := σ) (g := γ)
      (restrictToDiagram P.bundleDiagram Z) (restrictToDiagram P.poleDiagram Z)
      (P.restrictToDiagram_zeroPolar Z)
    refine Over.OverMorphism.ext (pathFibreProduct.hom_ext (f := σ) (g := γ) ?_ ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg CommaMorphism.left
        (pathFibreProduct.mapTerms_fst ..))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl.1).trans ?_)
      exact (congrArg CommaMorphism.left (coveredPartLift_ι _ h)).trans hp.1.symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg CommaMorphism.left
        (pathFibreProduct.mapTerms_snd ..))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl.2.1).trans ?_)
      exact (congrArg CommaMorphism.left
        (coveredPartLift_ι _ (mem_openPole_of_meets h))).trans hp.2.1.symm
    · refine (congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans
        ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) (pathFibreProduct.mapTerms_homotopy ..)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl.2.2).trans ?_)
      refine Eq.trans ?_ hp.2.2.symm
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg CommaMorphism.left
        (coveredPartMap_ι (P.zeroPolar Z) (P.zeroPolar_forgetPolar Z)))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (congrArg CommaMorphism.left (coveredPartLift_ι _ h)))
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (pathFibreProduct σ γ).left := hG.2.1
  have e' : (openToZeroLocus h).hom = P.toZeroLocus Z ≫ inv M := by
    rw [← e]
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.hom_inv_id M)).trans (Category.comp_id _))).symm
  change InfinityCat.IsEquivalence (openToZeroLocus h).hom.left
  rw [e']
  exact hG.comp (@isEquivalence_of_isIso _ _ (Over.Hom.left (inv M))
    ((Over.forget _).map_isIso (inv M)) ‹_›)

end LanglandsSpectral.PoleChart

end

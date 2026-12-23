import Canon.Lemmas.FurtherNotions.RanFactorisation.SmallerSubsets
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.PointsOver

/-!
# Spectral points over smaller finite subsets

A spectral point restricts to the graphs of each family of finite subsets that counts for it.  These
restrictions are compatible with the passage to smaller subsets.

## Main results

* `FurtherNotions.pointOver_shrink`: the restriction to smaller subsets is that of the restriction.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.mappingFibration DerivedGeometry LanglandsStatement SatakeTheory SSet
  SSet.ArrowRetraction LanglandsTheory.ModuleLabels
open LanglandsSpectral (ranIncidencePoint ranIncidence ranSpreadProj familyMap)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}} {σ : K ⟶ (heckeTuples X).left} {τ τ' : K ⟶ (Prestack.ranSpace X).points}

/-- The triples of smaller subsets as triples of constant operation. -/
theorem comp_triples_of_smaller
    (h : SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) σ τ)
    (h' : SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) σ τ')
    {c : arrowTriples τ' (ranIncidence X).hom ⟶ arrowTriples τ (ranIncidence X).hom}
    (h₁ : c ≫ triplePoint _ _ = triplePoint _ _)
    (h₂ : c ≫ tripleArrow _ _ ≫ (ihom Δ[1]).map (Prestack.ranSpace X).proj =
      tripleArrow _ _ ≫ (ihom Δ[1]).map (Prestack.ranSpace X).proj)
    (h₃ : c ≫ tripleEnd _ _ ≫ (ranIncidencePoint X).left =
      tripleEnd _ _ ≫ (ranIncidencePoint X).left) : c ≫ h.triples = h'.triples := by
  refine (h'.eq_comp_triples (a := c ≫ h.triples) (𝟙 _) ?_ ?_ ?_).trans (Category.id_comp _)
  · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) h.triples_point).trans
      (h₁.trans (Category.id_comp _).symm))
  · refine (congrArg (fun t => toHomotopy t ≫ (heckeTuples X).hom) (Category.assoc _ _ _)).trans
      ((congrArg (· ≫ (heckeTuples X).hom) (toHomotopy_comp c _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (c ▷ Δ[1] ≫ ·) h.triples_arrow).trans
          ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)))))
    · refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (h₁.trans (Category.id_comp _).symm))))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Prestack.ranSpace X).proj)
        (toHomotopy_comp c _).symm).trans ((toHomotopy_comp_ihom_map _ _).symm.trans
          ((congrArg toHomotopy ((Category.assoc _ _ _).trans (h₂.trans
            (congrArg (· ≫ _) (Category.id_comp _).symm)))).trans (toHomotopy_comp_ihom_map _ _))))
  · refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) h.triples_end).trans ?_)
    exact (congrArg (· ≫ curvePoints X) h₃).trans (Category.id_comp _).symm

/-- The values of spectral points at graphs. -/
theorem graphValues_restrictToGraphs
    (h : SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) σ τ)
    (f : Over.mk σ ⟶ localSystemPoints X W) {g : K ⟶ (LanglandsSpectral.ranSpread X W).points}
    (hg : g = (restrictToGraphs h f).left) (hτ : g ≫ Prestack.Hom.points (ranSpreadProj X W) = τ) :
    graphValues g hτ = h.triples ≫ adjunctMap f ≫ pullback.fst _ _ := by
  subst hg
  exact adjunctMap_restrictToGraphs h f

/-- Restriction of spectral points to graphs restricts to smaller finite subsets. -/
theorem pointOver_shrink {N N' : CommAlgCat.{u} k ⥤ Type u}
    {β : N ⟶ finiteSubsets (Prestack.algebraPoints X)}
    {β' : N' ⟶ finiteSubsets (Prestack.algebraPoints X)} (φ : N ⟶ N')
    (hφ : ∀ R n, (β'.app R (φ.app R n)).1 ⊆ (β.app R n).1)
    {P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    {z : K ⟶ ((functorDeRham k).obj N).points} (h : SeesOver (familyMap X β) P z)
    (h' : SeesOver (familyMap X β') P (z ≫ Prestack.Hom.points ((functorDeRham k).map φ))) :
    pointOver h ≫ Prestack.dgPointsMap (spreadOver.shrink W φ hφ) = pointOver h' := by
  have e : systemOver (familyMap X β) h ≫ Prestack.Hom.points (spreadOver.shrink W φ hφ) =
      systemOver (familyMap X β') h' := by
    let f : Over.mk (P ≫ dgPointTuples X W) ⟶ localSystemPoints X W :=
      Over.homMk (P ≫ pullback.fst _ _) (Category.assoc _ _ _)
    have e₁ : systemOver (familyMap X β) h ≫ Prestack.Hom.points (spreadOver.toRan X W _) =
      (restrictToGraphs h f).left := pullback.lift_fst _ _ _
    have e₁' : systemOver (familyMap X β') h' ≫ Prestack.Hom.points (spreadOver.toRan X W _) =
      (restrictToGraphs h' f).left := pullback.lift_fst _ _ _
    have e₂ : (systemOver (familyMap X β) h ≫ Prestack.Hom.points (spreadOver.shrink W φ hφ)) ≫
        Prestack.Hom.points (spreadOver.toBase X W _) =
          z ≫ Prestack.Hom.points ((functorDeRham k).map φ) := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
        (spreadOver.shrink_toBase W φ hφ))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))
    refine pullback.hom_ext ?_ (e₂.trans (pullback.lift_snd _ _ _).symm)
    have hτ : (systemOver (familyMap X β) h ≫ Prestack.Hom.points (spreadOver.toRan X W _)) ≫
        Prestack.Hom.points (ranSpreadProj X W) = z ≫ Prestack.Hom.points (familyMap X β) :=
      (congrArg (· ≫ _) e₁).trans (Over.w (restrictToGraphs h f))
    have hτ' : (systemOver (familyMap X β') h' ≫ Prestack.Hom.points (spreadOver.toRan X W _)) ≫
        Prestack.Hom.points (ranSpreadProj X W) = (z ≫ Prestack.Hom.points
          ((functorDeRham k).map φ)) ≫ Prestack.Hom.points (familyMap X β') :=
      (congrArg (· ≫ _) e₁').trans (Over.w (restrictToGraphs h' f))
    have hs : ((systemOver (familyMap X β) h ≫ Prestack.Hom.points (spreadOver.shrink W φ hφ)) ≫
        Prestack.Hom.points (spreadOver.toRan X W _)) ≫ Prestack.Hom.points (ranSpreadProj X W) =
          (z ≫ Prestack.Hom.points ((functorDeRham k).map φ)) ≫
            Prestack.Hom.points (familyMap X β') :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂)))
    obtain ⟨c, c₁, c₂, c₃, hc⟩ :=
      (spreadOver.isRestriction_shrink W φ hφ (systemOver _ h)).exists_triples hτ hs
    refine graphValues_ext hs hτ' (hc.trans ((congrArg (c ≫ ·)
      (graphValues_restrictToGraphs h f e₁ hτ)).trans ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ adjunctMap f ≫ pullback.fst _ _)
      (comp_triples_of_smaller h h' c₁ c₂ c₃)).trans
        (graphValues_restrictToGraphs h' f e₁' hτ').symm)
  refine dgPoints_hom_ext ?_ ?_
  · refine Eq.trans ?_ (e.trans (dgPointFamily_points _ _ _).symm)
    refine (congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) (dgPointFamily_map _ _ _ _
      ((congrArg (· ≫ _) e).trans (systemOver_proj h')))).trans ?_
    exact dgPointFamily_points _ _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (pointOver h ≫ ·)
      (Prestack.dgPointsMap_algebra _)).trans ((pointOver_algebra h).trans
        (pointOver_algebra h').symm))

end FurtherNotions

end

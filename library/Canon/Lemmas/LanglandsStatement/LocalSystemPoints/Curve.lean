import Canon.LanglandsStatement.LocalSystemsWithTuples
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RetractExtension
import Canon.Lemmas.LanglandsTheory.ModuleLabels.Restriction
import Canon.Lemmas.LanglandsStatement.LocalSystemPoints.OneCluster

/-!
# The spectral spaces over the module

Over an operation whose output is the module the spaces of `LanglandsStatement.localSystemPoints`
restrict to the maps `X_dR ⟶ W` with a tuple of points, and the restriction is a trivial fibration.

## Main definitions and results

* `LanglandsStatement.LocalSystemPoints.curveRestriction X hm W`: the restriction, with
  `LanglandsStatement.LocalSystemPoints.trivialFibrations_curveRestriction`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels SatakeTheory

noncomputable section

namespace LanglandsStatement.LocalSystemPoints

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {ρ : HeckeOperation.{u}}
  (hm : outputSlot ρ = .module) (W : Prestack k)

include hm in
/-- The labels of the module form one cluster. -/
theorem sameCluster_of_module (i j : Fin (outputSlot ρ).labels) :
    (outputSlot ρ).SameCluster i j := by
  have h : ∀ s : Slot ρ.tgt, s = .module → ∀ i j, s.SameCluster i j := by
    rintro _ rfl _ _
    trivial
  exact h _ hm i j

/-- The tuples with the labels of the module, over the operation. -/
abbrev curveTuples : (tuplesDeRham X (OutputLabels ρ)).points ⟶ (heckeTuples X).left :=
  outputTuples X (sameCluster_of_module hm)

/-- The tuples of the points over the module. -/
abbrev moduleFamily : pullback (localSystemPoints X W).hom (curveTuples X hm) ⟶
    (heckeTuples X).left :=
  pullback.snd _ _ ≫ curveTuples X hm

/-- Families of tuples over the module have module output. -/
theorem hasModuleOutput_curveTuples {M : SSet.{u + 1}}
    (τ : M ⟶ (tuplesDeRham X (OutputLabels ρ)).points) :
    HasModuleOutput (τ ≫ curveTuples X hm) :=
  (HasModuleOutput.of_const hm (labelledTuples_operations X _ _)).comp τ

/-- **Restriction to the curve**: the points over the module are local systems with a tuple. -/
def curveRestriction : (Over.pullback (curveTuples X hm)).obj (localSystemPoints X W) ⟶
    (Over.pullback (tuplesDeRham X (OutputLabels ρ)).proj).obj (localSystems X W).obj :=
  Over.homMk (pullback.lift (restrictToCurve (hasModuleOutput_curveTuples X hm (pullback.snd _ _))
      (Over.homMk (pullback.fst _ _) pullback.condition :
        Over.mk (moduleFamily X hm W) ⟶ localSystemPoints X W)).left (pullback.snd _ _)
      ((Over.w (restrictToCurve _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (labelledTuples_toAlgebras X _ _)))))
    (pullback.lift_snd _ _ _)

/-- The local system of the restriction of a family is that of the family. -/
theorem curveRestriction_fst {K : SSet.{u + 1}}
    (c : K ⟶ pullback (localSystemPoints X W).hom (curveTuples X hm))
    {σ : K ⟶ (heckeTuples X).left} (hσ : HasModuleOutput σ) (h : c ≫ moduleFamily X hm W = σ)
    (f : Over.mk σ ⟶ localSystemPoints X W) (hf : f.left = c ≫ pullback.fst _ _) :
    (c ≫ (curveRestriction X hm W).left) ≫ pullback.fst _ _ = (restrictToCurve hσ f).left := by
  refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine (congrArg CommaMorphism.left (restrictToCurve_natural
    (hasModuleOutput_curveTuples X hm (pullback.snd _ _)) c (Over.homMk (pullback.fst _ _)
      pullback.condition : Over.mk (moduleFamily X hm W) ⟶ localSystemPoints X W))).symm.trans ?_
  exact restrictToCurve_left_congr h _ hσ _ f hf.symm

/-- **Over the module the points are the local systems with a tuple.** -/
theorem trivialFibrations_curveRestriction : trivialFibrations (curveRestriction X hm W).left := by
  refine trivialFibrations_of_exists_lift fun {L} C a b h => ?_
  let τ : L ⟶ (tuplesDeRham X (OutputLabels ρ)).points :=
    b ≫ pullback.snd _ _
  let σ := τ ≫ curveTuples X hm
  have hσ : HasModuleOutput σ := hasModuleOutput_curveTuples X hm τ
  have hw : ∀ {M : SSet.{u + 1}} (c : M ⟶ pullback (localSystemPoints X W).hom (curveTuples X hm)),
      (c ≫ (curveRestriction X hm W).left) ≫ pullback.snd _ _ = c ≫ pullback.snd _ _ := fun c =>
    (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (Over.w (curveRestriction X hm W)))
  have ha : a ≫ pullback.snd _ _ = C.ι ≫ τ :=
    (hw a).symm.trans ((congrArg (· ≫ pullback.snd _ _) h).trans (Category.assoc _ _ _))
  have ha' : a ≫ moduleFamily X hm W = C.ι ≫ σ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans (Category.assoc _ _ _))
  let b' : Over.mk (C.ι ≫ σ) ⟶ localSystemPoints X W := Over.homMk (a ≫ pullback.fst _ _)
    ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) pullback.condition).trans ha'))
  let y : Over.mk (σ ≫ heckeTuples.toAlgebras X) ⟶ (localSystems X W).obj :=
    Over.homMk (b ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) pullback.condition).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (τ ≫ ·) (labelledTuples_toAlgebras X _ _).symm).trans
          (Category.assoc _ _ _).symm))))
  obtain ⟨l, hl, hly⟩ := exists_restrictToCurve_lift hσ C b' y (Over.OverMorphism.ext
    ((curveRestriction_fst X hm W a (hσ.comp C.ι) ha' b' rfl).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) h).trans (Category.assoc _ _ _))))
  let l' : L ⟶ pullback (localSystemPoints X W).hom (curveTuples X hm) :=
    pullback.lift l.left τ (Over.w l)
  have hl' : l' ≫ pullback.snd _ _ = τ := pullback.lift_snd _ _ _
  refine ⟨l', pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_fst _ _ _)).trans
      (congrArg CommaMorphism.left hl))
  · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) hl').trans ha.symm)
  · exact (curveRestriction_fst X hm W l' hσ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) hl')) l (pullback.lift_fst _ _ _).symm).trans
        (congrArg CommaMorphism.left hly)
  · exact (hw l').trans hl'

end LanglandsStatement.LocalSystemPoints

end

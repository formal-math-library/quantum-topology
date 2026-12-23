import Canon.Lemmas.LanglandsTheory.ModuleLabels.Restriction
import Canon.Lemmas.LanglandsTheory.SpectralFibre.ModuleTriples

/-!
# Spectral points over the identity of the module are points of the local systems

The tuples over the module without labels have module output, so local systems lift to spectral
points over them, relatively to boundaries: restriction to the whole de Rham stack is a trivial
fibration from the spectral points over the module without labels to the prestack of local
systems, and the points over the identity of the module are its dg points.

## Main results

* `LanglandsTheory.SpectralFibre.hasLiftingProperty_moduleToLocalSystems`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction
open LanglandsTheory.ModuleLabels

noncomputable section

namespace LanglandsTheory.SpectralFibre

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The projection of the spectral targets over the module to the prestack. -/
abbrev targetsToPrestack :
    (Over.pullback (moduleTuples X)).obj ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) ⟶
      W.obj :=
  Over.homMk (pullback.fst _ _ ≫ pullback.fst _ _) (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (moduleTuples_toAlgebras X)).trans
      (Category.comp_id _)))

/-- The spectral points over the module, as points of the prestack of local systems. -/
def moduleToLocalSystems :
    (Over.pullback (moduleTuples X)).obj (localSystemPoints X W) ⟶ (localSystems X W).obj :=
  mappingFibration.comap (moduleTuples X) (schemeDeRhamToSupport X)
      ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) ≫
    mappingFibration.postcomp (schemeDeRham X).obj (targetsToPrestack X W)

/-- Its map out of the triples of the de Rham stack is the restricted one. -/
theorem adjunctMap_moduleToLocalSystems {T : Over (animatedAlgebras k)}
    (f : T ⟶ (Over.pullback (moduleTuples X)).obj (localSystemPoints X W)) :
    mappingFibration.adjunctMap (f ≫ moduleToLocalSystems X W) =
      toModuleTriples X T.hom ≫
        mappingFibration.adjunctMap (mappingFibration.overOld (moduleTuples X) f) ≫
          pullback.fst _ _ := by
  refine (congrArg mappingFibration.adjunctMap (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg CommaMorphism.left (mappingFibration.adjunct_postcomp _ _)).trans ?_
  refine (congrArg (· ≫ (targetsToPrestack X W).left)
    (mappingFibration.adjunctMap_comap (moduleTuples X) (schemeDeRhamToSupport X) f)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) ?_).trans
    (Category.assoc _ _ _))
  exact pullback.lift_fst _ _ _

/-- Over the module without labels the local system of a spectral point is its restriction to the
de Rham stack. -/
theorem restrictToCurve_eq_moduleToLocalSystems {K : SSet.{u + 1}} (σ : K ⟶ animatedAlgebras k)
    (f : Over.mk σ ⟶ (Over.pullback (moduleTuples X)).obj (localSystemPoints X W)) :
    restrictToCurve (hasModuleOutput_moduleTuples X σ)
        (mappingFibration.overOld (moduleTuples X) f) =
      (Over.homMk (𝟙 K) ((Category.id_comp σ).trans (moduleTuples_comp_toAlgebras X σ).symm) :
        Over.mk ((σ ≫ moduleTuples X) ≫ heckeTuples.toAlgebras X) ⟶ Over.mk σ) ≫
          f ≫ moduleToLocalSystems X W := by
  refine mappingFibration.hom_ext_adjunctMap ((adjunctMap_restrictToCurve _ _).trans ?_)
  refine Eq.trans ?_ ((mappingFibration.adjunctMap_comp _ _).trans
    (congrArg (_ ≫ ·) (adjunctMap_moduleToLocalSystems X W f))).symm
  exact (congrArg (· ≫ _) (arrowTriplesMap_toModuleTriples X σ)).symm.trans (Category.assoc _ _ _)

/-- **The spectral points over the module are the points of the prestack of local systems.** -/
theorem hasLiftingProperty_moduleToLocalSystems (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι
      (moduleToLocalSystems X W).left := by
  refine ⟨fun {b y} sq => ?_⟩
  let C : (Δ[n] : SSet.{u + 1}).Subcomplex := ∂Δ[n]
  let σ : (Δ[n] : SSet.{u + 1}) ⟶ animatedAlgebras k := y ≫ (localSystems X W).proj
  let b₁ : Over.mk (C.ι ≫ σ) ⟶ (Over.pullback (moduleTuples X)).obj (localSystemPoints X W) :=
    Over.homMk b (by
      refine (congrArg (b ≫ ·) (Over.w (moduleToLocalSystems X W)).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.w).trans
        (Category.assoc _ _ _)))
  let b' : Over.mk (C.ι ≫ σ ≫ moduleTuples X) ⟶ localSystemPoints X W :=
    Over.homMk (mappingFibration.overOld (moduleTuples X) b₁).left
      ((Over.w (mappingFibration.overOld (moduleTuples X) b₁)).trans (Category.assoc _ _ _))
  let ŷ : Over.mk ((σ ≫ moduleTuples X) ≫ heckeTuples.toAlgebras X) ⟶ (localSystems X W).obj :=
    Over.homMk y (moduleTuples_comp_toAlgebras X σ).symm
  obtain ⟨l, hlb, hly⟩ := exists_restrictToCurve_lift (hasModuleOutput_moduleTuples X σ) C b' ŷ
    (Over.OverMorphism.ext ((restrictToCurve_left_congr (Category.assoc C.ι σ (moduleTuples X))
      (hasModuleOutput_moduleTuples X (C.ι ≫ σ)) _ _ b' rfl).symm.trans
        ((congrArg CommaMorphism.left (restrictToCurve_eq_moduleToLocalSystems X W _ b₁)).trans
          ((Category.id_comp _).trans sq.w))))
  let L : Over.mk σ ⟶ (Over.pullback (moduleTuples X)).obj (localSystemPoints X W) :=
    Over.homMk (pullback.lift l.left σ (Over.w l)) (pullback.lift_snd _ _ _)
  refine ⟨⟨⟨L.left, pullback.hom_ext ?_ ?_, ?_⟩⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_fst _ _ _)).trans
      (congrArg CommaMorphism.left hlb))
  · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Over.w b₁).symm)
  · refine ((congrArg CommaMorphism.left (restrictToCurve_eq_moduleToLocalSystems X W σ L)).trans
      (Category.id_comp _)).symm.trans ?_
    refine (restrictToCurve_left_congr rfl _ (hasModuleOutput_moduleTuples X σ) _ l ?_).trans
      (congrArg CommaMorphism.left hly)
    exact pullback.lift_fst _ _ _

/-- **The points over the identity of the module are the dg points of the local systems.** -/
theorem hasLiftingProperty_identityPointsToDgPoints (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι
      (identityPointsToDgPoints X W) := by
  refine ⟨fun {b y} sq => ?_⟩
  let C : (Δ[n] : SSet.{u + 1}).Subcomplex := ∂Δ[n]
  let b₁ : (C : SSet.{u + 1}) ⟶ pullback (localSystemPoints X W).hom (moduleTuples X) :=
    b ≫ pullback.lift (identityPoints.toPoints X W)
      (identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W)
      (identityPoints.toPoints_hom X W)
  let y₁ := y ≫ (Prestack.dgPoints (localSystems X W)).ι ≫ fst _ _
  let δ := y ≫ Prestack.dgPoints.algebra (localSystems X W)
  have hy : y₁ ≫ (localSystems X W).proj = δ ≫ toAnimated k :=
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => by exact (y.app d x).2)
  have sq₁ : CommSq b₁ C.ι (moduleToLocalSystems X W).left y₁ := ⟨by
    have h := congrArg (· ≫ (Prestack.dgPoints (localSystems X W)).ι ≫ fst _ _) sq.w
    refine Eq.trans ?_ (h.trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (((congrArg (b ≫ ·) ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans
      (lift_fst _ _))).symm).trans (Category.assoc _ _ _).symm)
    exact Category.assoc _ _ _⟩
  have := hasLiftingProperty_moduleToLocalSystems X W n
  let l₁ := sq₁.lift ≫ pullback.fst _ _
  have hl : l₁ ≫ (localSystemPoints X W).hom = (δ ≫ toAnimated k) ≫ moduleTuples X := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ moduleTuples X) ?_)))
    exact ((congrArg (sq₁.lift ≫ ·) (Over.w (moduleToLocalSystems X W)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq₁.fac_right).trans hy)))
  have halg : l₁ ≫ localSystemPoints.toAlgebras X W = δ ≫ toAnimated k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (moduleTuples_toAlgebras X)).trans (Category.comp_id _))))
  have hop : l₁ ≫ localSystemPoints.toOperation X W =
      SSet.const (nerveEquiv.symm moduleIdentity) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans
      ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _)
      (moduleTuples_hom X)).trans (lift_fst _ _)))).trans ?_
    exact SSet.comp_const _ _
  let l : (Δ[n] : SSet.{u + 1}) ⟶ identityPoints X W :=
    pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (pullback.lift l₁ δ halg)
      ((SSet.const_comp _ _).trans (hop.symm.trans
        ((congrArg (· ≫ localSystemPoints.toOperation X W) (pullback.lift_fst _ _ halg)).symm.trans
          (Category.assoc _ _ _))))
  have hl₁ : l ≫ identityPoints.toPoints X W = l₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_fst _ _ _))
  have hl₂ : l ≫ identityPoints.toDGAlgebra X W = δ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))
  refine ⟨⟨⟨l, pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (pullback.hom_ext ?_ ?_), ?_⟩⟩⟩
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (C.ι ≫ ·) hl₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq₁.fac_left).trans ?_))))
    refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (C.ι ≫ ·) hl₂).trans
      ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.w).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (identityPointsToDgPoints_algebra X W)).trans
        (Category.assoc _ _ _).symm)))
  · refine (cancel_mono (Prestack.dgPoints (localSystems X W)).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (lift_fst _ _)).trans ?_)
      refine Eq.trans ?_ (sq₁.fac_right.trans (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      refine pullback.hom_ext ((Category.assoc _ _ _).trans
        ((congrArg (l ≫ ·) (pullback.lift_fst _ _ _)).trans hl₁)) ?_
      refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl₁).trans (halg.trans ?_))
      exact hy.symm.trans ((congrArg (· ≫ _) sq₁.fac_right).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (sq₁.lift ≫ ·) (Over.w _))))
    · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (lift_snd _ _)).trans (hl₂.trans ?_))
      exact (Category.assoc _ _ _).symm

end LanglandsTheory.SpectralFibre

end

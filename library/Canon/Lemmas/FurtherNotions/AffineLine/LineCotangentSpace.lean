import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibrewiseInverse
import Canon.Lemmas.FurtherNotions.AffineLine.LineDeformations
import Canon.Lemmas.FurtherNotions.AffineLine.NormalisedFamilies
import Canon.Lemmas.FurtherNotions.AffineLine.RelativeArrows

/-!
# The cotangent space of the affine line

The elements of a simplicial module over `K` are the deformations of a point of the affine line,
and they are the maps from `K`, in degree zero, to the normalised chains of the module.  So the
cotangent space of the affine line at every point over `K` is `K` in degree zero.

## Main definitions and results

* `FurtherNotions.moduleMaps K`: the elements of modules, as maps out of `K`.
* `FurtherNotions.isCotangentSpace_affineLine`: the cotangent space.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat InfinityCat.DGNerve DerivedGeometry LanglandsSpectral EnrichedDGCategory
open DerivedGeometry.Prestack (deformations IsCotangentSpace)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open InfinityCat.Monadicity (valueIncl nerveMapNat)
open InfinityCat.RelativeLocalization (nerveDownIso liftFunctor)
open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- The complexes of simplicial modules, as cycles. -/
abbrev chainCycles : SimplicialObject (ModuleCat.{u} K) ⥤
    ZeroCycles ℤ (ChainComplex (ModuleCat.{u} K) ℤ) :=
  normalisedChains K ⋙ chainMapCycles (ModuleCat.{u} K)

/-- The elements of modules, as maps out of the ground ring. -/
def moduleArrows : relativeNerve (moduleSpaces K) ⟶ underVertex (complexVertex (groundComplex K)) :=
  nerveMapNat (Functor.whiskerLeft ULiftHom.down (moduleFamilies K) :
    moduleSpaces K ⟶ familiesDiagram (groundComplex K) (chainCycles K)) ≫
      relativeArrows (groundComplex K) (chainCycles K)

/-- They lie over the complexes. -/
theorem moduleArrows_forget :
    moduleArrows K ≫ underVertex.forget (complexVertex (groundComplex K)) =
      (relativeNerve.proj (moduleSpaces K) ≫ (nerveDownIso _).hom) ≫
        simplicialModulesToComplexes K := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (relativeArrows_forget (groundComplex K) (chainCycles K))).trans ?_)
  rfl

/-- The elements of modules, as maps out of the ground ring, over simplicial modules. -/
def moduleMaps : Over.mk (relativeNerve.proj (moduleSpaces K) ≫ (nerveDownIso _).hom) ⟶
    Over.mk (mapsFrom.proj (groundComplex K)) :=
  Over.homMk (pullback.lift (moduleArrows K) _ (moduleArrows_forget K)) (pullback.lift_snd _ _ _)

variable {K}

/-- The elements of one module, as maps out of the ground ring. -/
theorem moduleIncl_moduleArrows (M : SimplicialObject (ModuleCat.{u} K)) :
    moduleIncl M ≫ moduleArrows K =
      (moduleFamilies K).app M ≫ fibreArrows (groundComplex K) ((chainCycles K).obj M) := by
  let α : moduleSpaces K ⟶ familiesDiagram (groundComplex K) (chainCycles K) :=
    Functor.whiskerLeft ULiftHom.down (moduleFamilies K)
  have h := congrArg (· ≫ relativeArrows (groundComplex K) (chainCycles K))
    (Monadicity.valueIncl_nerveMapNat α (ULiftHom.up.obj M))
  refine (Category.assoc _ _ _).symm.trans (h.trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg ((moduleFamilies K).app M ≫ ·)
    (valueIncl_relativeArrows (groundComplex K) (chainCycles K) (ULiftHom.up.obj M))

/-- **Over a module the maps out of the ground ring are the elements.** -/
theorem isWeakEquivalence_moduleMaps (M : SimplicialObject (ModuleCat.{u} K)) :
    HigherCat.IsWeakEquivalence (overFibreMap (moduleMaps K) (moduleVertex M)) := by
  let X := (chainCycles K).obj M
  have hX : (simplicialModulesToComplexes K).app _ (moduleVertex M) = cycleVertex X :=
    congrArg ((nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).app _)
      (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ X) rfl)
  have sq := (IsPullback.of_hasPullback (mapsFrom.proj (groundComplex K))
    (SSet.const (X := Δ[0]) (moduleVertex M))).paste_horiz
      (IsPullback.of_hasPullback (underVertex.forget (complexVertex (groundComplex K)))
        (simplicialModulesToComplexes K))
  rw [const_comp, hX] at sq
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (isPullback_moduleIncl M).isoPullback.hom)
    (HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso sq.isoPullback.hom)
      ((congrArg HigherCat.IsWeakEquivalence ?_).mp
        ((HigherCat.isWeakEquivalence_of_isIso ((moduleFamilies K).app M)).comp
          (@HigherCat.isWeakEquivalence_of_isIso _ _ _
            (isIso_fibreArrows (groundComplex K) X)))))
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) sq.isoPullback_hom_fst))))).symm
  have h₁ : overFibreMap (moduleMaps K) (moduleVertex M) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (moduleMaps K).left := pullback.lift_fst _ _ _
  have h₂ : (moduleMaps K).left ≫ pullback.fst _ _ = moduleArrows K := pullback.lift_fst _ _ _
  refine (moduleIncl_moduleArrows M).symm.trans (Eq.symm ?_)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ moduleArrows K) (isPullback_moduleIncl M).isoPullback_hom_fst)

instance kanComplex_underlyingSets (M : SimplicialObject (ModuleCat.{u} K)) :
    KanComplex ((underlyingSets K).obj M) :=
  (SSet.Ulift.kanComplex_iff (M ⋙ forget (ModuleCat.{u} K))).2
    (kanComplex_simplicialAddCommGrp (M ⋙ forget₂ (ModuleCat.{u} K) AddCommGrpCat.{u}))

/-- **The cotangent space of the affine line is the ground ring.** -/
theorem isCotangentSpace_affineLine (x : K) :
    IsCotangentSpace K (affineLine k) (linePoint x) (groundComplex K) := by
  have hR : leftFibrations (relativeNerve.proj (moduleSpaces K) ≫ (nerveDownIso _).hom) :=
    MorphismProperty.RespectsIso.postcomp (P := SSet.leftHornInclusions.rlp) _ _
      (Monadicity.leftFibrations_proj _ fun M => kanComplex_underlyingSets (ULiftHom.down.obj M))
  have hD := leftFibrations_deformationsOver (K := K) (proj_linePoint x)
  have hF : leftFibrations (mapsFrom.proj (groundComplex K)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) (underVertex.leftFibrations_forget _)
  have hv : ∀ b : (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) _⦋0⦌,
      ∃ M, moduleVertex M = b := fun b => ⟨nerveEquiv b, nerveEquiv.symm_apply_apply b⟩
  obtain ⟨g, hg⟩ := exists_fibrewiseInverse hR hD (lineDeformations x) fun b => by
    obtain ⟨M, rfl⟩ := hv b
    exact isWeakEquivalence_lineDeformations x M
  refine ⟨proj_linePoint x, fun i => ?_, ⟨0, fun i hi => ?_⟩, (g ≫ moduleMaps K).left, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm
        (ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{u + 1} K))
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).projective
  · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi.ne
  · refine isEquivalenceOver_of_isWeakEquivalence_fibres hD hF (g ≫ moduleMaps K) fun b => ?_
    rw [pathFibreProduct.overFibreMap_comp_eq]
    refine (hg b).comp ?_
    obtain ⟨M, rfl⟩ := hv b
    exact isWeakEquivalence_moduleMaps M

end FurtherNotions

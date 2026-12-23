import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.AcyclicModules
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibrewiseInverse
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CospanLoops

/-!
# The loops model of a local left fibration over modules

The loops at a section of a left fibration `D` that is local over modules, pulled back along the
delooping of
complexes, form a left fibration over complexes.  On normalised chains of simplicial modules it
is weakly equivalent to `D`: this is the extension of `D` to all complexes.

## Main definitions

* `LanglandsSpectral.loopsModel`.

## Main results

* `LanglandsSpectral.IsLocalOverModules.exists_loopsModel_comparison`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry
open scoped ZeroObject

namespace LanglandsSpectral

/-- A map over an identity of the base that is a weak equivalence along it is one over the base. -/
theorem isWeakEquivalence_overFibreMap_of_along {B : SSet.{u}} {X Y : Over B} {w : B ⟶ B}
    (hw : w = 𝟙 B) {φ : X.left ⟶ Y.left} (hφ : φ ≫ Y.hom = X.hom ≫ w) (f : X ⟶ Y)
    (hf : f.left = φ) (b : B _⦋0⦌) (h : HigherCat.IsWeakEquivalence (fibreMapAlong φ hφ b)) :
    HigherCat.IsWeakEquivalence (overFibreMap f b) := by
  subst hw
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp h
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (fibreMapAlong_fst φ hφ b).trans
    ((congrArg (pullback.fst _ _ ≫ ·) hf.symm).trans (pullback.lift_fst _ _ _).symm)

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

/-- The nerve of the delooping of complexes. -/
abbrev deloopedNerve : (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1}) ⟶
    nerve (SimplicialObject (ModuleCat.{u} K)) :=
  nerveMap (deloopedModules K)

/-- **The loops model**: the loops at a section, along the delooping of complexes. -/
abbrev loopsModel
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    Over (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1}) :=
  pullbackOver deloopedNerve (pathFibreProduct s s)

/-- The family of squares of paths, over the simplicial modules. -/
abbrev squareFamily : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⊗
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ⟶
      nerve (SimplicialObject (ModuleCat.{u} K)) :=
  diagramFamily (moduleSquares K)

/-- The family of cospans of paths. -/
abbrev cospanDiagramFamily : nerve (AsSmall.{u + 1} WalkingCospan) ⊗
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ⟶
      nerve (SimplicialObject (ModuleCat.{u} K)) :=
  cospanShape ▷ _ ≫ squareFamily (K := K)

/-- The value of the cospans at an object. -/
theorem alongVertex_cospanDiagramFamily (c : WalkingCospan) :
    alongVertex (cospanDiagramFamily (K := K)) (ComposableArrows.mk₀ (AsSmall.up.obj c)) =
      nerveMap ((moduleSquares K).obj (WithInitial.incl.obj c)) :=
  (restrict_alongVertex _ _ _ (ComposableArrows.ext₀ rfl :
    cospanShape.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c)) =
      ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.incl.obj c)))).trans
    (diagramFamily_at_object _ _)

variable (h : IsLocalOverModules D)
include h

/-- **On normalised chains the loops model is the deformation functor.** -/
theorem IsLocalOverModules.exists_loopsModel_comparison
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    ∃ e : pullbackOver (nerveMap (normalisedChains K)) (loopsModel s) ⟶ D,
      ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b) := by
  have hD := h.leftFibration
  have hid : leftFibrations (Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) :
      SSet.{u + 1}))).hom := (SSet.leftHornInclusions.rlp).id_mem _
  let θ := squareFamily (K := K)
  let θc := cospanDiagramFamily (K := K)
  let Dsq := Over.mk (shapeSections.proj D.hom θ)
  let Dc := Over.mk (shapeSections.proj D.hom θc)
  have hend : cospanEnd θc = nerveMap (normalisedChains K) ≫ deloopedNerve :=
    alongVertex_cospanDiagramFamily WalkingCospan.one
  -- the feet
  have hleft : ∀ b, HigherCat.IsWeakEquivalence
    (toUnit (Limits.pullback D.hom (SSet.const (X := Δ[0])
      ((alongVertex θc (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left))).app _ b)))) :=
    fun b => by
    obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective b
    rw [show alongVertex θc _ = _ from alongVertex_cospanDiagramFamily WalkingCospan.left]
    refine (congrArg (fun x => HigherCat.IsWeakEquivalence (toUnit (Limits.pullback D.hom
      (SSet.const (X := Δ[0]) x)))) (ComposableArrows.ext₀ rfl :
        (nerveMap ((moduleSquares K).obj (WithInitial.incl.obj WalkingCospan.left))).app (op ⦋0⦌)
          (ComposableArrows.mk₀ M) = moduleVertex (((moduleSquares K).obj
            (WithInitial.incl.obj WalkingCospan.left)).obj M))).mpr
        (h.isWeakEquivalence_toUnit_pathModules ((normalisedChains K).obj M))
  have hright : ∀ b, HigherCat.IsWeakEquivalence
    (toUnit (Limits.pullback D.hom (SSet.const (X := Δ[0])
      ((alongVertex θc (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right))).app _ b)))) :=
    fun b => by
    obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective b
    rw [show alongVertex θc _ = _ from alongVertex_cospanDiagramFamily WalkingCospan.right]
    have hz : IsZero (((moduleSquares K).obj (WithInitial.incl.obj WalkingCospan.right)).obj M) :=
      (Functor.isZero_iff _).1 (isZero_zero _) M
    have h0 : IsZero (0 : ModuleCat.{u} K) := isZero_zero _
    have hc : IsZero ((Functor.const SimplexCategoryᵒᵖ).obj (0 : ModuleCat.{u} K)) :=
      Functor.isZero _ fun _ => h0
    refine (congrArg (fun x => HigherCat.IsWeakEquivalence (toUnit (Limits.pullback D.hom
      (SSet.const (X := Δ[0]) x)))) (ComposableArrows.ext₀ rfl :
        (nerveMap ((moduleSquares K).obj (WithInitial.incl.obj WalkingCospan.right))).app (op ⦋0⦌)
          (ComposableArrows.mk₀ M) = moduleVertex (((moduleSquares K).obj
            (WithInitial.incl.obj WalkingCospan.right)).obj M))).mpr
        ((h.isWeakEquivalence_toUnit_iff_of_quasiIso (hc.iso hz).hom inferInstance).1
          (h.zero h0))
  -- the restriction from squares to cospans
  let r : Dsq ⟶ Dc := Over.homMk (shapeSections.restrict D.hom θ cospanShape)
    (shapeSections.restrict_proj _ _ _)
  have hr : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap r b) := fun b => by
    refine shapeSections.isWeakEquivalence_fibre_restrict D.hom θ cospanShape b ?_
    obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective b
    have hS := h.pullback _ (isPullback_moduleSquare M) (fun n => surjective_moduleSquare M n)
    have key : ∀ (d : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ _)
        (d' : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ _) (e : cospanShape ≫ d = d'),
        d = moduleDiagram ((moduleSquares K).flip.obj M) →
          HigherCat.IsWeakEquivalence (mapOver.precomp cospanShape e D.hom) := by
      intro d d' e hd
      subst e hd
      have hloc := hS
      have := fun {A : SSet.{u + 1}}
        (g : A ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) =>
          hD.kanComplex_mapOver g
      rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hloc
      exact hloc
    exact key _ _ _ (diagramFamily_at_parameter _ M)
  -- the value at the apex
  have hstar : alongVertex θ squareApex = 𝟙 _ :=
    (diagramFamily_at_object _ WithInitial.star).trans rfl
  let ev : Dsq ⟶ D := Over.homMk (shapeSections.evalAt D.hom θ squareApex)
    ((shapeSections.evalAt_comp _ _ _).trans
      ((congrArg (shapeSections.proj D.hom θ ≫ ·) hstar).trans (Category.comp_id _)))
  have hev : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap ev b) := fun b =>
    isWeakEquivalence_overFibreMap_of_along hstar (shapeSections.evalAt_comp _ _ _) ev rfl b
      (shapeSections.isWeakEquivalence_fibre_evalAt D.hom θ hD squareApex
        (CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial) b)
  -- loops to sections over the legs, and back
  have hP := pathFibreProduct.leftFibrations_hom s s hid hid hD
  have hlegs : leftFibrations
      (pathFibreProduct (leftValue (D := D) θc) (rightValue θc)).hom :=
    pathFibreProduct.leftFibrations_hom _ _ (shapeSections.leftFibrations_proj _ _ hD)
      (shapeSections.leftFibrations_proj _ _ hD)
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hD)
  obtain ⟨g₂, hg₂⟩ := exists_fibrewiseInverse (shapeSections.leftFibrations_proj _ _ hD) hlegs
    (cospanToLegs (D := D) θc)
    (fun b => isWeakEquivalence_fibre_cospanToLegs θc hD b (hleft b) (hright b))
  obtain ⟨g₃, hg₃⟩ := exists_fibrewiseInverse (shapeSections.leftFibrations_proj _ _ hD)
    (shapeSections.leftFibrations_proj _ _ hD) r hr
  have ι₀ : ∃ i : pullbackOver (nerveMap (normalisedChains K)) (loopsModel s) ⟶
      pullbackOver (cospanEnd θc) (pathFibreProduct s s), IsIso i := by
    rw [hend]
    refine ⟨Over.homMk (Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _)
      (by rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ deloopedNerve) (Limits.pullback.condition
            (f := (loopsModel s).hom)))) (Limits.pullback.lift_snd _ _ _), ?_⟩
    have : IsIso (pullbackLeftPullbackSndIso (pathFibreProduct s s).hom deloopedNerve
        (nerveMap (normalisedChains K))).hom := inferInstance
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (Over.forget _)
      ((congrArg (fun f => IsIso f) ?_).mp this) _
    change _ = Limits.pullback.lift _ _ _
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [pullbackLeftPullbackSndIso_hom_fst]
      exact (Limits.pullback.lift_fst _ _ _).symm
    · rw [pullbackLeftPullbackSndIso_hom_snd]
      exact (Limits.pullback.lift_snd _ _ _).symm
  obtain ⟨i, hi⟩ := ι₀
  have hileft : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
  refine ⟨i ≫ loopsToLegs θc s ≫ g₂ ≫ g₃ ≫ ev, fun b => ?_⟩
  rw [pathFibreProduct.overFibreMap_comp_eq, pathFibreProduct.overFibreMap_comp_eq,
    pathFibreProduct.overFibreMap_comp_eq, pathFibreProduct.overFibreMap_comp_eq]
  exact (HigherCat.isWeakEquivalence_of_isIso (overFibreMap i b)).comp
    ((isWeakEquivalence_fibre_loopsToLegs θc hD b (hleft b) (hright b) s).comp
      ((hg₂ b).comp ((hg₃ b).comp (hev b))))

end LanglandsSpectral

end

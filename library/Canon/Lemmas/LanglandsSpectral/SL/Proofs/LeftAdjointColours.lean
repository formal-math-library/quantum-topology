import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.ColourSquare
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalColours
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.ProjectionFormula
import Canon.Lemmas.LanglandsSpectral.SL.ColourUniversal

/-!
# Left adjoints of pullback on the monoidal homotopy categories of sheaves

For a universally left adjointable map of prestacks over a field of characteristic zero pullback
of sheaves has, on the monoidal homotopy categories, a left adjoint; its universal arrows stay
universal after base change and after tensoring with pulled back sheaves.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `LanglandsSpectral.isRightAdjoint_colourPullback`: the left adjoint.
* `LanglandsSpectral.isUniversalArrowTo_colourPullback_baseChange`: base change.
* `LanglandsSpectral.isUniversalArrowTo_whiskerRight_colourPullback`: the projection formula.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators DerivedGeometry
open DerivedGeometry.Prestack MonoidalCategory Functor.LaxMonoidal
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X V U : Prestack k} {φ : X ⟶ V}
  (hφ : IsUniversallyLeftAdjointable φ)

include hφ in
/-- Pullback along a universally left adjointable map has a left adjoint on colours. -/
theorem isRightAdjoint_colourPullback : (colourPullback hq φ).IsRightAdjoint := by
  obtain ⟨L, ⟨adj⟩⟩ := hφ.exists_adjunction_underlyingPullback
    (underlyingQCat (qcohMonoidal hq X)).property (underlyingQCat (qcohMonoidal hq V)).property
  exact isRightAdjoint_colourMap (C := qcohMonoidal hq V) (D := qcohMonoidal hq X)
    (isSymmetricMonoidalFunctor_pullback hq φ) (L := L) adj

include hφ in
/-- **Base change of left adjoints of pullback, on colours.** -/
theorem isUniversalArrowTo_colourPullback_baseChange (g : U ⟶ V)
    {x : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X))}
    {y : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq V))}
    {u : x ⟶ (colourPullback hq φ).obj y} (hu : (colourPullback hq φ).IsUniversalArrowTo u) :
    (colourPullback hq (fibreProduct.toPathReplacement φ g)).IsUniversalArrowTo
      ((colourPullback hq (fibreProduct.fst φ g)).map u ≫ (colourSquare hq φ g).hom.app y) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  exact isUniversalArrowTo_colourMap_square (isSymmetricMonoidalFunctor_pullback hq φ)
    (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj g))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst φ g))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toPathReplacement φ g))
    (by rw [← pullback_comp, ← pullback_comp, fibreProduct.toPathReplacement_proj])
    (colourSquare hq φ g) (colourSquare_hom_app hq φ g)
    (fun M N η hη _ => (hφ.isLeftAdjointableAt_field (𝟙 V)).isKeptUniversal_proj g hη) hu

include hφ in
/-- **The left projection formula, on colours.** -/
theorem isUniversalArrowTo_whiskerRight_colourPullback
    {x : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X))}
    {y : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq V))}
    {u : x ⟶ (colourPullback hq φ).obj y} (hu : (colourPullback hq φ).IsUniversalArrowTo u)
    (b : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq V))) :
    (colourPullback hq φ).IsUniversalArrowTo
      (u ▷ (colourPullback hq φ).obj b ≫ μ (colourPullback hq φ) y b) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have := isRightAdjoint_colourPullback hq hφ
  obtain ⟨R', u', hu'⟩ : ∃ (R' : _) (u' : x ⊗ (colourPullback hq φ).obj b ⟶
      (colourPullback hq φ).obj R'), (colourPullback hq φ).IsUniversalArrowTo u' :=
    ⟨_, _, (Adjunction.ofIsRightAdjoint (colourPullback hq φ)).isUniversalArrowTo_unit _⟩
  let ι := Σ A : (animatedAlgebras k) _⦋0⦌, Spec A ⟶ V
  let Q := fun i : ι => colourPullback hq (pathReplacement.proj i.2)
  let Q' := fun i : ι => colourPullback hq (fibreProduct.fst φ i.2)
  let Φ' := fun i : ι => colourPullback hq (fibreProduct.toPathReplacement φ i.2)
  let e : ∀ i : ι, Q i ⋙ Φ' i ≅ colourPullback hq φ ⋙ Q' i := fun i =>
    (colourSquare hq φ i.2).symm
  have : ∀ i : ι, NatTrans.IsMonoidal (e i).hom := fun i => by
    dsimp only [e, Iso.symm_hom]
    rw [colourSquare, colourStrictSquare_inv]
    exact isMonoidal_colourStrictSquare _ _ _ _ _
  refine Functor.IsUniversalArrowTo.whiskerRight_of_pointwise (Φ := colourPullback hq φ) e ?_ ?_
    (fun i {a r} v hv c => isUniversalArrowTo_whiskerRight_toPathReplacement
      (isEquivalence_toAnimated k) hq hsm exists_isPresentable_moduleCategory
      (fun R => isStableCategory_moduleCategory R)
      (fun R => ⟨unitObject R, isUnitObject_unitObject R _, isCardinalCompact_unitObject R,
        forall_of_unitObject_of_closed R (isCardinalCompact_shift_unit R)
          (detectsInvertible_unitShifts R)⟩)
      (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK)
      exists_adjunction_baseChange InfinityFoundations.exists_isTriangulated_hoFunctor φ i.2
      _ _ (isSymMonFunctor_pullback hq _) (fun M =>
        let ⟨N, η, hη, _⟩ := isUniversallyLeftAdjointable_iff.1 hφ i.1 i.2 M; ⟨N, η, hη⟩) hv c)
    hu hu'
  · intro a a' d hd
    have := isEquivalence_underlyingToColours (qcohMonoidal hq V)
    obtain ⟨n, rfl⟩ := exists_underlyingToColours_obj_eq _ a
    obtain ⟨n', rfl⟩ := exists_underlyingToColours_obj_eq _ a'
    obtain ⟨d, rfl⟩ := (underlyingToColours (qcohMonoidal hq V)).map_surjective d
    suffices IsIso d from Functor.map_isIso _ _
    refine isIso_of_forall_pullback_spec hq (W := V) d fun A t => ?_
    have := isEquivalence_underlyingToColours (qcohMonoidal hq (pathReplacement t))
    have h₁ : IsIso ((underlyingToColours (qcohMonoidal hq (pathReplacement t))).map
        ((sheafPullback (pathReplacement.proj t)).map d)) :=
      (NatIso.isIso_map_iff (underlyingToColoursIso
        (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj t))) d).1 (hd ⟨A, t⟩)
    have h₂ : IsIso ((sheafPullback (pathReplacement.proj t)).map d) :=
      (Functor.FullyFaithful.ofFullyFaithful
        (underlyingToColours (qcohMonoidal hq (pathReplacement t)))).isIso_of_isIso_map _
    have h : IsIso ((sheafPullback (pathReplacement.proj t) ⋙
        sheafPullback (pathReplacement.incl t)).map d) :=
      @Functor.map_isIso _ _ _ _ _ _ (sheafPullback (pathReplacement.incl t)) _ h₂
    rw [← sheafPullback_comp, pathReplacement.incl_proj] at h
    exact h
  · intro i a r v hv
    exact isUniversalArrowTo_colourPullback_baseChange hq hφ i.2 hv

end LanglandsSpectral

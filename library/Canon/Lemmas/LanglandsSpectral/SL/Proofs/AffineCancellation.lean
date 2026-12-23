import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.InfinityCat.CoCartesianSectionsBaseChange
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Maps between affine stacks over a base are affine

A map whose composite with an affine map is affine is affine: over each affine of the base it is
a map of affines.

See more: Stacks Project, Tag 01SG.

## Main results

* `LanglandsSpectral.isAffineMorphism_of_comp`: left fibrations of simplicial sets.
* `LanglandsSpectral.isAffineMorphism_pathReplacement_proj`: maps of prestacks.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

/-- **Cancellation of affine maps** along a left fibration, over a base with pushouts. -/
theorem isAffineMorphism_of_comp {B U V W : SSet.{u}} [Quasicategory B] [Quasicategory V]
    [Quasicategory W] (hpush : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
    {p : V ⟶ B} (hp : leftFibrations p) {π : U ⟶ V} (hπ : leftFibrations π) {ρ : V ⟶ W}
    (hρ : IsAffineMorphism ρ) (h : IsAffineMorphism (π ≫ ρ)) : IsAffineMorphism π := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun v => ?_
  obtain ⟨s, hs, hsw⟩ := exists_slice_vertex (ρ.app _ v)
  let τ := altSlice.forget (SSet.const (ρ.app _ v) : Δ[0] ⟶ W)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hsnd : leftFibrations (pullback.snd τ ρ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) τ ρ hτ
  have : Quasicategory (pullback τ ρ : SSet.{u}) := quasicategory_of_leftFibrations hsnd
  have hq : leftFibrations (pullback.snd τ ρ ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hsnd hp
  let G := pullback.fst (pullback.snd τ ρ) π
  have hG : leftFibrations G :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ π hπ
  obtain ⟨x, hx, hxv⟩ := SSet.exists_pullback_vertex τ ρ s v hsw
  have hGa : IsAffineMorphism G := isAffineMorphism_of_isStronglyInitial hpush G hq
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hG hq)
    ((exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso τ ρ π)).2
      (h.exists_isStronglyInitial_pullback hτ hs))
    (hρ.exists_isStronglyInitial_pullback hτ hs)
  have := (exists_isStronglyInitial_underObjects_iff_of_isPullback
    (IsPullback.of_hasPullback (pullback.snd τ ρ) π).flip hsnd x).1
      (isAffineMorphism_iff_forall_underObjects.1 hGa x)
  rwa [hxv] at this

variable {k : Type u} [CommRing k]

/-- **A map over a base along which both ends are affine has affine path replacement.** -/
theorem isAffineMorphism_pathReplacement_proj {U V W : DerivedGeometry.Prestack k} (g : U ⟶ V)
    (ρ : V ⟶ W) (hρ : IsAffineMorphism (Hom.points ρ))
    (h : IsAffineMorphism (Hom.points (g ≫ ρ))) :
    IsAffineMorphism (Hom.points (pathReplacement.proj g)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.property
  have : Quasicategory W.points := quasicategory_of_leftFibrations W.property
  have : Quasicategory U.obj.left := quasicategory_of_leftFibrations U.property
  have : Quasicategory (pathFibreProduct (𝟙 V.obj) g.hom).left :=
    quasicategory_of_leftFibrations (pathReplacement g).property
  refine isAffineMorphism_of_comp (animatedAlgebras.hasPushouts k) V.property
    (pathReplacement.leftFibrations_points g) hρ ?_
  refine IsAffineMorphism.of_isEquivalence_comp (i := Hom.points (pathReplacement.incl g)) ?_
    (isEquivalence_section_of_rlp
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom V.property)
      (congrArg Hom.points (pathReplacement.incl_snd g)))
  have e : Hom.points (pathReplacement.incl g) ≫ Hom.points (pathReplacement.proj g) ≫
      Hom.points ρ = Hom.points (g ≫ ρ) := by
    rw [← Category.assoc]
    exact congrArg (fun m => Hom.points m ≫ Hom.points ρ) (pathReplacement.incl_proj g)
  rw [e]
  exact h

end LanglandsSpectral

end

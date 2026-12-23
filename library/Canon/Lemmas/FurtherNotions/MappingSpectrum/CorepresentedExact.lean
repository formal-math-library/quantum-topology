import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.Filtered.IndLeftExact
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowSlice

/-!
# Mapping spaces preserve finite limits

A functor to spaces whose elements have an initial object preserves finite limits, since every
space is the colimit of a constant diagram at the point.  The twisted arrows with a fixed source or
target have such an object, the identity, so a mapping space functor of an infinity-category
preserves finite limits in each variable.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.2.

## Main results

* `FurtherNotions.MappingSpectrum.isLeftExact_of_isStronglyInitial`
* `FurtherNotions.MappingSpectrum.exists_isStronglyInitial_mapsFrom`
* `FurtherNotions.MappingSpectrum.isLeftExact_mapsFrom`, `isLeftExact_mapsInto`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityFoundations

noncomputable section

namespace FurtherNotions.MappingSpectrum

/-- The homotopy of a map to the slice under a vertex that is given by a homotopy. -/
theorem whiskerRight_mk_cylinder {C Z : SSet.{u}} {x : C _⦋0⦌} (G : Z ⊗ Δ[1] ⟶ C)
    (h : ι₀ ≫ G = SSet.const x) : altSliceUnder.mk G h ▷ Δ[1] ≫ altSlice.cylinder x = G := by
  refine (altSlice.lift_cylinder _ _ _ _).trans ?_
  rw [← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp]

/-- **A functor to spaces whose elements have an initial object preserves finite limits.** -/
theorem isLeftExact_of_isStronglyInitial {D : SSet.{w + 1}} [Quasicategory D]
    (G : D ⟶ kanComplexNerve.{w}) {z : (classifiedFibration G) _⦋0⦌}
    (hz : IsStronglyInitial z) : SSet.IsLeftExact G := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  let o := kanComplexNerve.point.{w}
  let s : classifiedFibration G ⟶ altSliceUnder o := pullback.snd _ _
  have hpb : IsPullback s (classifiedFibration.proj G) (altSlice.forget (SSet.const o)) G :=
    (IsPullback.of_hasPullback G _).flip
  let ψ : classifiedFibration G ⟶ underObjects G o :=
    underObjects.mk (classifiedFibration.proj G) (s ▷ Δ[1] ≫ altSlice.cylinder o)
      (by rw [ι₀_comp_assoc, altSlice.ι₀_cylinder, SSet.comp_const])
      (by rw [ι₁_comp_assoc, altSlice.ι₁_cylinder, hpb.w])
  obtain ⟨H, hH₀, hH₁, -⟩ := IsStronglyInitial.exists_contraction hz
  refine isLeftExact_of_finite_cones (fun N _ v => ?_) exists_isColimitCocone_ι₀_eq_const_point
  have hv := underObjects.homotopy_ends v
  let x : N ⟶ classifiedFibration G := hpb.lift (altSliceUnder.mk _ hv.1)
    (v ≫ underObjects.base G _) ((altSliceUnder.mk_forget _ _).trans hv.2)
  have hx : x ≫ ψ = v := underObjects.hom_ext
    (by rw [Category.assoc, underObjects.mk_base, hpb.lift_snd])
    (by rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← comp_whiskerRight_assoc,
      hpb.lift_fst, whiskerRight_mk_cylinder])
  exact ⟨ψ.app _ z, x ▷ Δ[1] ≫ H ≫ ψ,
    by rw [ι₀_comp_assoc, reassoc_of% hH₀, SSet.const_comp, SSet.comp_const],
    by rw [ι₁_comp_assoc, reassoc_of% hH₁, hx]⟩

/-- An initial object of a left fibration gives one of the elements of a functor classifying it. -/
theorem exists_isStronglyInitial_of_isClassifiedBySpaces {D Z : SSet.{w + 1}} [Quasicategory D]
    {t : Z ⟶ D} {F : D ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces t F) {v : Z _⦋0⦌}
    (hv : IsStronglyInitial v) :
    ∃ v', (classifiedFibration.proj F).app _ v' = t.app _ v ∧ IsStronglyInitial v' := by
  obtain ⟨ht, he⟩ := hF
  exact (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff ht
    (SatakeTheory.ClassifiedFibration.leftFibrations_proj F) hv).1 he

/-- The twisted arrows with source `x` have an initial object over `x`, the identity. -/
theorem exists_isStronglyInitial_source {A Z : SSet.{u}} [Quasicategory A] (x : A.op _⦋0⦌)
    {i : Z ⟶ edgewiseSubdivision.obj A} {t : Z ⟶ A}
    (h : IsPullback i t A.twistedDiagonal (lift (SSet.const x) (𝟙 A))) :
    ∃ v : Z _⦋0⦌, t.app _ v = opObjEquiv x ∧ IsStronglyInitial v := by
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨b, hb, hba⟩ := underObjects.isStronglyInitial_id a
  obtain ⟨f, hf, -, hfi⟩ := SatakeTheory.exists_isEquivalence_sourceFibre h
    (underObjects.leftFibrations_base (𝟙 A) a) hb hba
  exact ⟨_, (congrArg (fun φ => φ.app _ b) hf).trans hba,
    SatakeTheory.isStronglyInitial_sourceFibre h hfi⟩

/-- The twisted arrows with target `y` have an initial object over `y`, the identity. -/
theorem exists_isStronglyInitial_target {A Z : SSet.{u}} [Quasicategory A] (y : A _⦋0⦌)
    {i : Z ⟶ edgewiseSubdivision.obj A} {t : Z ⟶ A.op}
    (h : IsPullback i t A.twistedDiagonal (lift (𝟙 A.op) (SSet.const y))) :
    ∃ v : Z _⦋0⦌, t.app _ v = opObjEquiv.symm y ∧ IsStronglyInitial v := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  let x : A.op.op _⦋0⦌ := opObjEquiv.symm (opObjEquiv.symm y)
  let o := opFunctorCompOpFunctorIso.app A
  let σ : A.op.op ⊗ A.op ≅ A.op ⊗ A := β_ _ _ ≪≫ whiskerLeftIso A.op o
  refine exists_isStronglyInitial_source x (i := i ≫ (TwistedArrow.flipIso A).inv) (t := t)
    (h.of_iso (Iso.refl _) (TwistedArrow.flipIso A).symm (Iso.refl _) σ.symm (by simp) (by simp)
      ?_ ?_)
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, TwistedArrow.flipIso_hom_source]
      simp [σ]
    · rw [Category.assoc, TwistedArrow.flipIso_hom_target]
      simp [σ, o]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, Iso.refl_hom, Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [σ]
    · simp only [σ, Iso.trans_hom, whiskerLeftIso_hom, lift_braiding_hom_assoc, lift_whiskerLeft,
        lift_snd, const_comp]
      rfl

variable {C : SSet.{w + 1}} [Quasicategory C] {F : C.op ⊗ C ⟶ kanComplexNerve.{w}}

/-- **The spaces of maps out of `x` are corepresented by `x`.** -/
theorem exists_isStronglyInitial_mapsFrom (hF : IsClassifiedBySpaces (SSet.twistedDiagonal C) F)
    (x : C.op _⦋0⦌) :
    ∃ v, (classifiedFibration.proj (lift (SSet.const x) (𝟙 C) ≫ F)).app _ v = opObjEquiv x ∧
      IsStronglyInitial v := by
  have h := IsPullback.of_hasPullback C.twistedDiagonal (lift (SSet.const x) (𝟙 C))
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_source x h
  rw [← hv]
  exact exists_isStronglyInitial_of_isClassifiedBySpaces (isClassifiedBySpaces_comp hF h) hv'

/-- **The spaces of maps out of a fixed object preserve finite limits.** -/
theorem isLeftExact_mapsFrom (hF : IsClassifiedBySpaces (SSet.twistedDiagonal C) F)
    (x : C.op _⦋0⦌) : SSet.IsLeftExact (lift (SSet.const x) (𝟙 C) ≫ F) := by
  obtain ⟨v, -, hv⟩ := exists_isStronglyInitial_mapsFrom hF x
  exact isLeftExact_of_isStronglyInitial _ hv

/-- **The spaces of maps into a fixed object take finite colimits to limits.** -/
theorem isLeftExact_mapsInto (hF : IsClassifiedBySpaces (SSet.twistedDiagonal C) F)
    (y : C _⦋0⦌) : SSet.IsLeftExact (lift (𝟙 C.op) (SSet.const y) ≫ F) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have h := IsPullback.of_hasPullback C.twistedDiagonal (lift (𝟙 C.op) (SSet.const y))
  obtain ⟨v, -, hv⟩ := exists_isStronglyInitial_target y h
  obtain ⟨v', -, hv'⟩ := exists_isStronglyInitial_of_isClassifiedBySpaces
    (isClassifiedBySpaces_comp hF h) hv
  exact isLeftExact_of_isStronglyInitial _ hv'

end FurtherNotions.MappingSpectrum

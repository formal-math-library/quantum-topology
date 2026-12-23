import Canon.Lemmas.DerivedGeometry.Sieves.InitialTransfer
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.SquareBaseChange

/-!
# Reflections onto full parts

An arrow from an object `a` to a full part that is strongly initial among the arrows from `a` to
the part is a universal arrow to its inclusion.  When every object has a universal arrow to the
part, the inclusion has a left adjoint.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isUniversalArrow_map_sliceEnd`: universal arrows.
* `FurtherNotions.LocallyFiniteScheme.exists_isLeftAdjoint_of_isUniversalArrow`: left adjoints.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

/-- A functor with universal arrows from all objects has a left adjoint. -/
theorem exists_isLeftAdjoint_of_isUniversalArrow {D Q : SSet.{u}} [hD : SSet.Quasicategory D]
    [hQ : SSet.Quasicategory Q] (G : D ⟶ Q)
    (h : ∀ a : Q _⦋0⦌, ∃ (d : D _⦋0⦌) (e : SSet.Edge a (G.app _ d)), IsUniversalArrow G e) :
    ∃ θ : Q ⟶ D, IsLeftAdjoint θ G := by
  have key : ∀ a : Q _⦋0⦌, ∃ v : (underObjects G a) _⦋0⦌, IsStronglyInitial v := fun a => by
    obtain ⟨d, e, he⟩ := h a
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow he⟩
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects
    (C := (⟨Q, hQ⟩ : SSet.QCat.{u})) (D := (⟨D, hD⟩ : SSet.QCat.{u})) (ObjectProperty.homMk G) key
  exact ⟨F.hom, hF⟩

variable {Q : SSet.{u}} [SSet.Quasicategory Q] {P : Set (Q _⦋0⦌)} {a : Q _⦋0⦌}

/-- An object is the end of a strongly initial arrow out of it. -/
theorem exists_isStronglyInitial_sliceEnd (a : Q _⦋0⦌) :
    ∃ i : (slice a) _⦋0⦌, IsStronglyInitial i ∧ (sliceEnd a).app _ i = a := by
  have := isIso_altSliceOfSlice a
  have e : inv (altSliceOfSlice a) ≫ sliceEnd a = altSlice.forget _ := by
    rw [IsIso.inv_comp_eq, altSliceOfSlice, altSlice.lift_forget']
  refine ⟨_, (isStronglyInitial_app_iff_of_isIso (inv (altSliceOfSlice a)) _).2
    (HomInitial.isStronglyInitial_identity a), ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) _).trans
    (SSet.yonedaEquiv_const a)

/-- **A strongly initial arrow to a full part is universal.** -/
theorem isUniversalArrow_map_sliceEnd {i c : (slice a) _⦋0⦌} (hi : IsStronglyInitial i)
    (hc : (sliceEnd a).app _ c ∈ P)
    (h : IsStronglyInitial
      (X := (fullSubcomplex (slice a) {b | (sliceEnd a).app _ b ∈ P} : SSet.{u}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩) (f : SSet.Edge i c) :
    IsUniversalArrow (fullSubcomplex Q P).ι
      (d := ⟨(sliceEnd a).app _ c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩)
      (f.map (sliceEnd a)) := by
  have hQP : SSet.Quasicategory (fullSubcomplex Q P : SSet.{u}) := quasicategory_fullSubcomplex P
  have e₀ : (fullSubcomplex Q P).preimage (sliceEnd a) =
      fullSubcomplex (slice a) {b | (sliceEnd a).app _ b ∈ P} :=
    (DerivedGeometry.preimage_fullSubcomplex_eq (sliceEnd a) (𝟙 _) (P := P)
      (Q := {b | (sliceEnd a).app _ b ∈ P}) fun _ => Iff.rfl).trans (Subfunctor.ext rfl)
  have h' : ∀ A : (slice a).Subcomplex,
      A = fullSubcomplex (slice a) {b | (sliceEnd a).app _ b ∈ P} →
      ∃ v : (A : SSet.{u}) _⦋0⦌, IsStronglyInitial v ∧ v.1 = c := by
    rintro _ rfl
    exact ⟨_, h, rfl⟩
  obtain ⟨w, hw, rfl⟩ := h' _ e₀
  have sq := isPullback_fromPreimage (sliceEnd a) (fullSubcomplex Q P)
  let v := sq.isoPullback.hom.app _ w
  have hv : IsStronglyInitial v := (isStronglyInitial_app_iff_of_isIso sq.isoPullback.hom _).2 hw
  have hv₁ : (pullback.fst (sliceEnd a) (fullSubcomplex Q P).ι).app _ v = w.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.isoPullback_hom_fst (op ⦋0⦌)) w
  have hv₂ : (pullback.snd (sliceEnd a) (fullSubcomplex Q P).ι).app _ v =
      ⟨(sliceEnd a).app _ w.1, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.isoPullback_hom_snd (op ⦋0⦌)) w
  have key := isUniversalArrow_of_isStronglyInitial_pullback (leftFibrations_sliceEnd a) hi v
    (f.ofEq rfl hv₁.symm)
    ((f.map (sliceEnd a)).ofEq rfl (congrArg ((fullSubcomplex Q P).ι.app _) hv₂.symm)) rfl hv
  exact key.ofEq rfl hv₂

end FurtherNotions.LocallyFiniteScheme

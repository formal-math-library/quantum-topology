import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.LanglandsStatement.SpectralAction.PoincareObject
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsAlong
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentingEdge
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.UniversalGenerators

/-!
# The universal arrow of a corepresenting object

Let a functor from half-twisted crystals to complexes be the maps from a sheaf `y` to the inverse
images of the crystals.  If a half-twisted crystal `A` corepresents it, then `A` is the value at `y`
of the partial left adjoint of inverse image: there is a universal arrow from `y` to the inverse
image of `A`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3.

## Main results

* `LanglandsStatement.IsCorepresentedBy.exists_isUniversalArrow`: the universal arrow.
* `LanglandsStatement.IsCorepresentedBy.nonempty_iso`: corepresenting objects are unique.
* `LanglandsStatement.IsCorepresentedBy.isCardinalCompact`: they are compact if one of them is.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections (mapHo_id)
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf toPoint point)
open MainEquivalence.VacuumUnique (IsMapsAlong)

namespace LanglandsStatement

/-- Let `c` be right adjoint to `Ψ`, and on the values of `Q` right adjoint to `Ψ'`.  Then `Ψ z` has
a universal arrow to it from `Ψ' z`, along `Q`. -/
theorem exists_isUniversalArrow_of_isRightAdjointOn {C D M : SSet.{u + 1}} [Quasicategory C]
    (hM : IsStableCategory M) (hD : IsStableCategory D) {Ψ : C ⟶ M} {Ψ' : C ⟶ D} {Q : M ⟶ D}
    {c : M ⟶ C} (hQ : SSet.PreservesSmallColimits.{u} Q) (hc : IsRightAdjointOn Ψ (𝟙 _) c)
    (hc' : IsRightAdjointOn Ψ' Q c) {z : C _⦋0⦌} {A : M _⦋0⦌} {y : D _⦋0⦌}
    (a : (mapHo Ψ).obj (hoObj z) ≅ hoObj A) (e : (mapHo Ψ').obj (hoObj z) ≅ hoObj y) :
    ∃ w : Edge y (Q.app _ A), IsUniversalArrow Q w := by
  have := hM.quasicategory
  have := hD.quasicategory
  obtain ⟨ε, hε⟩ := SatakeTheory.CoarseFunctor.exists_bijective_of_isRightAdjointOn hc'
  obtain ⟨δ, hδ⟩ : ∃ δ : mapHo c ⋙ mapHo Ψ ⟶ 𝟭 _, ∀ v z, Function.Bijective
      fun g : v ⟶ (mapHo c).obj z => (mapHo Ψ).map g ≫ δ.app z :=
    mapHo_id M ▸ SatakeTheory.CoarseFunctor.exists_bijective_of_isRightAdjointOn hc
  obtain ⟨u, hu⟩ := SatakeTheory.CoarseFunctor.exists_corepresentingArrow ε δ hε hδ (hoObj z)
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq (E := D) (x := y) (y := Q.app _ A)
    (e.inv ≫ u ≫ (mapHo Q).map a.hom)
  refine ⟨w, SatakeTheory.isUniversalArrow_of_isUniversalArrowTo hM hD hQ (fun m => ?_) ?_⟩
  · have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
    exact Countable.toSmall _
  · exact (congrArg (fun t => (mapHo Q).IsUniversalArrowTo t) hw).mpr
      ((Functor.IsUniversalArrowTo.precomp_iff _ _).2
        ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hu))

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {A A' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

/-- **The universal arrow of a corepresenting object**: if `c` gives the maps from `y` to the
inverse images of half-twisted crystals and `A` corepresents `c`, then there is a universal arrow
from `y` to the inverse image of `A`. -/
theorem IsCorepresentedBy.exists_isUniversalArrow (hA : IsCorepresentedBy c A) {Y : Prestack k}
    (f : Y ⟶ (squareRootGerbe L).deRham) {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsMapsAlong (toPoint Y) y ((halfTwisted L).ι ≫ underlyingPullback f) c) :
    ∃ a : Edge y (((halfTwisted L).ι ≫ underlyingPullback f).app _ A),
      IsUniversalArrow ((halfTwisted L).ι ≫ underlyingPullback f) a := by
  have := Prestack.quasicategory_qcoh (point k)
  have := Prestack.quasicategory_qcoh Y
  obtain ⟨Ψ, hΨ, hc⟩ := hA
  obtain ⟨Ψ', hΨ', hc'⟩ := hy
  obtain ⟨a⟩ := SatakeTheory.CoarseFunctor.nonempty_iso_of_isTensorWith hΨ
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hΨ'
  have : IsIso (HomotopyCategory.homMk e.toTruncated) := (isInvertibleEdge_iff_isIso_class e).1 he
  let i := asIso (HomotopyCategory.homMk e.toTruncated)
  exact exists_isUniversalArrow_of_isRightAdjointOn (isStableCategory_halfTwisted L)
    (Prestack.isStableCategory_qcoh Y)
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L)
      (Prestack.preservesSmallColimits_underlyingPullback_field f))
    hc hc' a i

/-- A functor equivalent to one that `A` corepresents is corepresented by `A`. -/
theorem IsCorepresentedBy.of_areNaturallyEquivalent (hA : IsCorepresentedBy c A)
    (h : AreNaturallyEquivalent c' c) : IsCorepresentedBy c' A := by
  obtain ⟨Ψ, hΨ, hc⟩ := hA
  let P : SSet.QCat.{u + 1} := ⟨(QCoh (point k) : SSet.{u + 1}), Prestack.quasicategory_qcoh _⟩
  let H : SSet.QCat.{u + 1} := ⟨(halfTwisted L : SSet.{u + 1}), quasicategory_halfTwisted⟩
  obtain ⟨adj⟩ := nonempty_adjunction_of_isRightAdjointOn (C := P) (D := H)
    (Ψ := ObjectProperty.homMk Ψ) (c := ObjectProperty.homMk c) hc
  exact ⟨Ψ, hΨ, (isRightAdjointOn_iff adj (𝟙 _) c').2 h⟩

/-- An object isomorphic to one that corepresents `c` corepresents `c`. -/
theorem IsCorepresentedBy.of_iso (hA : IsCorepresentedBy c A) (i : hoObj A ≅ hoObj A') :
    IsCorepresentedBy c A' := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  obtain ⟨Ψ, hΨ, hc⟩ := hA
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso ((mapHo (halfTwisted L).ι).mapIso i)
  exact ⟨Ψ, hΨ.congr
    (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _)
    (areNaturallyEquivalent_refl _)
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he)
    (areNaturallyEquivalent_refl _), hc⟩

/-- **Corepresenting objects are unique** up to isomorphism. -/
theorem IsCorepresentedBy.nonempty_iso (hA : IsCorepresentedBy c A) (hA' : IsCorepresentedBy c A') :
    Nonempty (hoObj A ≅ hoObj A') := by
  obtain ⟨Ψ, hΨ, hc⟩ := hA
  obtain ⟨Ψ', hΨ', hc'⟩ := hA'
  let P : SSet.QCat.{u + 1} := ⟨(QCoh (point k) : SSet.{u + 1}), Prestack.quasicategory_qcoh _⟩
  let H : SSet.QCat.{u + 1} := ⟨(halfTwisted L : SSet.{u + 1}), quasicategory_halfTwisted⟩
  obtain ⟨adj⟩ := nonempty_adjunction_of_isRightAdjointOn (C := P) (D := H)
    (Ψ := ObjectProperty.homMk Ψ) (c := ObjectProperty.homMk c) hc
  obtain ⟨adj'⟩ := nonempty_adjunction_of_isRightAdjointOn (C := P) (D := H)
    (Ψ := ObjectProperty.homMk Ψ') (c := ObjectProperty.homMk c) hc'
  obtain ⟨a⟩ := SatakeTheory.CoarseFunctor.nonempty_iso_of_isTensorWith hΨ
  obtain ⟨a'⟩ := SatakeTheory.CoarseFunctor.nonempty_iso_of_isTensorWith hΨ'
  exact ⟨a.symm ≪≫ (adj.homotopyCategoryAdjunction.leftAdjointUniq
    adj'.homotopyCategoryAdjunction).app (hoObj (structureSheaf (point k))) ≪≫ a'⟩

/-- An object that corepresents a functor corepresented by a compact object is compact. -/
theorem IsCorepresentedBy.isCardinalCompact (hA : IsCorepresentedBy c A)
    (hc : IsCompactlyCorepresented c) : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A := by
  have := (isStableCategory_halfTwisted L).quasicategory
  obtain ⟨A', Ψ, hA', hΨ, hR⟩ := hc
  obtain ⟨i⟩ := hA.nonempty_iso ⟨Ψ, hΨ, hR⟩
  exact isCardinalCompact_of_retract i.retract hA'

end LanglandsStatement

end

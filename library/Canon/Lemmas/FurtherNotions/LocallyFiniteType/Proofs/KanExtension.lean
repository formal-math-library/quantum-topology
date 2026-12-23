import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassifyingFunctor
import Canon.Lemmas.InfinityCat.SpacesColimits.Proofs.Extended
import Canon.Lemmas.Links2.Proofs.KanExtension.FullPart
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.LeftKanExtension

/-!
# Prestacks locally of finite type as functors to spaces

Let `k` be a Noetherian `ℚ`-algebra, for instance a field of characteristic zero, and read a
prestack on the `n`-truncated algebras as a functor to spaces.  It takes filtered colimits of
`n`-truncated algebras to colimits of spaces exactly when it is the left Kan extension of its
restriction to the algebras of finite type.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Definition 1.6.1 and Corollary 1.6.4.

## Main results

* `exists_isClassifiedBySpaces_truncated`: the functor to spaces of a prestack.
* `isColimitCocone_comp_iff_pointsAtStart`: when the functor takes a cocone to a colimit of spaces.
* `preservesFilteredColimitsOfTruncated_iff_isPointwiseLeftKanExtension`: the comparison.
* `isLeftKanExtendedFromFinite_iff_isPointwiseLeftKanExtension`: left Kan extensions of left
  fibrations and of functors to spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityFoundations (IsClassifiedBySpaces IsPointwiseLeftKanExtension)
open InfinityCat.KanExtensions (IsExtendedAt)
open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k] {Y : Prestack k} {n : ℕ}
  {Ψ : (truncated (k := k) n : SSet.{u + 1}) ⟶ kanComplexNerve.{u}}

/-- **Colimits of spaces and points of a prestack.** The functor that a prestack gives on the
`n`-truncated algebras carries a cocone on a small filtered diagram to a colimit of spaces exactly
when the points over the diagram are weakly equivalent to those over the cocone. -/
theorem isColimitCocone_comp_iff_pointsAtStart
    (hΨ : IsClassifiedBySpaces (restrictedPoints.base Y (truncated n).ι) Ψ) {J : Type u}
    [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) :
    InfinityCat.IsColimitCocone (h ≫ Ψ) (Ψ.app _ x) ↔
      SSet.IsWeakEquivalence (pointsAtStart Y (h ≫ (truncated n).ι)) := by
  have := animatedAlgebras.quasicategory k
  have := small_nerve_asSmall.{u} J
  exact ((InfinityCat.isColimitCocone_comp_iff_of_isClassifiedBySpaces hΨ
    isCardinalFiltered_aleph0_nerve hx).trans
      (InfinityCat.isWeakEquivalence_start_point_iff _ h).symm).trans
        (isWeakEquivalence_start_iff_pointsAtStart Y h)

/-- A prestack whose spaces of points are essentially small gives a functor to spaces on the
`n`-truncated algebras. -/
theorem exists_isClassifiedBySpaces_truncated (Y : Prestack k) (n : ℕ)
    (hY : ∀ A, InfinityCat.HasSmallCells.{u} (pointsAt Y A : SSet.{u + 1})) :
    ∃ Ψ : (truncated (k := k) n : SSet.{u + 1}) ⟶ kanComplexNerve.{u},
      IsClassifiedBySpaces (restrictedPoints.base Y (truncated n).ι) Ψ := by
  have := animatedAlgebras.quasicategory k
  exact ComplementaryLemmas.LeftFibration.exists_isClassifiedBySpaces (leftFibrations_base Y) fun A =>
    LanglandsSpectral.hasSmallCells_of_iso
      (InfinityCat.fibreIsoOfIsPullback (isPullback_point _ _) A) (hY A.1)

variable [Algebra ℚ k] [IsNoetherianRing k]

/-- **Locally of finite type means left Kan extended from the algebras of finite type.** The functor
to spaces that a prestack gives on the `n`-truncated algebras is the left Kan extension of its
restriction to the algebras of finite type exactly when the prestack takes filtered colimits of
`n`-truncated algebras to colimits. -/
theorem preservesFilteredColimitsOfTruncated_iff_isPointwiseLeftKanExtension
    (hΨ : IsClassifiedBySpaces (restrictedPoints.base Y (truncated n).ι) Ψ) :
    Y.PreservesFilteredColimitsOfTruncated n ↔
      IsPointwiseLeftKanExtension (finiteTruncated k n).ι ((finiteTruncated k n).ι ≫ Ψ) Ψ
        (fst _ _ ≫ (finiteTruncated k n).ι ≫ Ψ) := by
  have := animatedAlgebras.quasicategory k
  have := kanComplexNerve_isQuasicategory.{u}
  let P (A : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌) : Prop := IsAlmostFiniteType A.1
  have hP := (Published2.Links.KanExtension.forall_isExtendedAt_iff P Ψ).symm
  rw [InfinityCat.FullPart.fullSubcomplex_o_eq P] at hP
  refine Iff.trans ?_ hP.symm
  have key {J : Type u} [SmallCategory J] [IsFiltered J]
      {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
      {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hx : InfinityCat.IsColimitCocone h x)
      (hh : ∀ v, IsExtendedAt P Ψ ((ι₀ ≫ h).app _ v)) :
      IsExtendedAt P Ψ x ↔ SSet.IsWeakEquivalence (pointsAtStart Y (h ≫ (truncated n).ι)) := by
    refine (InfinityCat.isExtendedAt_iff_isColimitCocone Ψ (isWeakEquivalence_toUnit_nerve J)
      (nerveEquiv.symm IsFiltered.nonempty.some) hx.1 hh fun s hs => ?_).trans
        (isColimitCocone_comp_iff_pointsAtStart hΨ hx.1)
    obtain ⟨e, he, hes⟩ : ∃ e : (Δ[0] : SSet.{u + 1}) ⟶ InfinityCat.altSlice (SSet.const s),
        leftAnodyne e ∧ e ≫ InfinityCat.altSlice.forget _ = SSet.const s :=
      ⟨_, (InfinityCat.HomInitial.isStronglyInitial_identity s).leftAnodyne,
        (yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv_const s)).trans (InfinityCat.altSliceOver.yonedaEquiv_symm_eq_const s))⟩
    refine (InfinityCat.isWeakEquivalence_start_point_iff _ h).1
      (isWeakEquivalence_start_of_leftAnodyne (InfinityCat.altSlice.leftFibrations_forget _) he
        fun y => ?_)
    rw [hes, InfinityCat.const_app_vertex]
    exact corepresentedPreserves_of_spec
      (preservesFilteredColimitsOfTruncated_of_isAlmostFiniteType hs n) hx
  refine ⟨fun hY x => ?_, fun hE J _ _ h x hx => (key hx fun v => hE _).1 (hE x)⟩
  obtain ⟨J, _, _, h, hx, hf⟩ := isFilteredColimitOfFinite x
  exact (key hx fun v => InfinityCat.FullPart.isExtendedAt_of_mem P Ψ (hf v)).2 (hY J h x hx)

/-- **Left Kan extensions of left fibrations and of functors to spaces.** The points of a prestack
over the `n`-truncated algebras are left Kan extended from the algebras of finite type exactly when
the functor to spaces that they form is. -/
theorem isLeftKanExtendedFromFinite_iff_isPointwiseLeftKanExtension
    (hΨ : IsClassifiedBySpaces (restrictedPoints.base Y (truncated n).ι) Ψ) :
    Y.IsLeftKanExtendedFromFinite n ↔
      IsPointwiseLeftKanExtension (finiteTruncated k n).ι ((finiteTruncated k n).ι ≫ Ψ) Ψ
        (fst _ _ ≫ (finiteTruncated k n).ι ≫ Ψ) :=
  (preservesFilteredColimitsOfTruncated_iff_isLeftKanExtendedFromFinite n Y).symm.trans
    (preservesFilteredColimitsOfTruncated_iff_isPointwiseLeftKanExtension hΨ)

end FurtherNotions.LocallyFiniteType

end

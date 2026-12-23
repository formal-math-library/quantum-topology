import Canon.Lemmas.InfinityCat.Filtered.FunctorCommaColimit
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.PointCompact.CorepresentedStart
import Canon.Lemmas.FurtherNotions.PointCompact.StartInclusion

/-!
# The point is a compact space

The universe of left families is the ∞-category of spaces, and its tautological left fibration is
corepresented by the point.  Total objects over colimit cocones show that this fibration takes
filtered colimits to colimits, so the point is compact (Lurie, *Higher topos theory*,
Section 5.3.4).

## Main results

* `FurtherNotions.isWeakEquivalence_start_spaceFamily`: the tautological left fibration.
* `FurtherNotions.isCardinalCompact_point`: the point is compact.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityCat.LeftStraighten Family InfinityFoundations
  FoundationalLemmas.SigmaInfinity

noncomputable section

namespace FurtherNotions

/-- Colimit cocones restrict along isomorphisms of shapes. -/
theorem isColimitCocone_whiskerRight_of_iso {C K L : SSet.{u}} [Quasicategory C] (e : L ≅ K)
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (e.hom ▷ Δ[1] ≫ h) x :=
  (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
    (isCofinal_of_retraction _ e.inv e.hom_inv_id (fst _ _) (ι₀_fst _) (by simp) (by simp)) hh.1).2
    hh

/-- The part of a base change along a cocone on isomorphic shapes. -/
theorem isWeakEquivalence_start_of_iso {B K L X : SSet.{u}} {p : X ⟶ B} (e : L ≅ K)
    {h : K ⊗ Δ[1] ⟶ B}
    (H : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p (e.hom ▷ Δ[1] ≫ h)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p (legMap h)) ι₀) := by
  have : ∀ X : SSet.{u}, IsIso (snd (Δ[0] : SSet.{u}) X) := fun X =>
    ⟨lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X), CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
  let d := e ≪≫ (asIso (snd (Δ[0] : SSet.{u}) K)).symm
  have hd : d.hom ≫ snd (Δ[0] : SSet.{u}) K = e.hom := by simp [d]
  refine isWeakEquivalence_fst_of_iso (whiskerRightIso d Δ[1]) d ?_ (ι₀_comp _) H
  rw [whiskerRightIso_hom, ← comp_whiskerRight_assoc, hd]

/-- **The tautological family of spaces takes filtered colimits to colimits.** -/
theorem isWeakEquivalence_start_spaceFamily {K : SSet.{u + 1}} [∀ n, Small.{u} (K.obj n)]
    (hK : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K) {h : K ⊗ Δ[1] ⟶ leftUniverse.{u}}
    {x : leftUniverse.{u} _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd spaceFamily.{u}.proj (legMap h)) ι₀) := by
  have : Quasicategory leftUniverse.{u} := exists_universe_equivalence.1
  obtain ⟨S, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{u + 1, u} K
  have := hK.1
  obtain ⟨k, -⟩ := exists_cylinder_of_isCardinalFiltered hK (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
    (Subcomplex.isInitialBot.to _)
  have hconst := GluedExcision.isColimitCocone_const_of_isContractible
    (isContractible_of_finite_nullhomotopic (exists_cylinder_of_isCardinalFiltered hK)) k x
  have key := isColimitCocone_whiskerRight_of_iso e hconst
  rw [comp_const] at key
  exact isWeakEquivalence_start_of_iso e
    (isWeakEquivalence_start_of_isColimitCocone (isColimitCocone_whiskerRight_of_iso e hh) key)

variable {E : Family (Δ[0] : SSet.{u})} {hE : E.IsLeft}

/-- **A family with a single member is a compact object of the universe of left families.** -/
theorem isCardinalCompact_universeVertex (hP : IsPointFamily E) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (universeVertex E hE) := by
  have : Quasicategory (universeOf.{u} (fun _ e => e.IsLeft) IsLeft.property) :=
    exists_universe_equivalence.1
  obtain ⟨t, ht, htE⟩ := exists_isStronglyInitial_of_isPointFamily (hE := hE) hP
  exact htE ▸ isCardinalCompact_of_isWeakEquivalence_start leftFibrations_universalFamily ht
    fun K _ h x hK hh => isWeakEquivalence_start_spaceFamily hK hh

/-- **The point is a compact object of the ∞-category of spaces.** -/
theorem isCardinalCompact_point :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 kanComplexNerve.point.{u} := by
  have : Quasicategory infinityCategoryOfSpaces.{u} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨-, Φ, E, hE, hΦ, hP, ⟨i⟩⟩ := exists_universe_equivalence.{u}
  exact isCardinalCompact_of_retract (Retract.ofIso i.symm)
    ((hΦ.isCardinalCompact_iff _ _).2 (isCardinalCompact_universeVertex hP))

end FurtherNotions

end

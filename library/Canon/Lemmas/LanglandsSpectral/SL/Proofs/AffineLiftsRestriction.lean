import Canon.Lemmas.LanglandsSpectral.SL.AlgebrasInSections
import Canon.Lemmas.LanglandsSpectral.SL.LiftsRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FullyFaithfulPullback
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LiftsDgPoints
import Canon.Lemmas.LanglandsSpectral.SL.UniversalElement

/-!
# Lifts of affine maps along a map with fully faithful pullback of algebras

Let the dg points of a left fibration over a prestack `P` have a coCartesian family of algebras
with a structure map whose composites at initial points are initial, as for an affine morphism,
where it is the pushforward of the structure sheaf.  Then restriction of lifts along a map to `P`
is bijective on classes as soon as restriction of coCartesian sections of algebras along it is
bijective on morphisms.

## Main results

* `LanglandsSpectral.isCoCartesianEdge_unitAlgebras`: the units move coCartesianly.
* `LanglandsSpectral.bijective_mapπ₀_precomp_of_structureMap`: the statement.
* `LanglandsSpectral.bijective_mapπ₀_precomp_of_full_faithful`: along a map with fully faithful
  pullback of sheaves.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.sectionsAt DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.MarkedPair (sectionsOver restriction)
open LanglandsSpectral.StructureArrows (HasInitialComposites structureUnder)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The algebras over themselves move along coCartesian edges. -/
theorem isCoCartesianEdge_unitAlgebras (e : (DGAlgebra k) _⦋1⦌) :
    IsCoCartesianEdge (algebraFamilyProj k) ((unitAlgebras k).app _ e) := by
  have h : NFin.{u + 1} ◁ unitAlgebras k ≫ algebraTuples k =
      (β_ NFin.{u + 1} (DGAlgebra k)).hom ≫ UnitPower.section_ k := by
    rw [algebraTuples, ← MonoidalClosed.uncurry_natural_left, algebraFamilyFunctor, unitAlgebras,
      Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  refine (isCoCartesianEdge_algebraFamily_iff _).2 fun l => ?_
  let x : (NFin.{u + 1} ⊗ DGAlgebra k : SSet.{u + 1}) _⦋1⦌ := (NFin.{u + 1}.σ 0 l, e)
  have hx : (NFin.{u + 1} ◁ unitAlgebras k ≫ algebraTuples k).app _ x =
      ((β_ NFin.{u + 1} (DGAlgebra k)).hom ≫ UnitPower.section_ k).app _ x := by rw [h]
  exact cast (congrArg (IsCoCartesianEdge _) hx.symm) (UnitPower.isCoCartesianEdge_section _)

variable {P Q : Prestack k}

/-- **Lifts do not change along a map with fully faithful pullback of algebras.** -/
theorem bijective_mapπ₀_precomp_of_structureMap (f : Q ⟶ P) {E E' : SSet.{u + 1}}
    {q : E ⟶ P.points} (hq : SSet.leftFibrations q) {q' : E' ⟶ (dgPoints P : SSet.{u + 1})}
    {e : E' ⟶ E} (sq : IsPullback e q' q ((dgPoints P).ι ≫ fst _ _))
    (C : (dgPoints P : SSet.{u + 1}) ⟶ algebraFamily k)
    (hC : C ≫ algebraFamilyProj k = dgPoints.algebra P)
    (hCc : ∀ σ, IsCoCartesianEdge (algebraFamilyProj k) (C.app _ σ))
    (m : E' ⟶ sectionArrows (algebraFamilyProj k) C (dgPoints.algebra P ≫ unitAlgebras k))
    (hm : m ≫ sectionArrows.proj (algebraFamilyProj k) C (dgPoints.algebra P ≫ unitAlgebras k) = q')
    (hy : ∀ y, ∃ u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects q' y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧ HasInitialComposites (u ≫ structureUnder m hm y))
    (hff : ∀ a b : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra P)) _⦋0⦌,
      Function.Bijective fun φ : Truncated.HomotopyCategory.mk
          (V := (truncation 2).obj (sectionsOver (algebraFamilyProj k) (dgPoints.algebra P))) a ⟶
            Truncated.HomotopyCategory.mk b =>
        (Truncated.mapHomotopyCategory ((truncation 2).map (restriction (algebraFamilyProj k)
          (dgPointsMap f) (dgPointsMap_algebra f)))).map φ) :
    Function.Bijective (SSet.mapπ₀ (mapOver.precomp (Hom.points f) (Category.comp_id _) q)) := by
  refine bijective_mapπ₀_precomp_of_dgPoints f hq sq ?_
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := hp.1
  have hqc : ∀ {L : SSet.{u + 1}} (w : L ⟶ DGAlgebra k),
      Quasicategory (sectionsOver (algebraFamilyProj k) w) :=
        MarkedPair.quasicategory_sectionsOver hp.1
  have := hqc (dgPoints.algebra P)
  have := hqc (dgPoints.algebra Q)
  have hq' : SSet.leftFibrations q' :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hq
  obtain ⟨a, ha⟩ := exists_universalSectionValue_eq C hC hCc
  obtain ⟨b, hb⟩ := exists_universalSectionValue_eq (dgPoints.algebra P ≫ unitAlgebras k)
    (by rw [Category.assoc, unitAlgebras_comp_proj, Category.comp_id]) fun σ => by
      rw [NatTrans.comp_app_apply]
      exact isCoCartesianEdge_unitAlgebras _
  have hw : ∀ {T : SSet.{u + 1}} (j : T ⟶ (dgPoints P : SSet.{u + 1})),
      HigherCat.IsWeakEquivalence (mapOver.postcomp j m hm) := fun j =>
    StructureArrows.isWeakEquivalence_postcomp_of_underObjects (unitAlgebras_comp_proj k) hC
      (leftFibrations_dgPointsAlgebra P) hCc hq' m hm j fun _ => hy _
  exact StructureArrows.bijective_mapπ₀_precomp m hm (hw _) (hw _)
    (whiskerLeft_restriction_family _ (dgPointsMap_algebra f)) ha.symm hb.symm (hff a b)

section Field

variable {k : Type u} [Field k] [CharZero k] {P Q : Prestack k}

/-- **Lifts do not change along a map with fully faithful pullback of sheaves.** -/
theorem bijective_mapπ₀_precomp_of_full_faithful (f : Q ⟶ P) [(sheafPullback f).Full]
    [(sheafPullback f).Faithful] {E E' : SSet.{u + 1}}
    {q : E ⟶ P.points} (hq : SSet.leftFibrations q) {q' : E' ⟶ (dgPoints P : SSet.{u + 1})}
    {e : E' ⟶ E} (sq : IsPullback e q' q ((dgPoints P).ι ≫ fst _ _))
    (C : (dgPoints P : SSet.{u + 1}) ⟶ algebraFamily k)
    (hC : C ≫ algebraFamilyProj k = dgPoints.algebra P)
    (hCc : ∀ σ, IsCoCartesianEdge (algebraFamilyProj k) (C.app _ σ))
    (m : E' ⟶ sectionArrows (algebraFamilyProj k) C (dgPoints.algebra P ≫ unitAlgebras k))
    (hm : m ≫ sectionArrows.proj (algebraFamilyProj k) C (dgPoints.algebra P ≫ unitAlgebras k) = q')
    (hy : ∀ y, ∃ u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects q' y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧ HasInitialComposites (u ≫ structureUnder m hm y)) :
    Function.Bijective (SSet.mapπ₀ (mapOver.precomp (Hom.points f) (Category.comp_id _) q)) :=
  bijective_mapπ₀_precomp_of_structureMap f hq sq C hC hCc m hm hy
    (bijective_map_algebraRestriction f)

end Field

end LanglandsSpectral

end

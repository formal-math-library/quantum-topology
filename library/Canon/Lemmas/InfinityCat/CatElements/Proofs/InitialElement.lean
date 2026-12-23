import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.CatElements.Proofs.CoreElements
import Canon.Lemmas.InfinityCat.Proofs.SpaceElements.PointedSpaces
import Canon.Lemmas.InfinityCat.SpacesTimes.EmptyFamily
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# An initial element of a diagram of infinity-categories

An object of a value of a diagram of infinity-categories is an arrow from the point.  If it is a
universal arrow to the diagram, it is an initial object among the elements of the diagram and their
coCartesian arrows.

## Main results

* `InfinityCat.CatInfty.exists_isUniversalArrow_coreSpace`
* `InfinityCat.exists_isStronglyInitial_leftPart`
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

/-- The point corepresents the space of objects. -/
theorem CatInfty.exists_isUniversalArrow_coreSpace (X : CatObj.{u})
    [∀ c, Unique (X.carrier.obj c)] :
    ∃ e : Edge kanComplexNerve.point.{u} (CatInfty.coreSpace.app _ (CoherentNerve.vertexOf X)),
      IsUniversalArrow CatInfty.coreSpace e := by
  have := KanNerveConstColimit.kanComplex_sHom.{u}
  have : ∀ X Y : CatObj.{u}, KanComplex (sHom X Y) := fun X Y =>
    have : Quasicategory (sHom X.carrier Y.carrier) :=
      inferInstanceAs (Quasicategory ((ihom X.carrier).obj Y.carrier))
    kanComplex_core (sHom X.carrier Y.carrier)
  let P := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
  have hP : ∀ c, Unique (P.obj.obj c) := fun _ => stdSimplex.objEquiv.unique
  have hv : ∀ {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D] (X : D),
      objVertex X = CoherentNerve.vertexOf X := fun X => eq_vertexOf_obj (objVertex X)
  rw [eq_vertexOf_obj kanComplexNerve.point.{u}]
  exact ⟨Edge.mk (nerveEdge (CatObj.toPoint P X)).edge
    ((nerveEdge _).src_eq.trans (hv P)) ((nerveEdge _).tgt_eq.trans ((hv _).trans
      (eq_vertexOf_obj (CatInfty.coreSpace.app _ (CoherentNerve.vertexOf X))).symm)),
    CatObj.isUniversalHom_toPoint.isUniversalArrow _ rfl⟩

/-- **A universal arrow from the point is an initial element.**  If it goes to a diagram of
infinity-categories, it is an initial object among the elements of the diagram and their coCartesian
arrows. -/
theorem exists_isStronglyInitial_leftPart {K : SSet.{u}} [Quasicategory K]
    {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {X : CatObj.{u}}
    [∀ c, Unique (X.carrier.obj c)] {k : K _⦋0⦌}
    {e : Edge (CoherentNerve.vertexOf X) (p.app _ ⟨k⟩)} (he : IsUniversalArrow p e) :
    ∃ i : (Straightening.leftPart (catElements.proj p) : SSet.{u}) _⦋0⦌,
      (catElements.proj p).app _ i.1 = k ∧ IsStronglyInitial i := by
  have : Quasicategory kanComplexNerve.{u} := kanComplexNerve_isQuasicategory
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  have : Quasicategory (SSet.uliftFunctor.{u + 1, u}.obj K) := inferInstance
  let F := p ≫ CatInfty.coreSpace
  obtain ⟨e₁, h₁⟩ := CatInfty.exists_isUniversalArrow_coreSpace X
  obtain ⟨e₂, ⟨s⟩⟩ := exists_compStruct e₁ (e.map CatInfty.coreSpace)
  have h₂ : IsUniversalArrow F e₂ := h₁.comp_of_compStruct he s
  obtain ⟨v, hv, hi⟩ :=
    FurtherNotions.MappingSpectrum.exists_isStronglyInitial_of_isUniversalArrow h₂
  have hF := InfinityFoundations.leftFibrations_classifiedFibration_proj F
  have hE := SpaceElements.leftFibrations_uliftFunctor_map.{u + 1}
    (leftFibrations_spaceElementsProj F)
  obtain ⟨⟨i⟩, hik, hi'⟩ := (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hF hE
    hi).1 ((SpaceElements.isEquivalenceOver_comparison F).exists_symm hE hF)
  have := isIso_coreElementsHom p
  exact ⟨(coreElementsHom p).app _ i, (congrArg ULift.down hik).trans (congrArg ULift.down hv),
    (isStronglyInitial_app_iff_of_isIso (coreElementsHom p) i).2
      ((isStronglyInitial_ulift_iff i).1 hi')⟩

end InfinityCat

end

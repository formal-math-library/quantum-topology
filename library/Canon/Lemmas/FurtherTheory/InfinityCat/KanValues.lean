import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Elements of a diagram of spaces

When the values of a diagram of infinity-categories are Kan complexes, every edge of its elements
is coCartesian, and the elements form a left fibration over the shape.  Conversely the fibres of a
left fibration are Kan complexes, and so are the values, which are equivalent to them.

## Main results

* `FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge`: a coCartesian fibration with
  coCartesian edges only is a left fibration.
* `FurtherTheory.InfinityCat.leftFibrations_elementsProj`: the elements of a diagram of spaces.
* `FurtherTheory.InfinityCat.kanComplex_value`: the values, if the elements form a left fibration.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CoherentNerve

namespace FurtherTheory.InfinityCat

variable {K : SSet.{u}}

/-- A coCartesian fibration whose edges are all coCartesian is a left fibration. -/
theorem leftFibrations_of_isCoCartesianEdge {X : SSet.{u}} {q : X ⟶ K}
    (hq : IsCoCartesianFibration q) (h : ∀ e, IsCoCartesianEdge q e) : leftFibrations q := by
  have := hq.1
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  refine ⟨fun {a b} sq => ?_⟩
  cases n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    obtain ⟨e, he, hf, -⟩ := hq.2 (a.app _ (horn.face 0 1 (by decide))) (SSet.yonedaEquiv b) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc,
        ← sq.w, SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]
      rfl)
    refine ⟨⟨⟨SSet.yonedaEquiv.symm e, horn.hom_ext _ _ fun j hj => ?_, ?_⟩⟩⟩
    · obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he, horn.yonedaEquiv_ι]
    · exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf])
  | succ n =>
    rcases eq_or_ne i 0 with rfl | h0
    · obtain ⟨l, hl, hl'⟩ := h _ n a b sq.w rfl
      exact ⟨⟨l, hl, hl'⟩⟩
    · exact (mem_innerFibrations q _
        (innerHornInclusions.intro i (Fin.pos_of_ne_zero h0) hi)).sq_hasLift sq

/-- **The elements of a diagram of spaces form a left fibration.** -/
theorem leftFibrations_elementsProj (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (h : ∀ k, KanComplex (elements.value CatObj.forget p k)) :
    leftFibrations (elements.proj CatObj.forget p) := by
  refine leftFibrations_of_isCoCartesianEdge (isCoCartesianFibration_catElementsProj p) fun c =>
    isCoCartesianEdge_of_isTransportEdge p ?_
  have h₀ : (simplexValue p (K.δ 0 c.1)).obj ⟨⟨0⟩⟩ = (simplexValue p c.1).obj edgeEnd :=
    congrArg (fun s : EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) CatObj =>
      s.obj ⟨⟨0⟩⟩) (simplexValue_map p (SimplexCategory.δ 0).op c.1)
  have : KanComplex ((simplexValue p c.1).obj edgeEnd).carrier := h₀ ▸ h (K.δ 0 c.1)
  let a : ((simplexValue p c.1).obj edgeEnd).carrier _⦋1⦌ :=
    (c.2.diagram edgeEnd).app _ transportStep
  exact (isInvertibleEdge_of_kanComplex (Edge.mk' a)).nonempty_invStruct

/-- **If the elements of a diagram form a left fibration, its values are spaces.** -/
theorem kanComplex_value (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (h : leftFibrations (elements.proj CatObj.forget p)) (k : K _⦋0⦌) :
    KanComplex (elements.value CatObj.forget p k) := by
  have hF := isEquivalence_fibreInclusion p k
  have := hF.1
  have := kanComplex_fibre_of_leftFibration h k
  have : KanComplex (fibre (elements.proj CatObj.forget p) k : SSet.{u}) :=
    HigherCat.kanComplex_of_isIso (isPullback_fibre_point _ k).isoPullback.hom
  have : KanComplex (core (elements.value CatObj.forget p k) : SSet.{u}) :=
    kanComplex_core_of_innerHorns _
  have : IsIso (core (elements.value CatObj.forget p k)).ι := by
    rw [show core (elements.value CatObj.forget p k) = ⊤ from top_le_iff.1 fun d x _ e =>
      hF.isInvertibleEdge_of_map (Edge.mk' _) (isInvertibleEdge_of_kanComplex _)]
    infer_instance
  exact HigherCat.kanComplex_of_isIso (inv (core (elements.value CatObj.forget p k)).ι)

end FurtherTheory.InfinityCat

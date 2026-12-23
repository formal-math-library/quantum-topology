import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Cartesian
import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.OverObjectsTarget

/-!
# Fibrewise equivalences that preserve Cartesian edges

A map between fibrations that are both Cartesian and coCartesian is an equivalence over the base when
it is one on every fibre and sends Cartesian edges to Cartesian edges.  This is the opposite of the
criterion with coCartesian edges.

## Main results

* `InfinityCat.isEquivalenceOver_of_fibreMap_of_isCartesianEdge`
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat

variable {X Y S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {q' : Y ⟶ S}

/-- **Fibrewise equivalences that preserve Cartesian edges are equivalences over the base.** -/
theorem isEquivalenceOver_of_fibreMap_of_isCartesianEdge (hq : IsCartesianFibration q)
    (hq' : IsCartesianFibration q') (hc : IsCoCartesianFibration q)
    (hc' : IsCoCartesianFibration q') {e : X ⟶ Y} (he : e ≫ q' = q)
    (hpres : ∀ a, SSet.IsCartesianEdge q a → SSet.IsCartesianEdge q' (e.app _ a))
    (hfib : ∀ s, IsEquivalence (fibreMap e he s)) : IsEquivalenceOver q q' e := by
  have := hq.1
  have := hq'.1
  have := SSet.JoyalHorn.quasicategory_op (S := S)
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory Y := quasicategory_of_innerFibration q'
  have : Quasicategory (opFunctor.obj X) := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj Y) := SSet.JoyalHorn.quasicategory_op
  have he' : opFunctor.map e ≫ opFunctor.map q' = opFunctor.map q :=
    (opFunctor.map_comp e q').symm.trans (congrArg opFunctor.map he)
  refine (IsEquivalence.of_op (isEquivalenceOver_of_fibreMap
    (ComplementaryLemmas.isCoCartesianFibration_op hq') (ComplementaryLemmas.isCoCartesianFibration_op hq) he'
    (fun a ha => ?_) fun s => ?_).isEquivalence).isEquivalenceOver hc hc' he
  · exact (isCartesianEdge_iff_isCoCartesianEdge_op (opObjEquiv (e.app _ a))).1 (hpres _
      ((isCartesianEdge_iff_isCoCartesianEdge_op (opObjEquiv a)).2 ha))
  · obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective s
    have w : (fibreOpIso q s).hom ≫ fibreMap (opFunctor.map e) he' (opObjEquiv.symm s) =
      opFunctor.map (fibreMap e he s) ≫ (fibreOpIso q' s).hom := rfl
    have h := (hfib s).op
    have := h.1
    have := h.2.1
    have := quasicategory_of_iso (fibreOpIso q s)
    have := quasicategory_of_iso (fibreOpIso q' s)
    exact (isEquivalence_of_isIso (fibreOpIso q s).hom).of_comp_left
      (w.symm ▸ h.comp (isEquivalence_of_isIso (fibreOpIso q' s).hom))

end InfinityCat

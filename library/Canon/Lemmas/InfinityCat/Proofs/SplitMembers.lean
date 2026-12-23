import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.CartesianStructure
import Canon.Lemmas.InfinityCat.Proofs.SplitEquivalence
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad

/-!
# Families of infinity-categories in which all idempotents split

## Main result

* `InfinityCat.CatInftyTimes.vertexOf_mem_splitFamilies_iff`: a family belongs to them if and only
  if all idempotents split in each member.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CoherentNerve FurtherNotions
open Published2 (mem_fullSuboperad_iff_of_rho)

noncomputable section

namespace InfinityCat

namespace CatInftyTimes

/-- The member `i` of a family of infinity-categories, as a colour. -/
def memberColor (X : CatFamily.{u}) (i : Fin X.card) : Color proj.{u} :=
  ⟨CoherentNerve.vertexOf (CartesianTuples.famObj ((ObjectTuple.eval i).obj ⟨X.2⟩)),
    (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- All idempotents split in the product of a family with one member exactly if they do in this
member. -/
theorem splitsIdempotents_memberColor (X : CatFamily.{u}) (i : Fin X.card) :
    SplitsIdempotents (CatInfty.obj (product.app (op ⦋0⦌) (memberColor X i).1)) ↔
      SplitsIdempotents (X.2 i) := by
  obtain ⟨p⟩ : Nonempty (piSSet (fun _ : Fin 1 => (X.2 i).carrier) ≅ (X.2 i).carrier) :=
    ⟨⟨piSSetProj 0, piSSetLift fun _ => 𝟙 _, piSSet_hom_ext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl, rfl⟩⟩
  have h₁ : IsEquivalence p.hom := isEquivalence_of_isIso _
  have h₂ : IsEquivalence p.inv := isEquivalence_of_isIso _
  exact ⟨fun h => h.of_isEquivalence h₁, fun h => h.of_isEquivalence h₂⟩

/-- **A family belongs to the families of infinity-categories in which all idempotents split if and
only if its members are such infinity-categories.** -/
theorem vertexOf_mem_splitFamilies_iff (X : CatFamily.{u}) :
    CoherentNerve.vertexOf X ∈ splitFamilies.{u}.obj (op ⦋0⦌) ↔ ∀ i, SplitsIdempotents (X.2 i) := by
  let T : ObjectTuple X.card CatObj.{u} := ⟨X.2⟩
  refine (mem_fullSuboperad_iff_of_rho splitsIdempotents_of_isInvertibleEdge (n := X.card)
    (c := memberColor X) (e := fun i => (edgeOf (CartesianTuples.evalHom i T)).edge) rfl
    fun i => ⟨(edgeOf _).src_eq, (edgeOf _).tgt_eq, ?_, ?_⟩).trans
      (forall_congr' (splitsIdempotents_memberColor X))
  · exact toNerveApp_ofNerve_mk₁ CatFamily.isConstantOnEdges_indexFunctor _
  · exact isCoCartesianEdge_edgeOf (CartesianTuples.isStrictlyCoCartesian_evalHom i T)

end CatInftyTimes

end InfinityCat

end

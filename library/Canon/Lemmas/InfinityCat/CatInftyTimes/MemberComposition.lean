import Canon.Lemmas.InfinityCat.CatInftyTimes.MemberMaps
import Canon.Lemmas.InfinityCat.CatTransfer.FunctorTriangles
import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents

/-!
# Composition of families of functors

In the homotopy category of the Cartesian operad of infinity-categories, families of functors are
composed member by member, and only their classes up to natural equivalence count.

## Main result

* `InfinityCat.CatInftyTimes.edgeClass_homOfMembers_comp`
-/

universe u

open CategoryTheory SimplicialCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.CatInftyTimes

open FurtherNotions FurtherNotions.CartesianTuples CoherentNerve

/-- **Families of functors are composed member by member**, up to natural equivalence. -/
theorem edgeClass_homOfMembers_comp {m : ℕ} {X Y Z : Fin m → CatObj.{u}}
    {f : ∀ i, (X i).carrier ⟶ (Y i).carrier} {g : ∀ i, (Y i).carrier ⟶ (Z i).carrier}
    {h : ∀ i, (X i).carrier ⟶ (Z i).carrier} (H : ∀ i, AreNaturallyEquivalent (f i ≫ g i) (h i)) :
    edgeClass (nerveEdge (CatFamily.homOfMembers f)) ≫
        edgeClass (nerveEdge (CatFamily.homOfMembers g)) =
      edgeClass (nerveEdge (CatFamily.homOfMembers h)) := by
  choose e he₁ he₀ using fun i => CatTransfer.exists_sHomEdge_of_areNaturallyEquivalent
    (X := X i) (Y := Z i) (f := h i) (g := f i ≫ g i) (H i).symm
  let E : (sHom (show ObjectTuple m CatObj.{u} from ⟨X⟩) ⟨Z⟩) _⦋1⦌ := e
  have hE : (sHom (show ObjectTuple m CatObj.{u} from ⟨X⟩) ⟨Z⟩).δ 0 E =
      homEquiv' (show ObjectTuple m CatObj.{u} from ⟨X⟩) ⟨Z⟩
        (tupleHom (X := X) (Y := Y) f ≫ tupleHom (X := Y) (Y := Z) g) :=
    (funext fun i => (he₀ i).trans
      (homEquiv'_comp (C := CatObj.{u}) (X := X i) (Y := Y i) (Z := Z i) (f i) (g i))).trans
        (ObjectTuple.homEquiv'_eq _).symm
  let T := triangle (tupleHom (X := X) (Y := Y) f) (tupleHom (X := Y) (Y := Z) g) E hE
  have hδ (i : Fin 3) : CatInftyTimes.{u}.δ i ((mapOfEnriched (fam m)).app _ T) =
      (mapOfEnriched (fam m)).app _ ((SimplicialNerve (ObjectTuple m CatObj.{u})).δ i T) :=
    (SSet.δ_naturality_apply (mapOfEnriched (fam m)) i T).symm
  refine Truncated.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.toTruncated
    (.mk ((mapOfEnriched (fam m)).app _ T) ?_ ?_ ?_))
  · exact (hδ 2).trans ((congrArg _ (δ_two_triangle _ _ _ _)).trans
      (mapOfEnriched_nerveEdge_tupleHom f))
  · exact (hδ 0).trans ((congrArg _ (δ_zero_triangle _ _ _ _)).trans
      (mapOfEnriched_nerveEdge_tupleHom g))
  · refine (hδ 1).trans ((congrArg _ ((δ_one_triangle _ _ _ _).trans ?_)).trans
      (mapOfEnriched_nerveEdge_tupleHom h))
    exact congrArg (fun k => (ofNerve (ObjectTuple m CatObj.{u})).app (op ⦋1⦌)
      (ComposableArrows.mk₁ k)) ((Equiv.symm_apply_eq _).2
        ((funext he₁ : _ = tupleHom h).trans (ObjectTuple.homEquiv'_eq _).symm))

end InfinityCat.CatInftyTimes

end

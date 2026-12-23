/-
The point as a full part of two points.
-/
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherFusion.GappedBoundary.ConstantPoints
import Canon.Lemmas.HigherFusion.GappedBoundary.PointUnderlying

/-!
# The point inside two points

One of two points without arrows between them is a full sub-3-category. There is one theory with
values in it, and there are two with values in both points.

* `HigherFusion.PointModels.pointEmbedding`: the embedding.
* `HigherFusion.PointModels.twoTheory_ne`: the two theories.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion.PointModels

/-- From one of the two points to itself there is one 1-morphism. -/
theorem nonempty_isTerminal_homSpace_twoGamma (b : Bool) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Nonempty (Limits.IsTerminal (((twoGamma.obj (1 : ℕ)).homSpace b b).obj K)) := by
  dsimp only [homSpace, hoPullbackFunctor]
  refine ⟨Limits.IsTerminal.ofIso ?_ (discreteFibreIso (A := Bool)
    ((hasConstantPaths_discrete Bool).tensor (hasConstantPaths_discrete Bool)) _ _).symm⟩
  have : ∀ S : Type, Unique S → Limits.IsTerminal (discrete.obj S) := fun S hS =>
    Limits.IsTerminal.ofUniqueHom (fun Y => SSet.const (Y := discrete.obj S) hS.default)
      fun Y f => by
        ext d y
        exact Subsingleton.elim (α := S) _ _
  exact this _ ⟨⟨⟨b, rfl⟩⟩, fun s => Subtype.ext (congrArg Prod.fst s.2)⟩

/-- One point as a full part of two points. -/
def pointEmbedding : FullEmbedding point twoGamma where
  model := point
  model_complete :=
    ⟨isSymmetricMonoidal_const_stdSimplex 3, fun _ => isCompleteNFoldSegal_const_point 3⟩
  toBase := 𝟙 _
  toBase_weakEquivalence := fun _ _ => isWeakEquivalence_id _
  incl := twoConst false point
  fullyFaithful x y := isDwyerKanEquivalence_of_forall_isTerminal _
    (nonempty_isTerminal_homSpace_obj _ (nonempty_isTerminal_point (1 : ℕ)) x y)
    (nonempty_isTerminal_homSpace_twoGamma false)

/-- The theories constant at the two points differ. -/
theorem twoTheory_ne : twoTheory true ≠ twoTheory false := fun h => Bool.noConfusion <|
  (evalAt_twoTheory true (op (zeroIndex 3)) (PBordFrGamma.point 3)).symm.trans
    ((congrArg _ h).trans (evalAt_twoTheory false (op (zeroIndex 3)) (PBordFrGamma.point 3)))

end HigherFusion.PointModels

end

import Canon.BlobComplex.Action.Proofs
import Canon.Lemmas.StatementNotions.PLBlobCategory.Proofs.Agreement

/-!
# The source's evaluation maps act on cylinders

Over a field the families of homeomorphisms of the interval act by evaluation on the blob complex of
every cylinder.  If `Y` has no boundary, then they do so by the evaluation maps of the source, which
are compatible with gluing.

## Main results

* `FurtherNotions.BlobComplex.exists_actsByEvaluation_cylinder`: existence.
* `FurtherNotions.BlobComplex.exists_actsByEvaluation_of_source`: the action by the source's maps.
-/

open CategoryTheory Function MonoidalCategory Simplicial
open PLBlob LocalRelations StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open FieldTheoryResults.BlobAction
open scoped TensorProduct

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

variable {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)} (U : LocalRelations S K)

/-- **Existence.**  On the blob complex of every cylinder `Y × [0, 1]`, with the fields `x` and `y`
at the ends, there is an action of the families of embeddings of the interval by which the families
of homeomorphisms act by evaluation. -/
theorem exists_actsByEvaluation_cylinder {Y : Manifold n} (d : S.Field Y.bdry)
    (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    ∃ a : (embeddingChains K ∅).X ⊗ (U.cylinderComplex d x y).obj .unit ⟶
      (U.cylinderComplex d x y).obj .unit, ActsByEvaluation U a :=
  let ⟨A⟩ := (BlobCategory.nonempty_and_unique U d).1
  ⟨_, A.actsByEvaluation_families x y⟩

/-- **The source's action.**  For all manifolds `X` there are evaluation maps
`e X C : C_*(Homeo(X)) ⊗ B_*(X; C) ⟶ B_*(X; C)` by which

1. single homeomorphisms act as they do on blob diagrams;
2. the action is compatible with gluing, up to homotopy;

and for every `Y` without boundary the families of embeddings of the interval act on the blob
complexes of the cylinders over `Y` by an A∞ category `A` so that

3. the families of homeomorphisms act by evaluation;
4. each such family `σ` acts as `e` lets its product `τ` with `Y` act. -/
theorem exists_actsByEvaluation_of_source :
    ∃ e : ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ X C, ExtendsHomeoAction U (e X C)) ∧
      (∀ (X Z : Manifold (n + 1)) (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((g.isCompatible_one.homeoChainsMap K ⊗ₘ U.glue g h) ≫ e Z C')
          (e X C ≫ U.glue g h))) ∧
      ∀ {Y : Manifold n} [IsEmpty Y.bdry] (d : S.Field Y.bdry), ∃ A : U.BlobCategory d, ∀ x y,
        ActsByEvaluation U (A.families x y) ∧
        ∀ {m q : ℕ} (σ : (embeddings ∅) _⦋m⦌)
          (τ : (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 : SSet) _⦋m⦌),
          (∀ t, Surjective (σ.1 t) ∧ ∀ q, Y.cylinderProj _ (homeoSimplices.eval τ t q) =
              Y.cylinderProj _ q ∧ Y.cylinderHeight _ (homeoSimplices.eval τ t q) =
                σ.1 t (Y.cylinderHeight _ q)) →
          ∀ b : ((U.cylinderComplex d x y).obj .unit).X q,
            pairing (A.families x y) rfl (simplexChain K ⟨σ⟩) b =
              pairing (e (Y.cylinder .unit) _) rfl (simplexChain K ⟨τ⟩) b := by
  obtain ⟨e, h₁, h₂, -⟩ := exists_homeoChains_action_proved U
  have he X C : ExtendsHomeoAction U (e X C) := extendsHomeoAction_iff.2 fun f =>
    (unit_left_iff _ _ _).2 fun {m} b => h₁ X C f m b
  refine ⟨e, he, h₂, fun {Y} _ d => ?_⟩
  obtain ⟨A, -, -, hA, -⟩ := (BlobCategory.exists_eq_sum_comp_push U d).2
    fun x y => isEvaluationMap_of_extendsHomeoAction (he (Y.cylinder .unit) _)
  refine ⟨A, fun x y => ⟨A.actsByEvaluation_families x y, fun {m q} σ τ h b => ?_⟩⟩
  exact (hA x y σ ⟨τ.1, homeoSimplices_le _ τ.2⟩ h b).trans
    (pairing_chainComplexMap _ (e (Y.cylinder .unit) _) rfl _ b)

end FurtherNotions.BlobComplex

end

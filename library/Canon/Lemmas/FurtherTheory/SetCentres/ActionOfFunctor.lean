import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies

/-!
# Functors of two variables as actions

## Main result

* `FurtherTheory.SetCentres.exists_algebraActions`: a functor of two variables that is symmetric
  monoidal in each is an action on its restriction to the module colour.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization

noncomputable section

namespace FurtherTheory.SetCentres

/-- A functor of two variables that is symmetric monoidal in each is an action on its restriction
to the module colour. -/
theorem exists_algebraActions {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})
    {f : nerve ModuleFamily.{u} ⊗ E ⟶ V} (hf : f ≫ q = smashProj moduleEnvelope p)
    (hf' : ∀ (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌), IsCoCartesianEdge moduleEnvelope e →
      IsCoCartesianEdge p e' → IsCoCartesianEdge q (f.app _ (e, e'))) :
    ∃ (B : (FunTensor p q : SSet.{u}) _⦋0⦌) (F : (algebraActions p q B : SSet.{u}) _⦋0⦌),
      (homVertexEquiv _ V).symm F.1 = f := by
  have hF : homVertexEquiv _ V f ∈ (FunBitensor moduleEnvelope p q).obj (op ⦋0⦌) := by
    refine ⟨(vertex_mem_fibre_iff _ _ _).2 ?_,
      (vertex_mem_fullSubcomplex_iff _).2 fun e e' he he' => ?_⟩
    · apply (homVertexEquiv _ NFin.{u}).symm.injective
      rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hf]
    · rw [Equiv.symm_apply_apply]
      exact hf' e e' he he'
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (FieldTheoryResults.DefectTriple.restrictToModuleColour_ι p q) (op ⦋0⦌)) ⟨_, hF⟩
  refine ⟨(FieldTheoryResults.DefectTriple.restrictToModuleColour p q).app _ ⟨_, hF⟩,
    ⟨homVertexEquiv _ V f, hF, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, ?_⟩
  · exact h.symm
  · exact Equiv.symm_apply_apply _ f

end FurtherTheory.SetCentres

end

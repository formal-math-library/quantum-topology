import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The vertices of an infinity-category of algebras

The algebras over an operad in another one are the maps of operads.

## Main results

* `InfinityCat.homVertexEquiv_mem_operadAlgebras`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

/-- **The vertices of the infinity-category of algebras** are the maps of operads. -/
theorem homVertexEquiv_mem_operadAlgebras {O P : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}}
    {F : O ⟶ P} :
    homVertexEquiv O P F ∈ (operadAlgebras p q).obj (op ⦋0⦌) ↔ IsOperadMap p q F := by
  have h : homVertexEquiv O P F ∈ (fullSubcomplex ((ihom O).obj P)
      {x | IsOperadMap p q ((homVertexEquiv O P).symm x)}).obj (op ⦋0⦌) ↔ IsOperadMap p q F := by
    rw [vertex_mem_fullSubcomplex_iff, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  exact ⟨fun hF => h.1 hF.2, fun hF => ⟨(vertex_mem_fibre_iff _ _ _).2
    (congrArg (homVertexEquiv O _) hF.1), h.2 hF⟩⟩

end InfinityCat

import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.ConstantSections
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The algebras given by the constant families at an element

In a partial order with finite joins as tensor product the section of the constant families at
an element is a commutative algebra object.

## Main definitions

* `InfinityCat.JoinFam.constAlgebra x`: the algebra of the element `x`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

namespace JoinFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

omit [OrderBot L] in
/-- A map of operads is a vertex of the algebras. -/
theorem mem_operadAlgebras_of_isOperadMap {F : NFin.{u} ⟶ nerve (JoinFam L)}
    (h : IsOperadMap (𝟙 NFin.{u}) (proj L) F) :
    homVertexEquiv NFin.{u} _ F ∈ (operadAlgebras (𝟙 NFin.{u}) (proj L)).obj (op ⦋0⦌) := by
  refine ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv NFin.{u} _) h.1),
    (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
  rwa [Equiv.symm_apply_apply]

/-- The commutative algebra object of the constant families at `x`. -/
noncomputable def constAlgebra (x : L) :
    (operadAlgebras (𝟙 NFin.{u}) (proj L) : SSet.{u}) _⦋0⦌ :=
  ⟨_, mem_operadAlgebras_of_isOperadMap (F := nerveMap (constSection x))
    ⟨nerveMap_constSection_comp_proj x, fun e he => ⟨he.1, by
      obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (congrArg (IsCoCartesianEdge (proj L)) (nerveMap_app_mk₁ (constSection x) α)).mpr
        (isCoCartesianEdge_constSection_of_isInert x α he.1)⟩⟩⟩

/-- The map of the algebra of `x` is the section of the constant families at `x`. -/
theorem symm_constAlgebra (x : L) :
    (homVertexEquiv NFin.{u} _).symm (constAlgebra x).1 = nerveMap (constSection x) :=
  (homVertexEquiv _ _).symm_apply_apply _

end JoinFam

end InfinityCat

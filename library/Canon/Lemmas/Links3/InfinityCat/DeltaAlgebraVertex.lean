import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# Algebras as vertices of the simplicial set of algebras

## Main definitions and results

* `InfinityCat.deltaAlgVertex`: the vertex given by an algebra.
* `InfinityCat.exists_deltaAlgVertex_eq`: every vertex is given by an algebra.
* `InfinityCat.exists_isDeltaAlg_ne`: a `Δ¹`-monoidal infinity-category with two algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {n : ℕ} {O C : SSet.{u}} {π : O ⟶ NDelta.{u} n} {p : C ⟶ NDelta.{u} n}

/-- The vertex of the simplicial set of algebras given by an algebra. -/
noncomputable def deltaAlgVertex {A : O ⟶ C} (hA : IsDeltaAlg π p A) :
    (DeltaAlg π p : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv O C A, (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv O _) hA.1),
    (vertex_mem_fullSubcomplex_iff _).2 <| by
      change IsDeltaAlg π p ((homVertexEquiv O C).symm (homVertexEquiv O C A))
      rwa [Equiv.symm_apply_apply]⟩

/-- Different algebras give different vertices. -/
theorem eq_of_deltaAlgVertex_eq {A B : O ⟶ C} {hA : IsDeltaAlg π p A} {hB : IsDeltaAlg π p B}
    (h : deltaAlgVertex hA = deltaAlgVertex hB) : A = B :=
  (homVertexEquiv O C).injective (congrArg Subtype.val h)

/-- Every vertex of the simplicial set of algebras is given by an algebra. -/
theorem exists_deltaAlgVertex_eq (x : (DeltaAlg π p : SSet.{u}) _⦋0⦌) :
    ∃ (A : O ⟶ C) (hA : IsDeltaAlg π p A), deltaAlgVertex hA = x :=
  ⟨(homVertexEquiv O C).symm x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2.2,
    Subtype.ext (Equiv.apply_symm_apply _ _)⟩

/-- The truth values with disjunction as tensor product have two different algebras. -/
theorem exists_isDeltaAlg_ne :
    ∃ A B : NDelta.{u} 1 ⟶ Limits.pullback PropFam.proj.{u} (NDelta.cut.{u} 1),
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) (PropFam.deltaProj.{u} 1) A ∧
        IsDeltaAlg (𝟙 (NDelta.{u} 1)) (PropFam.deltaProj.{u} 1) B ∧ A ≠ B :=
  ⟨_, _, (PropFam.isDeltaAlg_id_iff (PropFam.isPullback_deltaProj 1) _).2 ⟨True, rfl⟩,
    (PropFam.isDeltaAlg_id_iff (PropFam.isPullback_deltaProj 1) _).2 ⟨False, rfl⟩, fun h =>
      (iff_of_eq (PropFam.constAlg_injective (PropFam.isPullback_deltaProj 1) h)).1 trivial⟩

end InfinityCat

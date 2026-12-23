import Canon.Lemmas.InternalEnd.Basic
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Algebra

/-!
# The algebra of internal endomorphisms: two versions that agree

For an object `m₀` of a left module category on which acting has a right adjoint `U`, a proof in the
library gives the object `U m₀` an algebra structure `Canon.InternalEnd.alg`.  It is the official
algebra of internal endomorphisms (`TensorCat.InternalEnd`) whose representing bijections are those
of the adjunction, and every official one is isomorphic to it with its evaluation.
-/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Published3.Links.InternalEndAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₁}
  [Category.{v₁} M] [MonoidalLeftAction C M] {m₀ : M} {U : M ⥤ C} (adj : actionRight C m₀ ⊣ U)

/-- The official algebra of internal endomorphisms that an adjunction gives. -/
def ofAdjunction : TensorCat.InternalEnd C m₀ where
  obj := U.obj m₀
  homEquiv Z := adj.homEquiv Z m₀
  homEquiv_naturality f g := adj.homEquiv_naturality_left f g
  monObj := (Canon.InternalEnd.alg adj).mon
  mul_one_eq := by
    have h : Canon.InternalEnd.ev adj m₀ = (adj.homEquiv (U.obj m₀) m₀).symm (𝟙 (U.obj m₀)) := by
      rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    have h' : Canon.InternalEnd.act adj m₀ = adj.homEquiv (U.obj m₀ ⊗ U.obj m₀) m₀
        ((αₗ (U.obj m₀) (U.obj m₀) m₀).hom ≫ U.obj m₀ ⊴ₗ Canon.InternalEnd.ev adj m₀ ≫
          Canon.InternalEnd.ev adj m₀) :=
      Canon.InternalEnd.ext adj ((Canon.InternalEnd.act_ev adj m₀).trans
        (Canon.InternalEnd.transpose_ev adj _).symm)
    exact ⟨h'.trans (congrArg (fun e : U.obj m₀ ⊙ₗ m₀ ⟶ m₀ =>
      adj.homEquiv (U.obj m₀ ⊗ U.obj m₀) m₀ ((αₗ _ _ m₀).hom ≫ U.obj m₀ ⊴ₗ e ≫ e)) h), rfl⟩

/-- The proof's algebra is the official algebra of internal endomorphisms of the adjunction. -/
theorem ofAdjunction_eq_alg :
    ({ X := (ofAdjunction adj).obj, mon := (ofAdjunction adj).monObj } : Mon C) =
      Canon.InternalEnd.alg adj :=
  rfl

/-- Every official algebra of internal endomorphisms of the object is isomorphic to the proof's
algebra, by an isomorphism that carries the evaluation to the counit of the adjunction. -/
theorem exists_iso_alg (A : TensorCat.InternalEnd C m₀) :
    ∃ i : ({ X := A.obj, mon := A.monObj } : Mon C) ≅ Canon.InternalEnd.alg adj,
      i.hom.hom ⊵ₗ m₀ ≫ adj.counit.app m₀ = (A.homEquiv A.obj).symm (𝟙 A.obj) := by
  obtain ⟨i, hi⟩ := TensorCat.InternalEnd.exists_mon_iso A (ofAdjunction adj)
  have h : (ofAdjunction adj).ev = adj.counit.app m₀ := by
    change (adj.homEquiv (U.obj m₀) m₀).symm (𝟙 (U.obj m₀)) = _
    simp [Adjunction.homEquiv_counit]
  rw [h] at hi
  exact ⟨i, hi⟩

end Published3.Links.InternalEndAlgebra

end

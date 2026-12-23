/-
The free differential in several variables and the relations of the Alexander module.
-/
import Canon.Lemmas.Alexander.MultiFox
import Canon.Published2.AlexanderModule.Relations

/-!
# The Alexander module in several variables

For a homomorphism `χ` from a free group to a commutative group `A`, written additively, the proofs
read the Fox derivatives of a word in the group ring `AddMonoidAlgebra ℤ A`, and they present the
Alexander module by the submodule that the rows of the relators span.  The official versions are
stated for groups written multiplicatively, over `MonoidAlgebra`.  The isomorphism of the two group
rings takes the rows to the official rows and the submodule onto the official submodule.

## Main results

* `Published2.Links.Alexander.toMultiplicative_multiRow`: the two rows of a word agree.
* `Published2.Links.Alexander.comp_mem_relations_iff`: the two submodules of relations agree.
-/

namespace Published2.Links.Alexander

open _root_.Alexander AddMonoidAlgebra

variable {α ι A : Type*} [DecidableEq α] [AddCommGroup A] (χ : FreeGroup α →* Multiplicative A)

/-- **The free differential.**  The isomorphism of the group rings of `A`, written additively and
multiplicatively, takes the row of the Fox derivatives of a word to the official row. -/
theorem toMultiplicative_multiRow (w : FreeGroup α) (j : α) :
    toMultiplicative ℤ A (multiRow χ w j) = foxRow χ w j := by
  have : (toMultiplicative ℤ A : _ →+* _).comp (multiHom χ) =
      MonoidAlgebra.mapDomainRingHom ℤ χ :=
    MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun g => by
      simpa using congr(toMultiplicative ℤ A $(multiHom_of χ g)))
  exact congr($this (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w)))

/-- **The relations of the Alexander module.**  A vector lies in the submodule spanned by the rows
of the relators `r i` if and only if its image under the isomorphism of the group rings lies in the
official submodule of relations. -/
theorem comp_mem_relations_iff (r : ι → FreeGroup α) (v : α → AddMonoidAlgebra ℤ A) :
    toMultiplicative ℤ A ∘ v ∈ AlexanderModule.relations χ r ↔ v ∈ multiRel r χ := by
  let e : (α → AddMonoidAlgebra ℤ A) →ₛₗ[(toMultiplicative ℤ A).toRingHom]
      (α → MonoidAlgebra ℤ (Multiplicative A)) :=
    { toFun v := toMultiplicative ℤ A ∘ v
      map_add' v w := funext fun j => map_add _ _ _
      map_smul' a v := funext fun j => map_mul (toMultiplicative ℤ A) a (v j) }
  have : RingHomSurjective (toMultiplicative ℤ A).toRingHom := ⟨(toMultiplicative ℤ A).surjective⟩
  have h : AlexanderModule.relations χ r = (multiRel r χ).map e := by
    rw [AlexanderModule.relations, multiRel, Submodule.map_span]
    refine congr(Submodule.span _ $(.trans ?_ (Set.range_comp _ _)))
    exact congr(Set.range $(funext fun i => funext fun j =>
      (toMultiplicative_multiRow χ (r i) j).symm))
  rw [h]
  exact ((toMultiplicative ℤ A).injective.comp_left).mem_set_image

end Published2.Links.Alexander

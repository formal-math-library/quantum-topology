/-
Categories of bimodule endofunctors in the two conventions for the order of composition.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.FinBimodEnd

/-!
# The order of composition of bimodule endofunctors

The bimodule endofunctors of a bimodule category form a monoidal category with `F ⊗ G = F ∘ G` and
one with `F ⊗ G = G ∘ F`.  The underlying linear categories are the same.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory MonoidalOpposite TensorCat

universe w v

section Order

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, v} k} (Q : FinBimodCat k A B)

/-- A bimodule endofunctor is an object of the monoidal category with `F ⊗ G = F ∘ G`. -/
def endCatEquiv : (Q ⟶ Q) ≌ Q.endCat := mopEquiv (EndMonoidal Q)

/-- The equivalence is right exact and linear. -/
theorem isRightExactLinear_endCatEquiv : IsRightExactLinear k (endCatEquiv Q).functor :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩

/-- So is its inverse. -/
theorem isRightExactLinear_endCatEquiv_inverse : IsRightExactLinear k (endCatEquiv Q).inverse :=
  (isRightExactLinear_endCatEquiv Q).inverse

end Order

/-- An equation of composites with two isomorphisms moved to the other side. -/
theorem comp_eq_of_eq_comp_inv {X : Type*} [Category* X] {x₀ x₁ x₂ x₃ x₄ x₅ : X} {f : x₀ ⟶ x₅}
    {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} {s : x₃ ⟶ x₄} {t : x₄ ⟶ x₃} {e : x₅ ≅ x₄}
    (h : f = p ≫ q ≫ r ≫ s ≫ e.inv) (hs : s ≫ t = 𝟙 _) : f ≫ e.hom ≫ t = p ≫ q ≫ r := by
  simp [h, hs]

end Published.TensorCategory

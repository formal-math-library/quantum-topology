/-
The finiteness properties of the 2-morphisms from an endomorphism word to the identity in the
2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Spanning.Defs
import Canon.Lemmas.KacMoody.GrothendieckFree

/-!
# Finiteness of the 2-morphisms to an identity 1-morphism

`KacMoody.U.EndoFD C hα hQ0 hQ w` states, for a 1-morphism `w : a ⟶ a` of the 2-category `U` of
Khovanov and Lauda, the two finiteness properties of the graded space of 2-morphisms from `w` to
the identity 1-morphism of `a` that `KacMoody.U.free_laurent_hom` asks of all pairs of
1-morphisms: the degrees are bounded below, and each homogeneous part is finitely generated
modulo the 2-morphisms divisible by an endomorphism of positive degree of the identity
1-morphism of `a`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

/-- The finiteness properties of the graded space of 2-morphisms from a 1-morphism
`w : a ⟶ a` of `U` to the identity 1-morphism of `a`: the degrees are bounded below, and for
every degree `n` there is a finite set `S` of 2-morphisms such that every 2-morphism of degree
`n` is a combination of `S` up to a sum of 2-morphisms `(λ_ w).inv ≫ π ▷ w ≫ (λ_ w).hom ≫ η`
with `π` an endomorphism of positive degree of the identity 1-morphism of `a`. -/
def U.EndoFD [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    {a : U k α h Q c} (w : a ⟶ a) : Prop :=
  (∃ N : ℤ, ∀ n < N, (U.grading k α h Q c C hα hQ0 hQ).deg w (𝟙 a) n = ⊥) ∧
    ∀ n : ℤ, ∃ S : Finset (w ⟶ 𝟙 a),
      ∀ x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg w (𝟙 a) n,
        ∃ y ∈ Submodule.span k (S : Set (w ⟶ 𝟙 a)),
          x - y ∈ AddSubgroup.closure {z : w ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : w ⟶ 𝟙 a),
            0 < m ∧ π ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ w).inv ≫ π ▷ w ≫ (λ_ w).hom ≫ η}

end KacMoody

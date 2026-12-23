/-
The products of the summands of an arc algebra for connected contracting surfaces.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Laws

/-!
# Connected contracting surfaces

When the surface that contracts `b W(b)` between `W(c)b`, `W(b)a` and `W(c)a` is connected and
`W(c)a` is one circle, the product multiplies all the factors and a power of the handle element.
-/

open scoped TensorProduct
open PiTensorProduct (tprod)

namespace Published2.ArcAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] {P Q : Type*} [Finite P]

/-- The closed one-manifold `W(a)a` has one circle for each arc of `a`. -/
theorem card_circle_eq_natCard (a : P ≃ Q) : Fintype.card (Circle a a) = Nat.card P := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective_circleMk_self a))).symm

/-- The product for a connected surface with one outgoing circle. -/
theorem mulSummand_of_connected (c b a : P ≃ Q) [Nonempty P] [Subsingleton (Component c b a)]
    [Subsingleton (Circle c a)] {g : ℕ}
    (hg : 2 * g + Fintype.card (Circle c b) + Fintype.card (Circle b a) = 1 + Nat.card P)
    (y : Circle c b → A) (x : Circle b a → A) :
    mulSummand R A c b a (tprod R y) (tprod R x) =
      tprod R fun _ => FrobeniusAlgebra.handleElement R A ^ g * ((∏ C, y C) * ∏ C, x C) := by
  let p : P := Classical.arbitrary P
  let : Unique (Component c b a) := ⟨⟨Component.mk c b a p⟩, fun _ => Subsingleton.elim _ _⟩
  let : Unique (Circle c a) := ⟨⟨Circle.mk c a p⟩, fun _ => Subsingleton.elim _ _⟩
  have h1 := (isSaddleCount c b a).two_mul_genus default
  have h2 : ∀ (X : Type _) [Fintype X] (f : X → Component c b a),
      Fintype.card {i // f i = default} = Fintype.card X := fun X _ f =>
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)
  have h3 : Nat.card {q // Component.mk c b a q = default} = Nat.card P :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)
  have h4 : Fintype.card (Circle c a) = 1 := Fintype.card_unique
  beta_reduce at h1
  rw [h2, h2, h3, h4, Fintype.card_sum] at h1
  have h5 : KhovanovArc.genusOfSaddles (Component.incoming c b a) (Component.outgoing c b a)
      (fun k => Nat.card {q // Component.mk c b a q = k}) default = g := by omega
  rw [mulSummand_tprod]
  refine (FrobeniusAlgebra.stateSum_tprod_of_unique R A _ _ _ _).trans ?_
  rw [Fintype.prod_sum_type, h5]
  rfl

/-- On a single circle the product is the product of `A`. -/
theorem mulSummand_refl_unit (x y : A) :
    mulSummand R A (Equiv.refl Unit) (Equiv.refl Unit) (Equiv.refl Unit) (tprod R fun _ => x)
      (tprod R fun _ => y) = tprod R fun _ => x * y := by
  have : Subsingleton (Component (Equiv.refl Unit) (Equiv.refl Unit) (Equiv.refl Unit)) :=
    inferInstanceAs (Subsingleton (Quotient _))
  have : Subsingleton (Circle (Equiv.refl Unit) (Equiv.refl Unit)) :=
    inferInstanceAs (Subsingleton (Quotient _))
  rw [mulSummand_of_connected _ _ _ (g := 0) (by simp [card_circle_eq_natCard])]
  simp [card_circle_eq_natCard]

end Published2.ArcAlgebra

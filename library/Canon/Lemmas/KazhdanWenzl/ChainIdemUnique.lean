import Canon.Lemmas.KazhdanWenzl.PieriChain

/-!
# The idempotent of a chain of labels is determined by its image

Let `P` be a Pieri system for `X` and `lc` a chain of labels that reaches the level `2`. The
tensor square `X ⊗ X` is the direct sum of the two objects `T 2 (lc.c 2)` and `T 2 (lc.h 1)`,
which have scalar endomorphisms and no nonzero morphisms between them, so the endomorphisms of
`X ⊗ X` are the combinations of the idempotent `P.chainIdem lc` and its complement.

* `KazhdanWenzl.braid_of_lastTwo_braid`: the relation `P Q P - τ P = Q P Q - τ Q` between the two
  copies of an endomorphism `e` on the third tensor power `lpow X 3` gives the relation between
  `e ▷ X` and `α (X ◁ e) α⁻¹` on `(X ⊗ X) ⊗ X`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u

/-- Placing an endomorphism of `(X ⊗ X) ⊗ X` on the last three factors of the third tensor power
of `X` loses nothing. -/
theorem lastThree_unit_injective {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) :
    Function.Injective fun f : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X => lastThree f (𝟙_ C) := by
  intro f g h
  simp only [lastThree, id_whiskerLeft] at h
  have h' := congrArg (fun t => (λ_ ((X ⊗ X) ⊗ X)).inv ≫ (lastThreeIso X (𝟙_ C)).inv ≫ t ≫
    (lastThreeIso X (𝟙_ C)).hom ≫ (λ_ ((X ⊗ X) ⊗ X)).hom) h
  simpa using h'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **From the third tensor power to `(X ⊗ X) ⊗ X`.** If the two copies of an endomorphism `e`
of `X ⊗ X` on the third tensor power `lpow X 3`, on the first two and on the last two factors,
satisfy `P Q P - τ P = Q P Q - τ Q`, then so do `e ▷ X` and `α (X ◁ e) α⁻¹` on `(X ⊗ X) ⊗ X`. -/
theorem braid_of_lastTwo_braid {X : C} (e : X ⊗ X ⟶ X ⊗ X) (τ : k)
    (h : lastTwo e (lpow X 0) ▷ X ≫ lastTwo e (lpow X 1) ≫ lastTwo e (lpow X 0) ▷ X -
        τ • lastTwo e (lpow X 0) ▷ X =
      lastTwo e (lpow X 1) ≫ lastTwo e (lpow X 0) ▷ X ≫ lastTwo e (lpow X 1) -
        τ • lastTwo e (lpow X 1)) :
    e ▷ X ≫ ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X - τ • e ▷ X =
      ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X ≫
        ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) -
          τ • ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) := by
  apply lastThree_unit_injective X
  have hcomp : ∀ f g : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X,
      lastThree (f ≫ g) (𝟙_ C) = lastThree f (𝟙_ C) ≫ lastThree g (𝟙_ C) := fun f g => by
    simp [lastThree]
  have hsub : ∀ f g : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X,
      lastThree (f - g) (𝟙_ C) = lastThree f (𝟙_ C) - lastThree g (𝟙_ C) := fun f g =>
    map_sub (lastThreeAlgHom k X (𝟙_ C)) f g
  have hsmul : ∀ (c : k) (f : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X),
      lastThree (c • f) (𝟙_ C) = c • lastThree f (𝟙_ C) := fun c f =>
    map_smul (lastThreeAlgHom k X (𝟙_ C)) c f
  simp only [hsub, hsmul, hcomp, lastThree_whiskerRight, lastThree_lastTwo]
  exact h

end KazhdanWenzl

/-
Retracts of adjoint 1-morphisms are adjoint.
-/
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjunctions between retracts

Let `l ⊣ r` be adjoint 1-morphisms of a bicategory.  A retract of `l` and a retract of `r` are
adjoint when their idempotents correspond to each other under the adjunction.

* `FurtherTheory.adjunctionOfRetracts`: the adjunction.
* `FurtherTheory.nonempty_adjunction_karoubi`: in the idempotent completion the image of an
  idempotent on `l` is left adjoint to the image of its mate on `r`.
-/

open CategoryTheory Bicategory

universe w v u

namespace FurtherTheory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l l' : a ⟶ b} {r r' : b ⟶ a}

/-- The counit moves a 2-morphism of the right adjoint to its mate on the left adjoint. -/
theorem conjugateEquiv_whiskerRight_counit (adj : l ⊣ r) (e : l ⟶ l) :
    conjugateEquiv adj adj e ▷ l ≫ adj.counit = r ◁ e ≫ adj.counit := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r ◁ adj.unit ▷ l ⊗≫ r ◁ e ▷ r ▷ l ⊗≫
          (adj.counit ▷ (r ≫ l) ≫ 𝟙 b ◁ adj.counit) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r ◁ adj.unit ▷ l ⊗≫ r ◁ (e ▷ (r ≫ l) ≫ l ◁ adj.counit) ⊗≫ adj.counit := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r ◁ leftZigzag adj.unit adj.counit ⊗≫ r ◁ e ⊗≫ adj.counit := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [adj.left_triangle]; bicategory

/-- Retracts of adjoint 1-morphisms are adjoint, when the two idempotents correspond under the
adjunction. -/
def adjunctionOfRetracts (adj : l ⊣ r) (i : l' ⟶ l) (s : l ⟶ l') (his : i ≫ s = 𝟙 l')
    (j : r' ⟶ r) (t : r ⟶ r') (hjt : j ≫ t = 𝟙 r')
    (h : (t ≫ j) ▷ l ≫ adj.counit = r ◁ (s ≫ i) ≫ adj.counit) : l' ⊣ r' where
  unit := adj.unit ≫ s ▷ r ≫ l' ◁ t
  counit := r' ◁ i ≫ j ▷ l ≫ adj.counit
  left_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ s ▷ r ▷ l' ⊗≫
            l' ◁ (t ▷ l' ≫ r' ◁ i) ⊗≫ l' ◁ (j ▷ l ≫ adj.counit) ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ s ▷ r ▷ l' ⊗≫
            l' ◁ r ◁ i ⊗≫ l' ◁ ((t ≫ j) ▷ l ≫ adj.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ s ▷ r ▷ l' ⊗≫
            l' ◁ (r ◁ ((i ≫ s) ≫ i) ≫ adj.counit) ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ (s ▷ (r ≫ l') ≫ l' ◁ (r ◁ i)) ⊗≫
            l' ◁ adj.counit ⊗≫ 𝟙 _ := by
        rw [his]; bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ l' ≫ (l ≫ r) ◁ i) ⊗≫ (s ▷ (r ≫ l) ≫
            l' ◁ adj.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ s ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (i ≫ s) ⊗≫ 𝟙 _ := by
        rw [adj.left_triangle]; bicategory
      _ = _ := by
        rw [his]; bicategory
  right_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ r' ◁ s ▷ r ⊗≫
            (r' ◁ l' ◁ t ≫ r' ◁ i ▷ r') ⊗≫ (j ▷ l ≫ adj.counit) ▷ r' ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ r' ◁ (s ≫ i) ▷ r ⊗≫
            (r' ◁ l ◁ t) ⊗≫ (j ▷ l ≫ adj.counit) ▷ r' ⊗≫ 𝟙 _ := by
        rw [← whiskerLeft_comp, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ r' ◁ (s ≫ i) ▷ r ⊗≫
            ((r' ≫ l) ◁ t ≫ (j ▷ l ≫ adj.counit) ▷ r') ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ (r' ◁ (s ≫ i) ≫ j ▷ l) ▷ r ⊗≫ adj.counit ▷ r ⊗≫ t ⊗≫
            𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (r' ◁ adj.unit ≫ j ▷ (l ≫ r)) ⊗≫ (r ◁ (s ≫ i) ≫ adj.counit) ▷ r ⊗≫ t ⊗≫
            𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ j ⊗≫ (r ◁ adj.unit ≫ (t ≫ j) ▷ (l ≫ r)) ⊗≫ adj.counit ▷ r ⊗≫ t ⊗≫
            𝟙 _ := by
        rw [← h, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ((j ≫ t) ≫ j) ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ t ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ j ⊗≫ t ⊗≫ 𝟙 _ := by
        rw [adj.right_triangle, hjt]; bicategory
      _ = 𝟙 _ ⊗≫ (j ≫ t) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [hjt]; bicategory

/-- The image of an idempotent on a left adjoint is left adjoint to the image of an idempotent on
the right adjoint, when the two correspond under the adjunction. -/
theorem nonempty_adjunction_karoubi {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {e : f ⟶ f}
    (he : e ≫ e = e) {e' : g ⟶ g} (he' : e' ≫ e' = e')
    (h : e' ▷ f ≫ adj.counit = g ◁ e ≫ adj.counit) :
    Nonempty (Bicategory.Adjunction (B := LocalIdempotentCompletion B) (a := a) (b := b)
      (⟨f, e, he⟩ : Idempotents.Karoubi (a ⟶ b)) (⟨g, e', he'⟩ : Idempotents.Karoubi (b ⟶ a))) :=
  let P : Idempotents.Karoubi (a ⟶ b) := ⟨f, e, he⟩
  let R : Idempotents.Karoubi (b ⟶ a) := ⟨g, e', he'⟩
  ⟨adjunctionOfRetracts ((LocalIdempotentCompletion.inclusion B).mapAdjunction adj)
    P.decompId_i P.decompId_p P.decompId.symm R.decompId_i R.decompId_p R.decompId.symm
    (Idempotents.Karoubi.Hom.ext (by
      change hcomp₂ (e' ≫ e') (𝟙 f) ≫ 𝟙 (g ≫ f) ≫ adj.counit ≫ 𝟙 (𝟙 b) =
        hcomp₂ (𝟙 g) (e ≫ e) ≫ 𝟙 (g ≫ f) ≫ adj.counit ≫ 𝟙 (𝟙 b)
      simp [hcomp₂, he, he', h]))⟩

end FurtherTheory

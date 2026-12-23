import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Rigidity of a commutative idempotent with a unit part

Let `P` be a commutative idempotent, `f : A ⟶ P` a part on which the two orders of multiplication
agree up to a scalar, and `R` the cofibre of `f`.  Then `A * P ⟶ P * P ⟶ P * R` is zero.  If the
products involved lie on the expected sides of a t-structure, so is `A * R ⟶ P * R`, and the
triangle `A * R ⟶ P * R ⟶ R * R` then forces `A * R` to vanish.  Read for a quotient of `P` and
its fibre, the same lemma gives the vanishing with the mirrored bounds.

## Main results

* `LanglandsTheory.comp_eq_zero_of_orders_agree`: agreeing orders kill `A * P ⟶ P * R`.
* `LanglandsTheory.isZero_of_dist_of_isLE_of_isGE`: the vanishing of the middle product.
* `LanglandsTheory.isZero_of_orders_agree`: the two together.
-/

universe v u w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace LanglandsTheory

section Agree

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If multiplication by `f` from the left is, up to a scalar and the exchange `s`, multiplication
by `f` from the right, whatever kills the second kills the first. -/
theorem comp_eq_zero_of_orders_agree {AP PA PP PR : C} {f₁ : AP ⟶ PP} {f₂ : PA ⟶ PP}
    {s : AP ⟶ PA} {c : k} {q : PP ⟶ PR} (hagree : f₁ = c • (s ≫ f₂)) (hq : f₂ ≫ q = 0) :
    f₁ ≫ q = 0 := by
  rw [hagree, Linear.smul_comp, Category.assoc, hq, comp_zero, smul_zero]

end Agree

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : Triangulated.TStructure C)

/-- For triangles `X ⟶ Y ⟶ Z` and `Z ⟶ W ⟶ V` with `X`, `Z` connective and `Z`, `V` coconnective
in which `Y ⟶ Z ⟶ W` is zero, `Z` is zero. -/
theorem isZero_of_dist_of_isLE_of_isGE {X Y Z W V : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    {δ : Z ⟶ X⟦(1 : ℤ)⟧} (h₁ : Triangle.mk i p δ ∈ distTriang C) {a : Z ⟶ W} {b : W ⟶ V}
    {ε : V ⟶ Z⟦(1 : ℤ)⟧} (h₂ : Triangle.mk a b ε ∈ distTriang C) [t.IsLE X 0] [t.IsLE Z 0]
    [t.IsGE Z 0] [t.IsGE V 0] (h : p ≫ a = 0) : IsZero Z := by
  have : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1)
  have : t.IsGE (V⟦(-1 : ℤ)⟧) 1 := t.isGE_shift V 0 (-1) 1
  obtain ⟨g : X⟦(1 : ℤ)⟧ ⟶ W, hg⟩ := Triangle.yoneda_exact₃ _ h₁ a h
  obtain ⟨g' : X⟦(1 : ℤ)⟧ ⟶ Z, hg'⟩ :=
    Triangle.coyoneda_exact₂ _ h₂ g (t.zero (g ≫ b) (-1) 0)
  have hg₀ : g' = 0 := t.zero g' (-1) 0
  have ha : a = 0 := by
    dsimp only [Triangle.mk] at hg hg'
    rw [hg, hg', hg₀, zero_comp, comp_zero]
  obtain ⟨r : Z ⟶ V⟦(-1 : ℤ)⟧, hr⟩ :=
    Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ h₂) (𝟙 Z)
      (by rw [ha]; exact comp_zero)
  have hr₀ : r = 0 := t.zero r 0 1
  exact (IsZero.iff_id_eq_zero Z).2 (hr.trans (by rw [hr₀]; exact zero_comp))

/-- A part `A` on which the orders agree has zero product with the cofibre `R`, when `A * A` is
connective, `A * R` is in the heart and `R * R` is coconnective. -/
theorem isZero_of_orders_agree {k : Type w} [Semiring k] [Linear k C]
    {AA AP AR PA PP PR RR : C} {i : AA ⟶ AP} {p : AP ⟶ AR} {δ : AR ⟶ AA⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk i p δ ∈ distTriang C) {a : AR ⟶ PR} {b : PR ⟶ RR}
    {ε : RR ⟶ AR⟦(1 : ℤ)⟧} (h₂ : Triangle.mk a b ε ∈ distTriang C)
    [t.IsLE AA 0] [t.IsLE AR 0] [t.IsGE AR 0] [t.IsGE RR 0] {f₁ : AP ⟶ PP} {f₂ : PA ⟶ PP}
    {s : AP ⟶ PA} {c : k} {q : PP ⟶ PR} (hsq : p ≫ a = f₁ ≫ q) (hagree : f₁ = c • (s ≫ f₂))
    (hq : f₂ ≫ q = 0) : IsZero AR :=
  isZero_of_dist_of_isLE_of_isGE t h₁ h₂
    (hsq.trans (comp_eq_zero_of_orders_agree hagree hq))

end LanglandsTheory

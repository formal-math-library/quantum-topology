import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting

/-!
# Homotopy fibre products and diagonals

A product with a fixed simplicial set is a homotopy fibre product.  So a square with sides
`a : W ⟶ X` and `b : W ⟶ Y` over `B` is a homotopy pullback square exactly when `(a, b)` is the
homotopy fibre product of the diagonal of `B`.

## Main results

* `HigherCat.isHomotopyPullback_whiskerRight`, `HigherCat.isHomotopyPullback_whiskerLeft`
* `HigherCat.isHomotopyPullback_diagonal_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AdditionalLemmas.PBordSegal (isHomotopyPullback_of_isSharp)
open CobordismSingularities.Pullback
open Published2.SharpMap (IsSharp isPullback_whiskerRight isWeakEquivalence_baseChange_iff)

namespace HigherCat

variable {W X Y B : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B}

/-- A map of first factors is a homotopy fibre product over the first factors. -/
theorem isHomotopyPullback_whiskerRight (f : X ⟶ B) (Y : SSet.{u}) :
    IsHomotopyPullback (f ▷ Y) (fst X Y) (fst B Y) f := by
  have hs : IsSharp (fst B Y) := fun _ A w hw => (isWeakEquivalence_baseChange_iff w
    (isPullback_whiskerRight A.hom Y) (isPullback_whiskerRight w.left Y)).2 (hw.tensor_right Y)
  exact (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isSharp hs (isPullback_whiskerRight f Y).flip)

/-- A map of second factors is a homotopy fibre product over the second factors. -/
theorem isHomotopyPullback_whiskerLeft (X : SSet.{u}) (g : Y ⟶ B) :
    IsHomotopyPullback (X ◁ g) (snd X Y) (snd X B) g := by
  have h := isHomotopyPullback_whiskerRight g X
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso (β_ X Y).hom)
    (isWeakEquivalence_of_isIso (β_ X B).hom) (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    ?_ ?_ ?_ ?_ ?_ h.w).2 h <;> simp

/-- A homotopy fibre product is one of the diagonal and a product. -/
theorem isHomotopyPullback_diagonal_iff (w : a ≫ f = b ≫ g) : IsHomotopyPullback a b f g ↔
    IsHomotopyPullback (a ≫ f) (lift a b) (lift (𝟙 B) (𝟙 B)) (f ⊗ₘ g) := by
  have h : IsHomotopyPullback g (lift g (𝟙 Y)) (lift (𝟙 B) (𝟙 B)) (B ◁ g) := by
    refine (isHomotopyPullback_paste_vert_iff (isHomotopyPullback_whiskerLeft B g) ?_).2 ?_
    · ext : 1 <;> simp
    · rw [lift_snd, lift_snd]
      exact (isHomotopyPullback_flip_iff _ _ _ _).1
        ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ g g (isWeakEquivalence_id _)).2
          ⟨by simp, isWeakEquivalence_id _⟩)
  have h' : b ≫ lift g (𝟙 Y) = lift a b ≫ f ▷ Y := by ext : 1 <;> simp [w]
  rw [w, MonoidalCategory.tensorHom_def, ← isHomotopyPullback_paste_iff h h',
    isHomotopyPullback_paste_vert_iff (isHomotopyPullback_whiskerRight f Y) h', lift_fst, lift_fst,
    isHomotopyPullback_flip_iff]

end HigherCat

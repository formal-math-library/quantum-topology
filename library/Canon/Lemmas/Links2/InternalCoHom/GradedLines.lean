/-
Internal co-Homs of graded lines.
-/
import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Published2.ModuleCategory.InternalCoHom

/-!
# Internal co-Homs of graded lines

The category of graded lines acts on itself by its tensor product. The line of degree `Y - X` is an
internal co-Hom `⟨X, Y⟩`, with any nonzero scalar as its coevaluation.
-/

namespace CategoryTheory.RibbonBalancedSanity

open MonoidalCategory

/-- The internal co-Hom `⟨X, Y⟩` of two graded lines whose coevaluation is the scalar `c`. -/
noncomputable def lineCoHom (c : ℂˣ) (X Y : Ln ℤ) : Published2.InternalCoHom (Ln ℤ) X Y where
  obj := ⟨Y.as - X.as⟩
  homEquiv Z :=
    { toFun := fun f => mk (c * v f) fun h => by
        rw [v_eq_zero f fun e => h (sub_eq_iff_eq_add'.1 e), mul_zero]
      invFun := fun f => mk (↑c⁻¹ * v f) fun h => by
        rw [v_eq_zero f fun e => h (sub_eq_iff_eq_add'.2 e), mul_zero]
      left_inv := fun f => hom_ext (by simp)
      right_inv := fun f => hom_ext (by simp) }
  homEquiv_naturality f g := hom_ext (mul_assoc _ _ _).symm

end CategoryTheory.RibbonBalancedSanity

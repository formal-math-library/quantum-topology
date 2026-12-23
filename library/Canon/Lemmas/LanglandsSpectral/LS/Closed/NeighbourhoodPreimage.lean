import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.AffineKaehler
import Canon.ClassicalLanglands.TorsorConnection

/-!
# Inverse images on the first neighbourhood of the diagonal

Inverse images of functions compose, and the first neighbourhood over an affine open is affine.

## Main results

* `LanglandsSpectral.appLE_appLE_of_eq`, `LanglandsSpectral.appLE_appLE_section`.
* `LanglandsSpectral.isAffineOpen_firstNeighbourhood`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace LanglandsSpectral

/-- Inverse images of functions compose. -/
theorem appLE_appLE_of_eq {Y₁ Y₂ Y₃ : Scheme.{u}} {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ Y₃} {h : Y₁ ⟶ Y₃}
    (e : f ≫ g = h) {U : Y₃.Opens} {V : Y₂.Opens} {W : Y₁.Opens} (e₁ : V ≤ g ⁻¹ᵁ U)
    (e₂ : W ≤ f ⁻¹ᵁ V) (e₃ : W ≤ h ⁻¹ᵁ U) (a : Γ(Y₃, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ a) = h.appLE U W e₃ a := by
  subst e
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂) a

/-- The inverse image along a section undoes the inverse image. -/
theorem appLE_appLE_section {A B : Scheme.{u}} {g : A ⟶ B} {p : B ⟶ A} (e : g ≫ p = 𝟙 A)
    {U : A.Opens} {V : B.Opens} (h : V ≤ p ⁻¹ᵁ U) (h' : U ≤ g ⁻¹ᵁ V) (a : Γ(A, U)) :
    g.appLE V U h' (p.appLE U V h a) = a :=
  (appLE_appLE_of_eq e h h' (le_refl U) a).trans
    (ConcreteCategory.congr_hom ((Category.id_comp _).trans (A.presheaf.map_id _)) a)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- The first neighbourhood over an affine open of the curve is affine. -/
theorem isAffineOpen_firstNeighbourhood {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen ((firstFst X).left ⁻¹ᵁ U) := by
  have e : (firstFst X).left ⁻¹ᵁ U =
      Scheme.diagonalNeighbourhood.ι X.hom 1 ⁻¹ᵁ squareOpen X.hom U := by
    change fst X.hom 1 ⁻¹ᵁ U = fst X.hom 1 ⁻¹ᵁ U ⊓ snd X.hom 1 ⁻¹ᵁ U
    rw [← preimage_fst_eq_snd, inf_idem]
  have hi : IsAffineOpen (Scheme.diagonalNeighbourhood.ι X.hom 1 ⁻¹ᵁ squareOpen X.hom U) :=
    (isAffineOpen_squareOpen X.hom hU).preimage _
  rw [e]
  exact hi

end LanglandsSpectral

end

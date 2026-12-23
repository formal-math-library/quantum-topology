import Canon.HigherCat.InftyNCat

/-!
# Products of (∞,n)-categories

The product of two (∞,n)-categories is their levelwise product.  The product with a fixed
(∞,n)-category preserves levelwise weak homotopy equivalences, so it acts on the homotopy
category of (∞,n)-categories.

## Main definitions

* `HigherCat.InftyNCat.prodRight C`: the product with `C`, as a functor `E ↦ E × C`.
* `HigherCat.InftyNCat.hoProdRight C`: the product with `C` on the homotopy category.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

variable {n : ℕ}

/-- The product with an (∞,n)-category `C`: the functor that sends `E` to the levelwise cartesian
product `E × C`, which is again a complete n-fold Segal space, and a map `f` to `f × 𝟙 C`, the map
with the two components "first projection, then `f`" and "second projection". -/
def InftyNCat.prodRight (C : InftyNCat.{u} n) : InftyNCat.{u} n ⥤ InftyNCat.{u} n where
  obj E := ⟨E.obj ⊗ C.obj, E.property.tensor C.property⟩
  map f := ObjectProperty.homMk (lift (fst _ C.obj ≫ f.hom) (snd _ C.obj))
  map_id E := by
    apply ObjectProperty.hom_ext
    ext <;> simp
  map_comp f g := by
    apply ObjectProperty.hom_ext
    ext <;> simp

/-- The product with an (∞,n)-category `C` on the homotopy category of (∞,n)-categories: the
functor induced by `E ↦ E × C`, which preserves levelwise weak homotopy equivalences.  It sends
the class of a functor `F` to the class of `F × 𝟙 C`. -/
noncomputable def InftyNCat.hoProdRight (C : InftyNCat.{u} n) :
    (levelwiseWeakEquivalences.{u} n).Localization ⥤
      (levelwiseWeakEquivalences.{u} n).Localization :=
  Localization.Construction.lift (C.prodRight ⋙ (levelwiseWeakEquivalences.{u} n).Q)
    fun E E' f hf => (levelwiseWeakEquivalences.{u} n).Q_inverts _ fun k => by
        have := E.property.2.1 k
        have := E'.property.2.1 k
        have := C.property.2.1 k
        exact isWeakEquivalence_whiskerRight_app C.obj k (hf k)

end HigherCat

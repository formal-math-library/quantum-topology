import Canon.HigherCat.Gamma

/-!
# Morphisms of Segal's category with prescribed values

A morphism of `Γ` is determined by its values at the elements other than the base point.

## Main definitions

* `HigherCat.SegalGamma.ofFun g`: the morphism of `Γ` with values `g`.
* `HigherCat.SegalGamma.hom_ext`: morphisms with the same values are equal.
-/

open CategoryTheory

namespace HigherCat

/-- The morphism from `⟨m⟩` to `⟨m'⟩` of Segal's category `Γ` with prescribed values: it sends
the base point to the base point and the element `β + 1`, for `β : Fin m`, to `g β`. -/
def SegalGamma.ofFun {m m' : ℕ} (g : Fin m → Fin (m' + 1)) : @Quiver.Hom SegalGamma _ m m' :=
  InducedCategory.homMk
    { toFun := Fin.cases 0 g
      map_point := rfl }

/-- Two morphisms of Segal's category `Γ` are equal when they agree at every element. -/
theorem SegalGamma.hom_ext {m m' : ℕ} {f g : @Quiver.Hom SegalGamma _ m m'}
    (h : ∀ j : Fin (m + 1), f.hom.toFun j = g.hom.toFun j) : f = g := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  exact h j

/-- The value of a composite of morphisms of `Γ` is the composite of the values. -/
theorem SegalGamma.comp_toFun {m k l : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (g : @Quiver.Hom SegalGamma _ k l) (j : Fin (m + 1)) :
    (f ≫ g).hom.toFun j = g.hom.toFun (f.hom.toFun j) :=
  rfl

end HigherCat

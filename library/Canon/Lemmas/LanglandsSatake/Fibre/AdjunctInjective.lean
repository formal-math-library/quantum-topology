/-
Injectivity of the classes of a family from a fibre.
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FibreRestriction

/-!
# Injectivity spreads from a fibre

For a family with constant direct images, composition with a map is injective on the classes of
the family when it is on those of one fibre.

## Main results

* `LanglandsSatake.injective_comp_push_map_of_fibre`
-/

universe u v v'

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace LanglandsSatake

section Fibre

open ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{v'} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {S T T₀ : SmoothVariety k} (f : T ⟶ S) (i : T₀ ⟶ T) (f₀ : T₀ ⟶ point) (p : point ⟶ S)
  (hp : IsPullback (toSchemeHom i) (toSchemeHom f₀) (toSchemeHom f) (toSchemeHom p))
  [(O.pull (toPoint S)).Full] [(O.pull (toPoint S)).Faithful] {U : H S} {L M : H T}
  (hU : constantObjects O S U) (hL : constantObjects O S ((O.push f).obj L))

include hp hU hL in
/-- **Injectivity spreads from a fibre.** If the classes of a subobject inject into those of an
object on one fibre and those of the subobject have constant direct image, they inject on the
family. -/
theorem injective_comp_push_map_of_fibre (a : L ⟶ M)
    (h : Function.Injective fun z : (O.pull p).obj U ⟶ (O.push f₀).obj ((O.pull i).obj L) =>
      z ≫ (O.push f₀).map ((O.pull i).map a)) :
    Function.Injective fun x : U ⟶ (O.push f).obj L => x ≫ (O.push f).map a := fun x x' hxx =>
  (bijective_fibreRestriction O f i f₀ p hp hU hL).1 (h (by
    simp only [← fibreRestriction_naturality]
    exact congrArg (fibreRestriction O f i f₀ p hp) hxx))

end Fibre

end LanglandsSatake

end

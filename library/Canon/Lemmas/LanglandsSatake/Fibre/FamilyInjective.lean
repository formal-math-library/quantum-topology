/-
Injectivity of the classes of the lowest part of a family from one fibre.
-/
import Canon.Lemmas.LanglandsSatake.Fibre.AdjunctInjective

/-!
# Injectivity of the classes of a subobject of a family

Let the classes of a family with parameters `S` be the maps out of `G A₀`, with `G` left adjoint
to the direct image to `S` and `A₀` constant. If a map `a : M ⟶ N` of objects on the family is
injective on the classes of one fibre and `M` has constant direct image, composition with `a` is
injective on classes.

## Main results

* `LanglandsSatake.injective_comp_of_fibre`: on the family.
-/

universe u v v'

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{v'} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {S T T₀ : SmoothVariety k} (f : T ⟶ S) (i : T₀ ⟶ T) (f₀ : T₀ ⟶ point) (p : point ⟶ S)
  (hp : IsPullback (toSchemeHom i) (toSchemeHom f₀) (toSchemeHom f) (toSchemeHom p))
  [(O.pull (toPoint S)).Full] [(O.pull (toPoint S)).Faithful] {G : H S ⥤ H T}
  (adj : G ⊣ O.push f) {A₀ : H S} (hA : constantObjects O S A₀) {M N : H T}
  (hM : constantObjects O S ((O.push f).obj M)) (a : M ⟶ N)
  (h : Function.Injective fun z : (O.pull p).obj A₀ ⟶ (O.push f₀).obj ((O.pull i).obj M) =>
    z ≫ (O.push f₀).map ((O.pull i).map a))

include hp adj hA hM h in
/-- **Injectivity on the classes of the family** from one fibre. -/
theorem injective_comp_of_fibre :
    Function.Injective fun y : G.obj A₀ ⟶ M => y ≫ a := fun y y' hy =>
  (adj.homEquiv A₀ M).injective <| injective_comp_push_map_of_fibre O f i f₀ p hp hA hM a h (by
    simp only [← adj.homEquiv_naturality_right]
    exact congrArg (adj.homEquiv A₀ N) hy)

end LanglandsSatake

end

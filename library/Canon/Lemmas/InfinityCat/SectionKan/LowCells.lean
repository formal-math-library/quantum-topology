import Canon.Lemmas.InfinityCat.SectionKan.LowCospan

/-!
# The cells under an object

For a pointed pair `o`, `z` the arrows in `W` from an object `b` to `o` are the cells of `b` and
null arrows, each through one arrow to `z`.  For pointed finite sets these are the maps to one
point that keep a single point and the constant one, for the opposite of the simplex category the
elementary intervals and the constant maps.

## Main definitions

* `InfinityCat.SectionKan.IsCellFamily`
-/

universe w u

open CategoryTheory

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B]

/-- The arrows `ρ i : b ⟶ o` are the arrows in `W` that do not factor through `z`, and those
that do determine their first factor. -/
structure IsCellFamily (W : MorphismProperty B) (o z b : B) {ι : Type w} (ρ : ι → (b ⟶ o)) :
    Prop where
  mem : ∀ i, W (ρ i)
  injective : Function.Injective ρ
  cell_or_null : ∀ f : b ⟶ o, W f →
    (∃ i, f = ρ i) ∨ ∃ g h, W g ∧ W h ∧ (g : b ⟶ z) ≫ h = f
  not_null : ∀ i (g : b ⟶ z) (h : z ⟶ o), W g → W h → g ≫ h ≠ ρ i
  cancel : ∀ (g g' : b ⟶ z) (h : z ⟶ o), W g → W g' → W h → g ≫ h = g' ≫ h → g = g'

end InfinityCat.SectionKan

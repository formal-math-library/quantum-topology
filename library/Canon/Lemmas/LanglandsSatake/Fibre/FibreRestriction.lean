import Canon.Lemmas.LanglandsSatake.Fibre.Constant

/-!
# Restriction of classes to the fibre over a point

Let `f : T ⟶ S` and let `i : T₀ ⟶ T`, `f₀ : T₀ ⟶ W` be the fibre over `a : W ⟶ S`. Inverse image
along `a` followed by base change takes the maps `U ⟶ f_* M` to the maps `a^! U ⟶ f₀_* i^! M`,
naturally in `M` and in `U`. For a point `a` and constant `U` and `f_* M` it is bijective, so the
classes of any two fibres of a family with constant direct image are identified.

## Main definitions

* `LanglandsSatake.fibreRestriction`

## Main results

* `LanglandsSatake.fibreRestriction_naturality`, `LanglandsSatake.fibreRestriction_comp`
* `LanglandsSatake.bijective_fibreRestriction`
* `LanglandsSatake.existsUnique_fibreTransport`: the classes of two fibres.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace LanglandsSatake

open ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {S T W T₀ : SmoothVariety k} (f : T ⟶ S) (i : T₀ ⟶ T) (f₀ : T₀ ⟶ W) (a : W ⟶ S)
  (h : IsPullback (toSchemeHom i) (toSchemeHom f₀) (toSchemeHom f) (toSchemeHom a))

/-- The restriction of a class in `f_* M` to a fibre. -/
def fibreRestriction {U : H S} {M : H T} (x : U ⟶ (O.push f).obj M) :
    (O.pull a).obj U ⟶ (O.push f₀).obj ((O.pull i).obj M) :=
  (O.pull a).map x ≫ (O.baseChange i f₀ f a h).some.hom.app M

/-- Restriction is natural in the object. -/
theorem fibreRestriction_naturality {U : H S} {M M' : H T} (φ : M ⟶ M')
    (x : U ⟶ (O.push f).obj M) :
    fibreRestriction O f i f₀ a h (x ≫ (O.push f).map φ) =
      fibreRestriction O f i f₀ a h x ≫ (O.push f₀).map ((O.pull i).map φ) := by
  have hn := (O.baseChange i f₀ f a h).some.hom.naturality φ
  simp only [fibreRestriction, Functor.map_comp, Category.assoc]
  exact congrArg _ hn

/-- Restriction is natural in the source of the classes. -/
theorem fibreRestriction_comp {U U' : H S} {M : H T} (φ : U' ⟶ U) (x : U ⟶ (O.push f).obj M) :
    fibreRestriction O f i f₀ a h (φ ≫ x) =
      (O.pull a).map φ ≫ fibreRestriction O f i f₀ a h x := by
  simp [fibreRestriction]

section Point

variable {T₁ : SmoothVariety k} (f' : T₀ ⟶ point) (p : point ⟶ S)
  (hp : IsPullback (toSchemeHom i) (toSchemeHom f') (toSchemeHom f) (toSchemeHom p))
  [(O.pull (toPoint S)).Full] [(O.pull (toPoint S)).Faithful] {U : H S} {M : H T}
  (hU : constantObjects O S U) (hM : constantObjects O S ((O.push f).obj M))

include hU hM in
/-- Restriction to the fibre over a point is bijective for constant direct images. -/
theorem bijective_fibreRestriction :
    Function.Bijective (fibreRestriction O f i f' p hp : (U ⟶ (O.push f).obj M) → _) :=
  ((Iso.refl _).homCongr ((O.baseChange i f' f p hp).some.app M)).bijective.comp
    (bijective_pull_map_of_constant O p hU hM) |> fun hb =>
      (congrArg Function.Bijective (funext fun x => by simp [fibreRestriction, Iso.homCongr])).mp hb

variable (j : T₁ ⟶ T) (g : T₁ ⟶ point) (q : point ⟶ S)
  (hq : IsPullback (toSchemeHom j) (toSchemeHom g) (toSchemeHom f) (toSchemeHom q))

include hU hM in
/-- **The classes of two fibres.** A class of one fibre is the restriction of exactly one class
of the family, so it determines one class of the other fibre. -/
theorem existsUnique_fibreTransport
    (y : (O.pull q).obj U ⟶ (O.push g).obj ((O.pull j).obj M)) :
    ∃! z : (O.pull p).obj U ⟶ (O.push f').obj ((O.pull i).obj M),
      ∃ x : U ⟶ (O.push f).obj M,
        fibreRestriction O f j g q hq x = y ∧ fibreRestriction O f i f' p hp x = z := by
  obtain ⟨x, rfl⟩ := (bijective_fibreRestriction O f j g q hq hU hM).2 y
  exact ⟨_, ⟨x, rfl, rfl⟩, fun z ⟨x', hx', hz⟩ => by
    rw [← hz, (bijective_fibreRestriction O f j g q hq hU hM).1 hx']⟩

end Point

end LanglandsSatake

end

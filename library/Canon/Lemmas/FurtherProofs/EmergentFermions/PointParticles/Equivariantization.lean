import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Objects with the action of a group

A group may act on the values of a monoidal functor `W : E ⥤ C` by monoidal automorphisms of `W`. We
say when this makes `E` the category of all objects of `C` with an action of the group in which a
given element acts by a given endomorphism of the identity functor of `C`.

## Main definitions

* `FurtherProofs.EmergentFermions.IsParity`: the endomorphism is the identity on the unit and `-1`
  on the other simple objects.
* `FurtherProofs.EmergentFermions.Equivariantization`: the actions.
* `FurtherProofs.EmergentFermions.Equivariantization.iso`: a group element as an automorphism of
  the functor.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace FurtherProofs.EmergentFermions

/-- An endomorphism of the identity functor that is the identity on the unit and `-1` on the other
simple objects. -/
structure IsParity {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    (p : ∀ V : C, V ⟶ V) : Prop where
  natural {V V' : C} (f : V ⟶ V') : f ≫ p V' = p V ≫ f
  unit : p (𝟙_ C) = 𝟙 _
  simple (V : C) : Simple V → IsEmpty (V ≅ 𝟙_ C) → p V = -𝟙 V

/-- An action of a group on the values of a monoidal functor by monoidal automorphisms, such that
the source is the category of all objects of the target with an action of the group in which `g₀`
acts by `p`. -/
structure Equivariantization {E : Type u} [Category.{v} E] [MonoidalCategory E] {C : Type u'}
    [Category.{v'} C] [MonoidalCategory C] (W : E ⥤ C) [W.Monoidal] (G : Type w) [Group G] (g₀ : G)
    (p : ∀ V : C, V ⟶ V) where
  /-- The action. -/
  act (g : G) (X : E) : W.obj X ⟶ W.obj X
  act_one (X : E) : act 1 X = 𝟙 _
  act_mul (g h : G) (X : E) : act (g * h) X = act h X ≫ act g X
  act_parity (X : E) : act g₀ X = p (W.obj X)
  naturality (g : G) {X Y : E} (f : X ⟶ Y) : W.map f ≫ act g Y = act g X ≫ W.map f
  unit (g : G) : ε W ≫ act g (𝟙_ E) = ε W
  tensor (g : G) (X Y : E) : μ W X Y ≫ act g (X ⊗ Y) = (act g X ⊗ₘ act g Y) ≫ μ W X Y
  exists_map {X Y : E} (φ : W.obj X ⟶ W.obj Y) (h : ∀ g, φ ≫ act g Y = act g X ≫ φ) :
    ∃ f, W.map f = φ
  exists_obj (V : C) (ρ : G → (V ⟶ V)) (h₁ : ρ 1 = 𝟙 V) (h₂ : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
    (h₀ : ρ g₀ = p V) : ∃ (X : E) (i : W.obj X ≅ V), ∀ g, act g X ≫ i.hom = i.hom ≫ ρ g

namespace Equivariantization

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {C : Type u'} [Category.{v'} C]
  [MonoidalCategory C] {W : E ⥤ C} [W.Monoidal] {G : Type w} [Group G] {g₀ : G}
  {p : ∀ V : C, V ⟶ V} (t : Equivariantization W G g₀ p)

/-- The action of a group element as an automorphism of the functor. -/
def iso (g : G) : W ≅ W :=
  NatIso.ofComponents (fun X => ⟨t.act g X, t.act g⁻¹ X,
    by rw [← t.act_mul, inv_mul_cancel, t.act_one],
    by rw [← t.act_mul, mul_inv_cancel, t.act_one]⟩) (t.naturality g)

instance (g : G) : NatTrans.IsMonoidal (t.iso g).hom where
  unit := t.unit g
  tensor := t.tensor g

end Equivariantization

end FurtherProofs.EmergentFermions

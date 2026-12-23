/-
Two monoidal modules over braided categories whose values centralise each other, as one monoidal
bimodule.
-/
import Canon.FurtherTheory.MonoidalBimodule
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.TensorCat.CentralBimodule

/-!
# Commuting monoidal modules

Let `S` and `T` make the linear monoidal category `P` a monoidal right module over `A` and over
`B`, and let every value of `S` centralise every value of `T` in the centre of `P`. Then the
functor `(a, b) ↦ S a ⊗ T b` makes `P` a monoidal bimodule over `A` with the reversed braiding
and `B`.

* `FurtherTheory.MonoidalRightModule.toCentralBimodule S T`: this bimodule.
* `FurtherTheory.MonoidalBimodule.toCentralBimodule T`: the case of a monoidal `A`–`B`-bimodule `T`,
  which is a monoidal right module over `B` and one over `A` with the reversed braiding.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u v₁ u₁ v₂ u₂

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] {iA : BraidedCategory A} {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] {iB : BraidedCategory B} {P : LinearMonoidalCat.{w, v, u} k}

namespace MonoidalRightModule

variable (S : MonoidalRightModule k A P) (T : MonoidalRightModule k B P)

/-- The functor `a ↦ S a ⊗ T b` is additive. -/
theorem additive_sectL_prod (b : B) :
    (Prod.sectL A b ⋙ S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)).Additive where
  map_add {_ _ f g} := by
    have := S.additive
    change S.functor.map (f + g) ⊗ₘ T.functor.map (𝟙 b) =
      (S.functor.map f ⊗ₘ T.functor.map (𝟙 b)) + (S.functor.map g ⊗ₘ T.functor.map (𝟙 b))
    rw [Functor.map_add, MonoidalPreadditive.add_tensor]

/-- The functor `b ↦ S a ⊗ T b` is additive. -/
theorem additive_sectR_prod (a : A) :
    (Prod.sectR a B ⋙ S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)).Additive where
  map_add {_ _ f g} := by
    have := T.additive
    change S.functor.map (𝟙 a) ⊗ₘ T.functor.map (f + g) =
      (S.functor.map (𝟙 a) ⊗ₘ T.functor.map f) + (S.functor.map (𝟙 a) ⊗ₘ T.functor.map g)
    rw [Functor.map_add, MonoidalPreadditive.tensor_add]

/-- The functor `a ↦ S a ⊗ T b` is linear on morphisms. -/
theorem linear_sectL_prod (b : B) :
    (Prod.sectL A b ⋙ S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)).Linear k where
  map_smul f r := by
    have := S.linear
    change S.functor.map (r • f) ⊗ₘ T.functor.map (𝟙 b) =
      r • (S.functor.map f ⊗ₘ T.functor.map (𝟙 b))
    rw [Functor.map_smul, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- The functor `b ↦ S a ⊗ T b` is linear on morphisms. -/
theorem linear_sectR_prod (a : A) :
    (Prod.sectR a B ⋙ S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)).Linear k where
  map_smul f r := by
    have := T.linear
    change S.functor.map (𝟙 a) ⊗ₘ T.functor.map (r • f) =
      r • (S.functor.map (𝟙 a) ⊗ₘ T.functor.map f)
    rw [Functor.map_smul, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The functor `a ↦ S a ⊗ T b` is right exact if tensoring with `T b` is. -/
theorem preservesFiniteColimits_sectL_prod (b : B)
    [PreservesFiniteColimits (tensorRight (T.functor.obj b))] :
    PreservesFiniteColimits
      (Prod.sectL A b ⋙ S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)) := by
  have := S.preservesFiniteColimits
  have := comp_preservesFiniteColimits S.functor (tensorRight (T.functor.obj b))
  refine preservesFiniteColimits_of_natIso (F := S.functor ⋙ tensorRight (T.functor.obj b))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_)
  change S.functor.map f ▷ _ ≫ 𝟙 _ = 𝟙 _ ≫ (S.functor.map f ⊗ₘ T.functor.map (𝟙 b))
  rw [CategoryTheory.Functor.map_id, tensorHom_id, Category.comp_id, Category.id_comp]

/-- The functor `b ↦ S a ⊗ T b` is right exact if tensoring with `S a` is. -/
theorem preservesFiniteColimits_sectR_prod (a : A)
    [PreservesFiniteColimits (tensorLeft (S.functor.obj a))] :
    PreservesFiniteColimits
      (Prod.sectR a B ⋙ S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)) := by
  have := T.preservesFiniteColimits
  have := comp_preservesFiniteColimits T.functor (tensorLeft (S.functor.obj a))
  refine preservesFiniteColimits_of_natIso (F := T.functor ⋙ tensorLeft (S.functor.obj a))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_)
  change _ ◁ T.functor.map f ≫ 𝟙 _ = 𝟙 _ ≫ (S.functor.map (𝟙 a) ⊗ₘ T.functor.map f)
  rw [CategoryTheory.Functor.map_id, id_tensorHom, Category.comp_id, Category.id_comp]

/-- The product of the two functors is braided when their values centralise each other. -/
theorem isProdBraided_prod (h : ∀ a b, Centralize (S.functor.obj a) (T.functor.obj b)) :
    IsProdBraided (S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)) :=
  letI : S.functor.Braided := { braided := S.braided }
  letI : T.functor.Braided := { braided := T.braided }
  isProdBraided_prod_comp_tensor S.functor T.functor h

/-- The monoidal bimodule over `A` with the reversed braiding and `B` given by a monoidal right
module over `A` and one over `B` on the same category, when the values of the two centralise each
other and tensoring with them is right exact: the functor `(a, b) ↦ S a ⊗ T b` to the centre. -/
def toCentralBimodule (h : ∀ a b, Centralize (S.functor.obj a) (T.functor.obj b))
    [∀ a, PreservesFiniteColimits (tensorLeft (S.functor.obj a))]
    [∀ b, PreservesFiniteColimits (tensorRight (T.functor.obj b))] :
    @CentralBimodule.{w, v, u} k _ A _ _ _ _ (reverseBraiding A) B _ _ _ _ _ :=
  @CentralBimodule.mk k _ A _ _ _ _ (reverseBraiding A) B _ _ _ _ _ P
    (S.functor.prod T.functor ⋙ tensor (DrinfeldCenter P)) inferInstance
    (fun b => S.preservesFiniteColimits_sectL_prod T b)
    (fun a => S.preservesFiniteColimits_sectR_prod T a)
    (S.additive_sectL_prod T) (S.linear_sectL_prod T) (S.additive_sectR_prod T)
    (S.linear_sectR_prod T) (S.isProdBraided_prod T h)

end MonoidalRightModule

/-- The functor on pairs of a monoidal `A`–`B`-bimodule, with the factor `B` first: the functor
`(b, a) ↦ S b ⊗ T a` to the centre, as a monoidal bimodule over `B` and `A` with both braidings
reversed. -/
def MonoidalBimodule.toCentralBimodule {S : MonoidalRightModule k B P}
    (T : MonoidalBimodule A (braiding := iA) S)
    [∀ b, PreservesFiniteColimits (tensorLeft (S.functor.obj b))]
    [letI := reverseBraiding A; ∀ a, PreservesFiniteColimits (tensorRight (T.functor.obj a))] :
    @CentralBimodule.{w, v, u} k _ B _ _ _ _ (reverseBraiding B) A _ _ _ _ (reverseBraiding A) :=
  S.toCentralBimodule T.toMonoidalRightModule fun b a => T.centralize a b

end FurtherTheory

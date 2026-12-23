/-
The suspension of a braided fusion category with its products of separable algebras.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.CompletionSplits
import Canon.Lemmas.HigherFusion.Suspension.InclusionEquivalence
import Canon.Lemmas.HigherFusion.Suspension.RelativeDeligne
import Canon.Lemmas.TensorCat.Suspension.Duals
import Canon.Lemmas.TensorCat.Suspension.ModFiniteSemisimple
import Canon.Lemmas.TensorCat.Suspension.UnitSimple
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory

/-!
# Products of separable algebras in a suspension

For any chosen products of module categories over a braided fusion category `B`, the completion
of the delooping takes two separable algebras `P`, `Q` to objects whose product is the image of
the algebra `P ⊗ Q`, multiplied with the inverse braiding: both objects split the same monad on
the regular module category (`HigherFusion.nonempty_tensorObj_equivalence`). So the module
categories have every property of the suspension that the Morita reduction asks for
(`HigherFusion.exists_suspension_data`).
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory Limits TensorCat
open TensorCat.Suspension
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

section Product

variable {X : Type u} [Bicategory.{w, v} X] {Y : Type u} [Bicategory.{w, v} Y]

/-- Two monads as a monad on the pair of their objects. -/
@[reducible]
def prodMonad {a : X} {b : Y} (p : a ⟶ a) [MonObj p] (q : b ⟶ b) [MonObj q] :
    MonObj (show ((a, b) : X × Y) ⟶ (a, b) from p ×ₘ q) where
  one := monadUnit p ×ₘ monadUnit q
  mul := monadMul p ×ₘ monadMul q
  one_mul := Prod.ext (MonObj.one_mul p) (MonObj.one_mul q)
  mul_one := Prod.ext (MonObj.mul_one p) (MonObj.mul_one q)
  mul_assoc := Prod.ext (MonObj.mul_assoc p) (MonObj.mul_assoc q)

/-- The product of two separable monads. -/
def prodSeparableMonad (P : SeparableMonad X) (Q : SeparableMonad Y) : SeparableMonad (X × Y) :=
  letI := prodMonad P.p Q.p
  { obj := (P.obj, Q.obj)
    p := P.p ×ₘ Q.p
    separable := ⟨{
      sec := P.sep.sec ×ₘ Q.sep.sec
      sec_mul := Prod.ext P.sep.sec_mul Q.sep.sec_mul
      mul_sec_dom := Prod.ext P.sep.mul_sec_dom Q.sep.mul_sec_dom
      mul_sec_cod := Prod.ext P.sep.mul_sec_cod Q.sep.mul_sec_cod }⟩ }

end Product

/-- The separable algebra `P ⊗ Q`: the image of the pair under the tensor product of the
delooping. -/
def tensorMonad {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    (P Q : SeparableMonad (MonoidalSingleObj B)) : SeparableMonad (MonoidalSingleObj B) :=
  letI := mapMonad (deloopTensor B) (prodSeparableMonad P Q).p
  { obj := MonoidalSingleObj.star B
    p := (deloopTensor B).map (prodSeparableMonad P Q).p
    separable := mapSection (deloopTensor B) _ (prodSeparableMonad P Q).sep }

/-- The multiplication of the product of two separable algebras exchanges the middle factors by
the inverse braiding, and its unit is that of both. -/
theorem exists_iso_tensorMonad {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] (P Q : SeparableMonad (MonoidalSingleObj B)) :
    ∃ e : ((tensorMonad P Q).p : B) ≅ (P.p : B) ⊗ (Q.p : B),
      (monadUnit (tensorMonad P Q).p : 𝟙_ B ⟶ ((tensorMonad P Q).p : B)) ≫ e.hom =
          (λ_ (𝟙_ B)).inv ≫ ((monadUnit P.p : 𝟙_ B ⟶ (P.p : B)) ⊗ₘ
            (monadUnit Q.p : 𝟙_ B ⟶ (Q.p : B))) ∧
        (monadMul (tensorMonad P Q).p :
            ((tensorMonad P Q).p : B) ⊗ ((tensorMonad P Q).p : B) ⟶
              ((tensorMonad P Q).p : B)) ≫ e.hom =
          (e.hom ⊗ₘ e.hom) ≫ tensorδ (P.p : B) (P.p : B) (Q.p : B) (Q.p : B) ≫
            ((monadMul P.p : (P.p : B) ⊗ (P.p : B) ⟶ (P.p : B)) ⊗ₘ
              (monadMul Q.p : (Q.p : B) ⊗ (Q.p : B) ⟶ (Q.p : B))) := by
  refine ⟨Iso.refl _, (Category.comp_id _).trans rfl, (Category.comp_id _).trans ?_⟩
  exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
    (Category.id_comp _)).symm

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type (max u v)) [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [BraidedCategory B] [TensorCat.IsFusion k B]
  [∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b)] [IsIdempotentComplete Bᴹᵒᵖ]
  [∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]
  [HasCoequalizers Bᴹᵒᵖ] [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsAlgClosed k] [CharZero k] [BraidedCategory B] in
/-- A separable algebra splits its monad on the regular module category. -/
theorem splitsThrough_completion (P : SeparableMonad (MonoidalSingleObj B)) :
    SplitsThrough ((Suspension.inclusion k B).map P.p)
      (mapMul (Suspension.inclusion k B) (monadMul P.p))
      ((Suspension.completion.{w, v, u} k B).obj P) := by
  have h := (splitsThrough_inclusion P).map (Suspension.completion.{w, v, u} k B)
  rw [← mapMul_comp] at h
  exact SplitsThrough.of_trans (Suspension.completionEquiv.{w, v, u} k B).hom
    (isEquivalence_app (Suspension.completionEquiv.{w, v, u} k B) P.obj).1 h

/-- **The product of the images of two separable algebras is the image of their product.** -/
theorem nonempty_tensorObj_equivalence (Pr : Products.{w, v, max u v} k Bᴹᵒᵖ)
    (P Q : SeparableMonad (MonoidalSingleObj B)) :
    Nonempty (Bicategory.Equivalence
      (Pr.monoidalBicategory.tensorObj ((Suspension.completion.{w, v, u} k B).obj P)
        ((Suspension.completion.{w, v, u} k B).obj Q))
      ((Suspension.completion.{w, v, u} k B).obj (tensorMonad P Q))) := by
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  let F := Suspension.inclusion k B
  let χ := (Suspension.extension k B Pr).χ
  have h := ((splitsThrough_completion.{w, v, u} k B P).prod
    (splitsThrough_completion.{w, v, u} k B Q)).map Pr.monoidalBicategory.tensor
  have h₁ : SplitsThrough (((F.prod F).comp Pr.monoidalBicategory.tensor).map (P.p ×ₘ Q.p))
      (mapMul ((F.prod F).comp Pr.monoidalBicategory.tensor) (monadMul P.p ×ₘ monadMul Q.p))
      (Pr.monoidalBicategory.tensorObj ((Suspension.completion.{w, v, u} k B).obj P)
        ((Suspension.completion.{w, v, u} k B).obj Q)) := by
    rw [mapMul_comp]
    exact h
  have h₂ := SplitsThrough.of_trans χ.inv (isEquivalence_app χ (P.obj, Q.obj)).2 h₁
  rw [mapMul_comp] at h₂
  exact SplitsThrough.nonempty_equivalence
    (SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u}
      (k := k) (A := Bᴹᵒᵖ)).isFiniteSemisimple h₂
    (splitsThrough_completion.{w, v, u} k B (tensorMonad P Q))

/-- **Every choice of products is a suspension**: the module categories of a braided fusion
category `B` with the product of the chosen pairings are, along a completion that extends the
inclusion of the delooping and takes products of separable algebras to products, a fusion
2-category whose product is the relative Deligne product. All this is for the reversed braiding. -/
theorem exists_suspension_data (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type w)
    [Category.{w} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B]
    [MonoidalLinear k B] [BraidedCategory B] [TensorCat.IsFusion k B]
    (Pr : Products.{w, w, w} k Bᴹᵒᵖ) :
    haveI := TensorCat.IsLocallyFinite.isIdempotentComplete k B
    haveI : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
      inferInstanceAs (IsIdempotentComplete B)
    ∃ (completion : SeparableMonad (MonoidalSingleObj B) ⥤ᵖ SemisimpleModuleCat.{w, w} k Bᴹᵒᵖ)
      (H : MonoidalHomomorphism (interchangeDelooping B) Pr.monoidalBicategory)
      (_ : Bicategory.Equivalence H.toPseudofunctor (Suspension.inclusion k B)),
      completion.IsEquivalence ∧
        Nonempty (Bicategory.Equivalence H.toPseudofunctor
          ((Suspension.completionInclusion B).comp completion)) ∧
        (∀ P Q : SeparableMonad (MonoidalSingleObj B),
          ∃ (R : SeparableMonad (MonoidalSingleObj B)) (e : (R.p : B) ≅ (P.p : B) ⊗ (Q.p : B)),
            (monadUnit R.p : 𝟙_ B ⟶ (R.p : B)) ≫ e.hom =
                (λ_ (𝟙_ B)).inv ≫ ((monadUnit P.p : 𝟙_ B ⟶ (P.p : B)) ⊗ₘ
                  (monadUnit Q.p : 𝟙_ B ⟶ (Q.p : B))) ∧
              (monadMul R.p : (R.p : B) ⊗ (R.p : B) ⟶ (R.p : B)) ≫ e.hom =
                  (e.hom ⊗ₘ e.hom) ≫ tensorδ (P.p : B) (P.p : B) (Q.p : B) (Q.p : B) ≫
                    ((monadMul P.p : (P.p : B) ⊗ (P.p : B) ⟶ (P.p : B)) ⊗ₘ
                      (monadMul Q.p : (Q.p : B) ⊗ (Q.p : B) ⟶ (Q.p : B))) ∧
              Nonempty (Bicategory.Equivalence
                (Pr.monoidalBicategory.tensorObj (completion.obj P) (completion.obj Q))
                (completion.obj R))) ∧
        Nonempty (@TensorCat.RelativeDeligneTensor k _ B _ _ _ _ (reverseBraiding B) _ _ _
          Pr.monoidalBicategory) ∧
        IsFusionTwoCategory k Pr.monoidalBicategory := by
  have hl : LocallyLinear k (SemisimpleModuleCat.{w, w} k Bᴹᵒᵖ) :=
    SemisimpleModuleCat.locallyLinear
  have hf := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, w, w} (k := k) (A := Bᴹᵒᵖ)
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  have : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
    inferInstanceAs (IsIdempotentComplete B)
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k Bᴹᵒᵖ
  have : ∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b) := fun a b =>
    inferInstanceAs (IsIdempotentComplete
      ((show Bicategory.MonoidalDelooping Bᴹᵒᵖ from a) ⟶ b))
  have := TensorCat.IsMultitensor.hasCoequalizers k Bᴹᵒᵖ
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := Bᴹᵒᵖ)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := Bᴹᵒᵖ)
  refine ⟨Suspension.completion.{w, w, w} k B, Suspension.extension.{w, w, w} k B Pr,
    Bicategory.Equivalence.id _, Suspension.completion_isEquivalence.{w, w, w} k B,
    ⟨Suspension.completionEquiv.{w, w, w} k B⟩, fun P Q => ?_,
    Suspension.nonempty_relativeDeligneTensor.{w, w, w} k B Pr,
    { isLinear := Suspension.isLinear_monoidalBicategory Pr
      isFiniteSemisimpleTwoCategory := hf
      exists_rightDual := fun X => Pr.exists_rightDual.{w, w, w} hf X
      exists_leftDual := fun X => Pr.exists_leftDual.{w, w, w} hf X
      simple_unit := simple_id_regular_mop k B }⟩
  obtain ⟨e, he₁, he₂⟩ := exists_iso_tensorMonad P Q
  exact ⟨tensorMonad P Q, e, he₁, he₂, nonempty_tensorObj_equivalence.{w, w, w} k B Pr P Q⟩

end HigherFusion

end

/-
The monoidal structure that the delooping of a braided fusion category induces on its modules.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.SuspensionProduct
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SuspensionProducts

/-!
# The structure induced from the delooping

Let `B` be a braided fusion category over an algebraically closed field of characteristic zero.  The
separable algebras in `B`, which are the idempotent completion of its delooping, are the module
categories of `B`.  A monoidal structure on the module categories that extends the one of the
delooping is the tensor product of algebras, multiplied through the braiding.

## Main results

* `HigherFusion.Suspension.exists_completion_tensorObj`: the completion and its product.
* `HigherFusion.Suspension.nonempty_deloopingExtension_iff_tensor`: the structures that extend the
  delooping are those with the product given by universal balanced functors.
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory Limits TensorCat TensorCat.Suspension
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Suspension

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]
  {M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}

/-- The morphism of an equivalence is one. -/
theorem isEquivalence_hom {C : Type*} [Bicategory C] {a b : C} (e : Bicategory.Equivalence a b) :
    IsEquivalence e.hom :=
  ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- **`HigherFusion.DeloopingExtension` is the structure induced from the delooping.**  The
idempotent completion of the delooping of `B`, which consists of the separable algebras in `B`, is
equivalent to the module categories, over the delooping.  Under this equivalence the product of
every structure that extends the delooping is the tensor product of algebras. -/
theorem exists_completion_tensorObj (d : DeloopingExtension M) :
    haveI (a b : MonoidalSingleObj B) : IsIdempotentComplete (a ⟶ b) :=
      IsLocallyFinite.isIdempotentComplete k B
    ∃ F : SeparableMonad (MonoidalSingleObj B) ⥤ᵖ SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ,
      F.IsEquivalence ∧
      Bicategory.Equivalent _ d.extension.toPseudofunctor ((completionInclusion B).comp F) ∧
      ∀ P Q : SeparableMonad (MonoidalSingleObj B), ∃ (R : SeparableMonad (MonoidalSingleObj B))
        (e : (R.p : B) ≅ (P.p : B) ⊗ (Q.p : B)),
        (monadMul R.p : (R.p : B) ⊗ (R.p : B) ⟶ (R.p : B)) ≫ e.hom =
          (e.hom ⊗ₘ e.hom) ≫ tensorμ (P.p : B) (Q.p : B) (P.p : B) (Q.p : B) ≫
            ((monadMul P.p : (P.p : B) ⊗ (P.p : B) ⟶ (P.p : B)) ⊗ₘ
              (monadMul Q.p : (Q.p : B) ⊗ (Q.p : B) ⟶ (Q.p : B))) ∧
        Bicategory.Equivalent _ (M.tensorObj (F.obj P) (F.obj Q)) (F.obj R) := by
  have (a b : MonoidalSingleObj B) : IsIdempotentComplete (a ⟶ b) :=
    IsLocallyFinite.isIdempotentComplete k B
  have : IsIdempotentComplete Bᴹᵒᵖ := IsLocallyFinite.isIdempotentComplete k Bᴹᵒᵖ
  have (a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ) : IsIdempotentComplete (a ⟶ b) :=
    inferInstanceAs (IsIdempotentComplete ((show MonoidalDelooping Bᴹᵒᵖ from a) ⟶ b))
  have := IsMultitensor.hasCoequalizers k Bᴹᵒᵖ
  have := IsMultitensor.preservesColimits_tensorLeft k (C := Bᴹᵒᵖ)
  have := IsMultitensor.preservesColimits_tensorRight k (C := Bᴹᵒᵖ)
  refine ⟨completion.{w, v, u} k B, completion_isEquivalence.{w, v, u} k B,
    ⟨_, (isEquivalence_hom d.extensionIso).comp
      (isEquivalence_hom (completionEquiv.{w, v, u} k B))⟩, fun P Q => ?_⟩
  let _ := reverseBraiding B
  obtain ⟨e, -, he⟩ := exists_iso_tensorMonad P Q
  obtain ⟨Pr⟩ := nonempty_products.{w, v, u} k B
  obtain ⟨t⟩ := FurtherTheory.nonempty_equivalence_tensor.{w, v, u} k Pr d
  obtain ⟨r⟩ := nonempty_tensorObj_equivalence.{w, v, u} k B Pr P Q
  let F := completion.{w, v, u} k B
  exact ⟨tensorMonad P Q, e, he, _,
    (isEquivalence_app t (F.obj P, F.obj Q)).2.comp (isEquivalence_hom r)⟩

/-- **The structures of `HigherFusion.DeloopingExtension`** are, for the reversed braiding, those
whose product is given by universal balanced functors. -/
theorem nonempty_deloopingExtension_iff_tensor (Pr : Products.{w, v, max u v} k Bᴹᵒᵖ) :
    Nonempty (@DeloopingExtension k _ B _ _ _ _ (reverseBraiding B) _ _ _ M) ↔
      Nonempty (Bicategory.Equivalence Pr.tensor M.tensor) :=
  ⟨fun ⟨d⟩ => FurtherTheory.nonempty_equivalence_tensor.{w, v, u} k Pr d,
    fun ⟨e⟩ => FurtherTheory.nonempty_deloopingExtension.{w, v, u} k Pr e⟩

end HigherFusion.Suspension

end

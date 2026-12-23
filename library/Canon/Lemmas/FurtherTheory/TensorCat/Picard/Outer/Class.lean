/-
The 2-group of outer bimodule categories over a finite tensor category.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.FullSubgroup
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Twisted

/-!
# The categorical 2-group `Out(C)`

The invertible bimodule categories over `C` that are equivalent to `C` as left module categories
form a full 2-subgroup `Out(C)` of `BrPic(C)`: these are the categories `M_F` up to equivalence.

* `FurtherTheory.OuterTwist.isModuleEquivalent_iff`: being `C` as a left module category.
* `FurtherTheory.OuterTwist.outClass C`: the 2-group `Out(C)`.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k] {A C D : FinTensorCat.{w, w, w + 1} k}

/-- A bimodule category is `A` as a left module category exactly when it is some `M_F`. -/
theorem isModuleEquivalent_iff (M : FinBimodCat k A D) :
    IsModuleEquivalent k A.carrier M.carrier A.carrier ↔
      ∃ (F : D.carrier ⥤ A.carrier) (_ : F.Monoidal) (hF : IsRightExactLinear k F),
        (twisted F hF).IsEquivalent M := by
  refine ⟨exists_twisted_isEquivalent M, fun ⟨F, _, hF, Ψ, hΨ⟩ => ?_⟩
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence Ψ hΨ
  exact ⟨J.toFunctor, J.leftLinear, J.isRightExactLinear.1, J.isRightExactLinear.2.1,
    Functor.IsEquivalence.mk' Ψ.toFunctor (FinBimodCat.toFunctorIso η₂).symm
      (FinBimodCat.toFunctorIso η₁)⟩

/-- The invertible bimodule categories that are `C` as left module categories hold products and
inverses. -/
theorem isFullSubgroup_outer (C : FinTensorCat.{w, w, w + 1} k) :
    IsFullSubgroup fun M : FinBimodCat k C C =>
      M.IsInvertible ∧ IsModuleEquivalent k C.carrier M.carrier C.carrier where
  isInvertible h := h.1
  regular := ⟨FinBimodCat.isInvertible_regular C, 𝟭 C.carrier, leftLinearId,
    inferInstanceAs (𝟭 C.carrier).Additive, inferInstanceAs ((𝟭 C.carrier).Linear k),
    inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  product {M N P} hM hN c := by
    refine ⟨EquivClassCat.exists_inverse_composite c hM.1 hN.1, ?_⟩
    obtain ⟨F, _, hF, Φ, hΦ⟩ := (isModuleEquivalent_iff M).1 hM.2
    obtain ⟨G, _, hG, Ψ, hΨ⟩ := (isModuleEquivalent_iff N).1 hN.2
    obtain ⟨H, -, hH⟩ := (twistedComposite F hF G hG).exists_isInduced_isEquivalence c Φ Ψ hΦ hΨ
    exact (isModuleEquivalent_iff P).2 ⟨G ⋙ F, inferInstance, hG.comp hF, H, hH⟩
  inverse {M N} hM c c' := by
    refine ⟨⟨M, ⟨c'⟩, ⟨c⟩⟩, ?_⟩
    obtain ⟨F, _, hF, Φ, hΦ⟩ := (isModuleEquivalent_iff M).1 hM.2
    obtain ⟨H, -, hH⟩ := (compositeRestrictRight (FinBimodCat.Composite.rightUnit N) F
      hF).exists_isInduced_isEquivalence c' (𝟙 N) Φ
        (inferInstanceAs (𝟭 N.carrier).IsEquivalence) hΦ
    exact ⟨H.toFunctor, H.leftLinear, H.isRightExactLinear.1, H.isRightExactLinear.2.1, hH⟩

/-- The categorical 2-group `Out(C)` of outer equivalences of `C`: the full 2-subgroup of
invertible bimodule categories that are equivalent to `C` as left module categories. -/
def outClass (C : FinTensorCat.{w, w, w + 1} k) : BimodClass k C :=
  fullClass (isFullSubgroup_outer C)

end FurtherTheory.OuterTwist

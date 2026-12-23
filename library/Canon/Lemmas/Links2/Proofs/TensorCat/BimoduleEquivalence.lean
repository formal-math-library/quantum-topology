import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.TensorCat.BimoduleEquivalent

/-!
# Equivalent bimodule categories

`Canon.AreBimoduleEquivalent` asks for bimodule functors in both directions whose composites are
isomorphic to the identities; `TensorCat.FinBimodCat.IsEquivalent` asks for one bimodule functor
that is an equivalence of categories.  For finite bimodule categories between finite tensor
categories the two agree, whichever of the two parts of the library they come from.

## Main results

* `Published2.Links.BimoduleEquivalence.areBimoduleEquivalent_iff`: for finite bimodule categories
  in the sense of `Canon.FiniteBimoduleCat`.
* `Published2.Links.BimoduleEquivalence.areBimoduleEquivalent_toOther_iff`: for finite bimodule
  categories in the sense of `TensorCat.FinBimodCat`.
-/

universe w v u

open CategoryTheory TensorCat

namespace Published2.Links.BimoduleEquivalence

variable {k : Type w} [Field k]

/-- Some bimodule functor between two finite bimodule categories is an equivalence of categories
exactly when the two are equivalent in the bicategory of finite bimodule categories. -/
theorem isEquivalent_iff_nonempty {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D} :
    M.IsEquivalent N ↔ Nonempty (Bicategory.Equivalence M N) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨G, ⟨e⟩, ⟨e'⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence F hF
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.symm e'⟩
  · rintro ⟨e⟩
    let η : 𝟭 M.carrier ≅ e.hom.toFunctor ⋙ e.inv.toFunctor :=
      ⟨e.unit.hom.1, e.unit.inv.1, congrArg Subtype.val e.unit.hom_inv_id,
        congrArg Subtype.val e.unit.inv_hom_id⟩
    let ε : e.inv.toFunctor ⋙ e.hom.toFunctor ≅ 𝟭 N.carrier :=
      ⟨e.counit.hom.1, e.counit.inv.1, congrArg Subtype.val e.counit.hom_inv_id,
        congrArg Subtype.val e.counit.inv_hom_id⟩
    exact ⟨e.hom, (CategoryTheory.Equivalence.mk _ _ η ε).isEquivalence_functor⟩

/-- Finite bimodule categories in the sense of `TensorCat.FinBimodCat` are equivalent in the sense
of `TensorCat.FinBimodCat.IsEquivalent` exactly when they are in the sense of
`Canon.AreBimoduleEquivalent`. -/
theorem areBimoduleEquivalent_toOther_iff {C D : FinTensorCat.{w, v, u} k}
    (M N : FinBimodCat k C D) :
    Canon.AreBimoduleEquivalent k C.toOther.carrier D.toOther.carrier M.toOther.carrier
        N.toOther.carrier ↔
      M.IsEquivalent N :=
  FinBimodCat.areBimoduleEquivalent_toOther_iff.trans isEquivalent_iff_nonempty.symm

/-- Finite bimodule categories in the sense of `Canon.FiniteBimoduleCat` are equivalent in the
sense of `Canon.AreBimoduleEquivalent` exactly when they are in the sense of
`TensorCat.FinBimodCat.IsEquivalent`. -/
theorem areBimoduleEquivalent_iff {S T : Canon.FiniteTensorCat.{w, v, u} k}
    (M N : Canon.FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier) :
    Canon.AreBimoduleEquivalent k S.carrier T.carrier M.carrier N.carrier ↔
      FinBimodCat.IsEquivalent
        (FinBimodCat.ofOther (C := FinTensorCat.ofOther S) (D := FinTensorCat.ofOther T) M)
        (FinBimodCat.ofOther (C := FinTensorCat.ofOther S) (D := FinTensorCat.ofOther T) N) := by
  refine Iff.trans ?_ (areBimoduleEquivalent_toOther_iff _ _)
  exact Iff.rfl

end Published2.Links.BimoduleEquivalence

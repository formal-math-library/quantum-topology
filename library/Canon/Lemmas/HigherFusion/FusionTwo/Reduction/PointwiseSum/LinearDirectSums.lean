/-
Direct sums of linear module endofunctors.
-/
import Canon.Lemmas.Bicategory.DirectSum.Coproduct
import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.LinearEndHom
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.LinearSplit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.ActionDecomposition
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Modifications

/-!
# Direct sums of linear module endofunctors

Pointwise sums of linear module 2-functors are linear, so the 2-category of linear module
endofunctors of a linear module 2-category with direct sums has direct sums.

* `HigherFusion.ModuleTwoFunctor.exists_pointwiseSum`: the pointwise sums.
* `HigherFusion.ModuleTwoFunctor.PointwiseSum.isLinear_sumModule`: linearity.
* `HigherFusion.Reduction.hasFiniteDirectSums_linearEnd`: the direct sums.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  {MC : MonoidalBicategory C} {M : Type u₂} [Bicategory.{w₂, v₂} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]

namespace ModuleTwoFunctor

open Reduction

variable {N : Type u₃} [Bicategory.{w₃, v₃} N] [∀ a b : N, Preadditive (a ⟶ b)]
  [∀ a b : N, CategoryTheory.Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {B : ModuleTwoCategory MC N} {J : Type*}

omit [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] in
variable (k) in
/-- **A family of module 2-functors into a linear module 2-category with decomposed sums has a
pointwise sum.** -/
theorem exists_pointwiseSum [B.IsLinear k] [IsLocallyAdditive N] [Fintype J]
    (h : HasDecompositions N J) (F : J → ModuleTwoFunctor A B) : Nonempty (PointwiseSum F) := by
  choose c E using fun m => h fun j => (F j).obj m
  exact ⟨⟨c, fun m j => (E m).some.ι j, fun m => (E m).some.isCover,
    fun x m => (B.actDecomposition k x (E m).some).isCover⟩⟩

namespace PointwiseSum

variable [LocallyLinear k N] {F : J → ModuleTwoFunctor A B} (S : PointwiseSum F)

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] in
include k in
/-- **A pointwise sum of linear module 2-functors is linear.** -/
theorem isLinear_sumModule (hF : ∀ j, (F j).toPseudofunctor.IsLinear k) :
    S.sumModule.toPseudofunctor.IsLinear k := by
  have hadd : ∀ a b : M, (S.sumModule.toPseudofunctor.mapFunctor a b).Additive := fun a b =>
    { map_add := fun {x y φ ψ} => (S.cover a).squareComm_unique (S.squareComm_map₂ (φ + ψ))
        fun j => by
          have : ((F j).mapFunctor a b).Additive := (hF j).additive a b
          have e : (F j).map₂ (φ + ψ) = (F j).map₂ φ + (F j).map₂ ψ :=
            ((F j).mapFunctor a b).map_add
          exact (congrArg (SquareComm _ _ · _) e).mpr
            ((S.squareComm_map₂ φ j).add k (S.squareComm_map₂ ψ j)) }
  refine ⟨hadd, fun a b => ⟨fun {x y} φ r => (S.cover a).squareComm_unique
    (S.squareComm_map₂ (r • φ)) fun j => ?_⟩⟩
  have : ((F j).mapFunctor a b).Additive := (hF j).additive a b
  have := (hF j).linear a b
  have e : (F j).map₂ (r • φ) = r • (F j).map₂ φ := ((F j).mapFunctor a b).map_smul r φ
  exact (congrArg (SquareComm _ _ · _) e).mpr ((S.squareComm_map₂ φ j).smul r)

end PointwiseSum

end ModuleTwoFunctor

namespace Reduction

open ModuleTwoFunctor

variable {A : ModuleTwoCategory MC M} [LocallyLinear k M] [A.IsLinear k]

variable (k A) in
/-- The 2-category of linear module endofunctors is locally additive. -/
theorem isLocallyAdditive_linearEnd [∀ a b : M, HasFiniteBiproducts (a ⟶ b)] :
    IsLocallyAdditive (LinearModuleEnd k A) where
  homBiproducts F G := by
    let := homPreadditive k A A F.1 G.1
    have := hasFiniteBiproducts_hom k F.1 G.1
    let e := FreeRetraction.homEquivalence F G
    have : e.functor.Additive := { map_add := rfl }
    have : HasFiniteProducts (F ⟶ G) :=
      ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
    exact HasFiniteBiproducts.of_hasFiniteProducts
  whiskerLeft_add _ _ _ _ _ := InducedBicategory.hom₂_ext <| modification_ext fun _ =>
    LocallyLinear.whiskerLeft_add (k := k) _ _ _
  add_whiskerRight _ _ _ := InducedBicategory.hom₂_ext <| modification_ext fun _ =>
    LocallyLinear.add_whiskerRight (k := k) _ _ _

variable (k A) in
/-- **The 2-category of linear module endofunctors has finite direct sums.** -/
theorem hasFiniteDirectSums_linearEnd [HasFiniteDirectSums M] :
    HasFiniteDirectSums (LinearModuleEnd k A) := by
  have := isLocallyAdditive_linearEnd k A
  refine { toIsLocallyAdditive := this, exists_isZero := ?_, nonempty_binaryDirectSum := ?_ }
  · obtain ⟨S⟩ := exists_pointwiseSum (A := A) (B := A) k (hasDecompositions_empty M)
      fun j : Empty => j.elim
    let Z : LinearModuleEnd k A := ⟨S.sumModule, S.isLinear_sumModule fun j => j.elim⟩
    refine ⟨Z, (IsZero.iff_id_eq_zero _).2 (InducedBicategory.hom₂_ext ?_)⟩
    exact S.modification_hom_ext fun j => j.elim
  · intro X₁ X₂
    obtain ⟨S⟩ := exists_pointwiseSum (A := A) (B := A) k (hasDecompositions_bool M)
      fun j => cond j X₁.1 X₂.1
    let P : LinearModuleEnd k A :=
      ⟨S.sumModule, S.isLinear_sumModule fun j => match j with | true => X₁.2 | false => X₂.2⟩
    refine nonempty_binaryDirectSum_of_coproduct (P := P)
      (InducedBicategory.mkHom (S.inclusion true)) (InducedBicategory.mkHom (S.inclusion false))
      (fun {Y} f₁ f₂ => ?_) fun {Y} g g' => ?_
    · let θ : ∀ j, cond j X₁.1 X₂.1 ⟶ Y.1 := fun j => match j with
        | true => f₁.hom
        | false => f₂.hom
      exact ⟨InducedBicategory.mkHom (S.desc θ), ⟨InducedBicategory.isoMk (S.descIso θ true)⟩,
        ⟨InducedBicategory.isoMk (S.descIso θ false)⟩⟩
    · intro ⟨e₁⟩ ⟨e₂⟩
      exact ⟨InducedBicategory.isoMk (S.liftIso fun j => match j with
        | true => (FreeRetraction.homEquivalence X₁ Y).functor.mapIso e₁
        | false => (FreeRetraction.homEquivalence X₂ Y).functor.mapIso e₂)⟩

end Reduction

end HigherFusion

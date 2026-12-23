/-
Separable monads split among linear module endofunctors.
-/
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Split

/-!
# Separable monads split among linear module endofunctors

The module 2-functor through the splitting objects of a monad on a linear module 2-functor is
linear, so separable monads split in the 2-category of linear module endofunctors.

* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.isLinear_splitModule`: linearity.
* `HigherFusion.Reduction.separableMonadsSplit_linearEnd`: separable monads split.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

/-- The modification law survives addition. -/
theorem SquareComm.add (k : Type w) [Field k] {D : Type u₂} [Bicategory.{w₂, v₂} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k D]
    {a b a' b' : D} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ τ : x ⟶ y} {σ' τ' : x' ⟶ y'}
    (h : SquareComm n₁ n₂ σ σ') (h' : SquareComm n₁ n₂ τ τ') :
    SquareComm n₁ n₂ (σ + τ) (σ' + τ') := by
  simp [SquareComm, LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k),
    show _ = _ from h, show _ = _ from h']

end CategoryTheory.Bicategory

namespace HigherFusion

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]

namespace ModuleTwoFunctor.PointwiseSplitting

variable {N : Type u₃} [Bicategory.{w₃, v₃} N] [∀ a b : N, Preadditive (a ⟶ b)]
  [∀ a b : N, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k N] [∀ a b : N, IsIdempotentComplete (a ⟶ b)]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}
  {P : F ⟶ F} {μ : P ≫ P ⟶ P} {η : 𝟙 F ⟶ P} (S : PointwiseSplitting P μ η)

include k in
/-- **The module 2-functor through the splitting objects of a linear one is linear.** -/
theorem isLinear_splitModule (hF : F.toPseudofunctor.IsLinear k) :
    S.splitModule.toPseudofunctor.IsLinear k := by
  have hadd : ∀ a b : M, (S.splitModule.toPseudofunctor.mapFunctor a b).Additive := fun a b =>
    { map_add := fun {x y φ ψ} => (S.descent a).squareComm_unique (S.squareComm_map₂ (φ + ψ)) <| by
        have : (F.mapFunctor a b).Additive := hF.additive a b
        have e : F.map₂ (φ + ψ) = F.map₂ φ + F.map₂ ψ := (F.mapFunctor a b).map_add
        exact (congrArg (SquareComm _ _ · _) e).mpr
          ((S.squareComm_map₂ φ).add k (S.squareComm_map₂ ψ)) }
  refine ⟨hadd, fun a b => ⟨fun {x y} φ r => (S.descent a).squareComm_unique
    (S.squareComm_map₂ (r • φ)) ?_⟩⟩
  have : (F.mapFunctor a b).Additive := hF.additive a b
  have := hF.linear a b
  have e : F.map₂ (r • φ) = r • F.map₂ φ := (F.mapFunctor a b).map_smul r φ
  exact (congrArg (SquareComm _ _ · _) e).mpr ((S.squareComm_map₂ φ).smul r)

end ModuleTwoFunctor.PointwiseSplitting

namespace Reduction

open ModuleTwoFunctor

variable {A : ModuleTwoCategory MC M} [LocallyLinear k M]
  [∀ a b : M, IsIdempotentComplete (a ⟶ b)]

variable (k A) in
/-- **Separable monads split in the 2-category of linear module endofunctors** of a module
2-category in which they split. -/
theorem separableMonadsSplit_linearEnd (h : SeparableMonadsSplit M) :
    SeparableMonadsSplit (LinearModuleEnd k A) := by
  intro F p _ hp
  let : MonObj p.hom :=
    { one := (monadUnit p).hom
      mul := (monadMul p).hom
      one_mul := congrArg (fun x => x.hom) (MonObj.one_mul p)
      mul_one := congrArg (fun x => x.hom) (MonObj.mul_one p)
      mul_assoc := congrArg (fun x => x.hom) (MonObj.mul_assoc p) }
  obtain ⟨sec, h₁, h₂, h₃⟩ := hp
  have hP : IsSeparableMonad p.hom := ⟨sec.hom, congrArg (fun x => x.hom) h₁,
    congrArg (fun x => x.hom) h₂, congrArg (fun x => x.hom) h₃⟩
  obtain ⟨S⟩ := exists_pointwiseSplitting p.hom h hP
  let b : LinearModuleEnd k A := ⟨S.splitModule, S.isLinear_splitModule F.2⟩
  have := S.isSplitEpi_counit hP
  refine ⟨b, InducedBicategory.mkHom S.toSplit, InducedBicategory.mkHom S.ofSplit,
    { adj :=
        { unit := InducedBicategory.mkHom₂ S.adjunction.unit
          counit := InducedBicategory.mkHom₂ S.counit
          left_triangle := InducedBicategory.hom₂_ext S.adjunction.left_triangle
          right_triangle := InducedBicategory.hom₂_ext S.adjunction.right_triangle }
      ψ := InducedBicategory.isoMk S.splitIso
      unit_ψ := InducedBicategory.hom₂_ext S.monadSplitting.unit_ψ
      mul_ψ := InducedBicategory.hom₂_ext S.monadSplitting.mul_ψ }, ?_⟩
  exact IsSplitEpi.mk' ⟨InducedBicategory.mkHom₂ (section_ S.counit),
    InducedBicategory.hom₂_ext (IsSplitEpi.id S.counit)⟩

end Reduction

end HigherFusion

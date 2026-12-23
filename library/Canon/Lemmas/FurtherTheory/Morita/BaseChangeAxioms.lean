/-
The axioms of extension of scalars as a symmetric monoidal homomorphism of Morita bicategories.
-/
import Canon.Lemmas.FurtherTheory.Morita.BaseChangeNatural
import Canon.Lemmas.Morita.ConstantHomomorphism

/-!
# Extension of scalars as a symmetric monoidal homomorphism

Let `K` be a commutative algebra over a commutative ring `k`. Extension of scalars is a symmetric
monoidal homomorphism from the Morita bicategory of `k` to that of `K`: both sides of each axiom
preserve the marked elements.

## Main definitions

* `FurtherTheory.MoritaBaseChange.hom k K`: the symmetric monoidal homomorphism.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2 Morita.Bimodule TensorComparison
open Based (base)

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable (k K : Type u) [CommRing k] [CommRing K] [Algebra k K]

/-- The unit comparison as an adjoint equivalence. -/
def iota : (tensorUnit K).unit ≌ (functor k K).obj (tensorUnit k).unit where
  hom := unitApp k K
  inv := companion (unitEquiv k K).symm
  unit := transportUnit (unitEquiv k K)
  counit := transportCounit (unitEquiv k K)
  left_triangle := Iso.ext
    (eq_of_preserves (leftZigzag (transportUnit (unitEquiv k K)).hom
        (transportCounit (unitEquiv k K)).hom)
      ((λ_ (companion (unitEquiv k K))).hom ≫ (ρ_ (companion (unitEquiv k K))).inv))

instance basedChi (A B : Alg2.{u} k) : Based (χApp (chi k K).hom A B) :=
  Based.companion (chiEquiv K A B)

instance cyclicChi (A B : Alg2.{u} k) : Cyclic (χApp (chi k K).hom A B) :=
  Based.cyclic_companion (chiEquiv K A B)

instance preservesChi {A B C D : Alg2.{u} k} (f : A ⟶ C) (g : B ⟶ D) [Based f] [Based g] :
    Preserves (χNat (chi k K).hom f g).hom :=
  preservesChiNat K f g

instance preservesOmega (A B C : Alg2.{u} k) :
    Preserves (ωFig (chi k K).hom (omegaCell K) A B C).hom :=
  Preserves.symm (omegaCell K A B C)

section TensorIso

variable {K} {X₀ X₁ X₂ X₃ Y₁ Y₂ Z₀ Z₁ Z₂ Z₃ W₁ W₂ : Alg2.{u} K}

instance preservesTensorIso33 {x₁ : X₀ ⟶ X₁} {x₂ : X₁ ⟶ X₂} {x₃ : X₂ ⟶ X₃} {y₁ : X₀ ⟶ Y₁}
    {y₂ : Y₁ ⟶ Y₂} {y₃ : Y₂ ⟶ X₃} {z₁ : Z₀ ⟶ Z₁} {z₂ : Z₁ ⟶ Z₂} {z₃ : Z₂ ⟶ Z₃} {w₁ : Z₀ ⟶ W₁}
    {w₂ : W₁ ⟶ W₂} {w₃ : W₂ ⟶ Z₃} [Based x₁] [Based x₂] [Based x₃] [Based y₁] [Based y₂] [Based y₃]
    [Based z₁] [Based z₂] [Based z₃] [Based w₁] [Based w₂] [Based w₃]
    (e₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (e₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃) [Preserves e₁.hom]
    [Preserves e₂.hom] : Preserves ((tensorAssociator K).tensorIso33 e₁ e₂).hom := by
  unfold TensorAssociator.tensorIso33
  infer_instance

instance preservesTensorIso13 {x : X₀ ⟶ X₃} {y₁ : X₀ ⟶ Y₁} {y₂ : Y₁ ⟶ Y₂} {y₃ : Y₂ ⟶ X₃}
    {z : Z₀ ⟶ Z₃} {w₁ : Z₀ ⟶ W₁} {w₂ : W₁ ⟶ W₂} {w₃ : W₂ ⟶ Z₃} [Based x] [Based y₁] [Based y₂]
    [Based y₃] [Based z] [Based w₁] [Based w₂] [Based w₃] (e₁ : x ≅ y₁ ≫ y₂ ≫ y₃)
    (e₂ : z ≅ w₁ ≫ w₂ ≫ w₃) [Preserves e₁.hom] [Preserves e₂.hom] :
    Preserves ((tensorAssociator K).tensorIso13 e₁ e₂).hom := by
  unfold TensorAssociator.tensorIso13
  infer_instance

end TensorIso

section Unitors

variable {k} (A B : Alg2.{u} k)

instance basedRInvApp : Based ((tensorUnit k).rInvApp A) :=
  Based.companion (rightEquiv A).symm

instance cyclicRInvApp : Cyclic ((tensorUnit k).rInvApp A) :=
  Based.cyclic_companion (rightEquiv A).symm

instance preservesRCounitIso : Preserves ((tensorUnit k).rCounitIso A).hom :=
  Preserves.transportCounit (A := (tensorAssociator k).tensorObj A (tensorUnit k).unit) (B := A)
    (rightEquiv A)

instance preservesRUnitIso : Preserves ((tensorUnit k).rUnitIso A).hom :=
  have := Preserves.transportUnit (A := (tensorAssociator k).tensorObj A (tensorUnit k).unit)
    (B := A) (rightEquiv A)
  ⟨(Preserves.inv (transportUnit (A := (tensorAssociator k).tensorObj A (tensorUnit k).unit)
    (B := A) (rightEquiv A))).map_base⟩

instance preservesMuFig : Preserves ((twoUnitors k).μFig A B).hom := by
  unfold TwoUnitors.μFig
  infer_instance

instance preservesGammaFig :
    Preserves (γFig (S := tensorAssociator k) (S' := tensorAssociator K) (U := tensorUnit k)
      (U' := tensorUnit K) (chi k K).hom (unitApp k K) (gammaCell K) A).hom :=
  Preserves.symm (gammaCell K A)

/-- The mate of the right unit cell, its components typed by the tensor product of objects. -/
def deltaFigCell : (functor k K).map ((tensorUnit k).rInvApp A) ≅
    (tensorUnit K).rInvApp ((functor k K).obj A) ≫
      (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj A)) (unitApp k K) ≫
        chiApp K A (tensorUnit k).unit :=
  (λ_ _).symm ≪≫ whiskerRightIso ((tensorUnit K).rCounitIso ((functor k K).obj A)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso (deltaCell K A).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (((functor k K).mapComp _ _).symm ≪≫
        (functor k K).map₂Iso ((tensorUnit k).rUnitIso A) ≪≫ (functor k K).mapId _) ≪≫ ρ_ _))

instance preservesDeltaFigCell : Preserves (deltaFigCell K A).hom := by
  unfold deltaFigCell
  infer_instance

instance preservesDeltaFig :
    Preserves (δFig (S := tensorAssociator k) (S' := tensorAssociator K) (U := tensorUnit k)
      (U' := tensorUnit K) (chi k K).hom (unitApp k K) (deltaCell K) A).hom :=
  preservesDeltaFigCell K A

end Unitors

/-- The axiom (HTA1). -/
theorem hta1 : HTA1 (S := tensorAssociator k) (S' := tensorAssociator K) (chi k K).hom (omegaCell K)
    (pentagonator k) (pentagonator K) := fun A B C D => by
  unfold hta1Left hta1Right
  exact eq_of_preserves _ _

/-- The axiom (HTA2). -/
theorem hta2 : HTA2 (S := tensorAssociator k) (S' := tensorAssociator K) (U := tensorUnit k)
    (U' := tensorUnit K) (chi k K).hom (unitApp k K) (omegaCell K) (gammaCell K) (deltaCell K)
    (twoUnitors k) (twoUnitors K) := fun A B => by
  unfold hta2Left hta2Right
  exact eq_of_preserves _ _

instance preservesSquare {A B C D : Alg2.{u} k} (f : A ⟶ C) (g : B ⟶ D) [Based f] [Based g]
    (h : IsHom ((tensorAssociator K).tensorHom ((functor k K).map f) ((functor k K).map g)).str
      (((functor k K).map ((tensorAssociator k).tensorHom f g)).str.restrict
        (chiEquiv K A B).toAlgHom (AlgHom.op (chiEquiv K C D).toAlgHom))
      (distrib K f.carrier g.carrier).toLinearMap) :
    Preserves (squareIso (M := (tensorAssociator K).tensorHom ((functor k K).map f)
      ((functor k K).map g)) (N := (functor k K).map ((tensorAssociator k).tensorHom f g)) h).hom :=
  preservesChiNat K f g

/-- The axiom (BHA1). -/
theorem bha1 (A B C : Alg2.{u} k) :
    (bha1a (Br := moritaBraided k) (Br' := moritaBraided K) (chi k K).hom (omegaCell K)
      (braidCell K) A B C).hom =
    (bha1b (Br := moritaBraided k) (Br' := moritaBraided K) (chi k K).hom (omegaCell K)
      (braidCell K) A B C).hom := by
  delta bha1a bha1b tensorComparisonNat source target chi transportEquivalence transportTrans
    transportMaps Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctorStruct.comp
    Prefunctor.comp Function.comp
  dsimp only
  exact eq_of_preserves _ _

/-- The axiom (BHA2). -/
theorem bha2 (A B C : Alg2.{u} k) :
    (bha2a (Br := moritaBraided k) (Br' := moritaBraided K) (chi k K).hom (omegaCell K)
      (braidCell K) A B C).hom =
    (bha2b (Br := moritaBraided k) (Br' := moritaBraided K) (chi k K).hom (omegaCell K)
      (braidCell K) A B C).hom := by
  delta bha2a bha2b ωStar tensorComparisonNat source target chi transportEquivalence transportTrans
    transportMaps Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctorStruct.comp
    Prefunctor.comp Function.comp
  dsimp only
  exact eq_of_preserves _ _

/-- The axiom (SHA1). -/
theorem sha1 : SyllepsisCompatible (Sy := moritaSylleptic k) (Sy' := moritaSylleptic K)
    (chi k K).hom (braidCell K) := fun A B => by
  delta tensorComparisonNat source target chi transportEquivalence transportTrans
    transportMaps Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctorStruct.comp
    Prefunctor.comp Function.comp
  dsimp only
  exact eq_of_preserves _ _

/-- Extension of scalars `A ↦ K ⊗ A`, `M ↦ K ⊗ M`, as a symmetric monoidal homomorphism from the
Morita bicategory of `k` to that of `K`. -/
def hom : SymmetricMonoidalHomomorphism (symMonBicat.{u} k) (symMonBicat.{u} K) where
  toPseudofunctor := functor k K
  χ := chi k K
  ι := iota k K
  ω := omegaCell K
  ω_naturality f g h := omega_natural K f g h
  γ := gammaCell K
  γ_naturality f := gamma_natural K f
  δ := deltaCell K
  δ_naturality f := delta_natural K f
  hta1 := hta1 k K
  hta2 := hta2 k K
  u := braidCell K
  u_naturality f g := braid_natural K f g
  bha1 := bha1 k K
  bha2 := bha2 k K
  sha1 := sha1 k K

end FurtherTheory.MoritaBaseChange

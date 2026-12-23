/-
Tilting modules of a restricted quantum group of finite type over any field: the trivial module,
tensor products and duals.
-/
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.FurtherTheory.TiltingField.HopfStructure
import Canon.Lemmas.FurtherTheory.TiltingRibbon.TypeOneTensor
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.TensorFiltration
import Canon.Lemmas.Tilting.TrivialModule

/-!
# Tensor products and duals of tilting modules over any field

Let `C` be a Cartan datum of finite type, `k` any field and `ζ` a unit of `k`.  The restricted
quantum group at `ζ` is a Hopf algebra, `QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType`.
Its tilting modules are the finite-dimensional representations `M` of type 1 such that `M` and its
dual `M*` have Weyl filtrations.  The trivial module is the Weyl module of highest weight `0`;
`(M ⊗ N)*` is `N* ⊗ M*`; and `M` is its double dual through `K_{2ρ}`.  So the tilting modules are
closed under duals, and under tensor products as soon as the tensor products of Weyl modules have
Weyl filtrations.

## Main results

* `FurtherTheory.TiltingRibbon.isRepHom_weylZeroEquiv`: the Weyl module of highest weight `0` is
  the trivial module, over any commutative ring.
* `FurtherTheory.TiltingRibbon.hasWeylFiltration_tensorRep`: Weyl filtrations of tensor products,
  from those of the tensor products of Weyl modules.
* `FurtherTheory.TiltingRibbon.isMonoidal_of_forall_iff`: the tilting modules contain the trivial
  module and are closed under tensor products.
* `FurtherTheory.TiltingRibbon.rightDual_mem_of_forall_iff`: they are closed under duals.
-/

universe u

namespace FurtherTheory.TiltingRibbon

open QuantumGroup Tilting CategoryTheory MonoidalCategory
open scoped TensorProduct

section Trivial

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- Over any commutative ring, the coordinate on the highest weight vector is an isomorphism from
the Weyl module of highest weight `0` to the trivial representation. -/
theorem isRepHom_weylZeroEquiv :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    Hopf.IsRepHom (WeylModule.action C B ζ 0)
      (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ))
      (weylZeroEquiv C B ζ).toLinearMap := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators _ B ζ) ?_
  rintro a ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
  · refine LinearMap.ext fun w => ?_
    change weylZeroEquiv C B ζ (RestrictedUq.E (RootDatum.rootLattice C) B ζ p.1 p.2 • w) =
      Coalgebra.counit (R := B) (RestrictedUq.E (RootDatum.rootLattice C) B ζ p.1 p.2) *
        weylZeroEquiv C B ζ w
    rw [weylZeroEquiv_E_smul, RestrictedUq.counit_E_ofIsFiniteType]
  · refine LinearMap.ext fun w => ?_
    change weylZeroEquiv C B ζ (RestrictedUq.F (RootDatum.rootLattice C) B ζ p.1 p.2 • w) =
      Coalgebra.counit (R := B) (RestrictedUq.F (RootDatum.rootLattice C) B ζ p.1 p.2) *
        weylZeroEquiv C B ζ w
    rw [weylZeroEquiv_F_smul, RestrictedUq.counit_F_ofIsFiniteType]
  · refine LinearMap.ext fun w => ?_
    change weylZeroEquiv C B ζ (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • w) =
      Coalgebra.counit (R := B) (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ) *
        weylZeroEquiv C B ζ w
    rw [K_smul_weylZero, RestrictedUq.counit_K_ofIsFiniteType, one_mul]

end Trivial

section Field

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) {k : Type u} [Field k]
  {ζ : kˣ}

/-- Over any field, the tensor product of two representations with Weyl filtrations has a Weyl
filtration, as soon as the tensor products of Weyl modules have Weyl filtrations. -/
theorem hasWeylFiltration_tensorRep
    (hW : letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
      ∀ x y : I → ℤ, C.IsDominant x → C.IsDominant y →
        HasWeylFiltration C k ζ (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (WeylModule C k ζ x) (WeylModule C k ζ y)))
    {V X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasWeylFiltration C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      HasWeylFiltration C k ζ X) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V ⊗[k] X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    HasWeylFiltration C k ζ (V ⊗[k] X) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    ⟨fun c a v => by
      change ρ (c • a) v = c • ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X := Module.compHom X σ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    ⟨fun c a v => by
      change σ (c • a) v = c • σ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact HasFiltration.tensor k (RestrictedUq (RootDatum.rootLattice C) k ζ) hV hX
    fun i j => hW i.1 j.1 i.2 j.2

omit [Fintype I] in
/-- Over any field, a representation isomorphic to one with a Weyl filtration has a Weyl
filtration. -/
theorem hasWeylFiltration_of_iso
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (e : M ≅ N)
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      HasWeylFiltration C k ζ M.V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
      Module.compHom N.V N.ρ.toRingHom
    HasWeylFiltration C k ζ N.V := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  exact HasFiltration.of_linearEquiv (Hopf.FDRep.isRepHom_linearEquivOfIso e).toLinearEquiv h

/-- Let `T` be the class of the finite-dimensional representations `M` of type 1 of the restricted
quantum group over a field such that `M` and its dual have Weyl filtrations.  If the tensor
products of Weyl modules have Weyl filtrations, then `T` contains the trivial representation and is
closed under tensor products. -/
theorem isMonoidal_of_forall_iff
    (hW : letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
      ∀ x y : I → ℤ, C.IsDominant x → C.IsDominant y →
        HasWeylFiltration C k ζ (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (WeylModule C k ζ x) (WeylModule C k ζ y))) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
    letI (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
        Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
      Module.compHom N.V N.ρ.toRingHom
    ∀ T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)),
      (∀ M, T M ↔ RestrictedUq.IsTypeOne M.ρ ∧ HasWeylFiltration C k ζ M.V ∧
        HasWeylFiltration C k ζ
          (Mᘁ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).V) →
      T.IsMonoidal := by
  intro T hT
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  let _ (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
      Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  have h1 : HasWeylFiltration C k ζ
      (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))).V :=
    hasFiltration_of_linearEquiv_apply _ (i := ⟨0, fun _ => le_rfl⟩)
      ((isRepHom_weylZeroEquiv hC k ζ).toLinearEquiv (weylZeroEquiv C k ζ)).symm
  refine
    { prop_unit := (hT _).2 ⟨isTypeOne_trivialRep hC k ζ, h1, ?_⟩
      prop_tensor := fun M N hM hN => (hT _).2 ⟨?_, ?_, ?_⟩ }
  · exact hasWeylFiltration_of_iso
      (rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ _)).exact) h1
  · exact isTypeOne_tensorRep hC ((hT M).1 hM).1 ((hT N).1 hN).1
  · exact hasWeylFiltration_tensorRep hC hW M.ρ N.ρ ((hT M).1 hM).2.1 ((hT N).1 hN).2.1
  · exact hasWeylFiltration_of_iso (rightDualTensorIso M N).symm
      (hasWeylFiltration_tensorRep hC hW (Nᘁ).ρ (Mᘁ).ρ ((hT N).1 hN).2.2 ((hT M).1 hM).2.2)

/-- Let `T` be the class of the finite-dimensional representations `M` of type 1 of the restricted
quantum group over a field such that `M` and its dual have Weyl filtrations.  Then `T` is closed
under duals: a representation is isomorphic to its double dual through `K_{2ρ}`. -/
theorem rightDual_mem_of_forall_iff :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
    letI (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
        Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
      Module.compHom N.V N.ρ.toRingHom
    ∀ T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)),
      (∀ M, T M ↔ RestrictedUq.IsTypeOne M.ρ ∧ HasWeylFiltration C k ζ M.V ∧
        HasWeylFiltration C k ζ
          (Mᘁ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).V) →
      ∀ M, T M → T Mᘁ := by
  intro T hT M hM
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  let _ := Hopf.FDRep.pivotalCategory (isPivotalElem_K_twoRho_of_eq (k := k) (ζ := ζ) hC rfl)
  have h := (hT M).1 hM
  exact (hT _).2 ⟨isTypeOne_dualRep hC h.1, h.2.2,
    hasWeylFiltration_of_iso (PivotalCategoryB.pivotalIso M) h.2.1⟩

end Field

end FurtherTheory.TiltingRibbon

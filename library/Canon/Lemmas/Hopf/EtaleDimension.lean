import Canon.Lemmas.Hopf.GlobalDimension
import Canon.Lemmas.Hopf.TensorDimension
import Canon.Lemmas.RingTheory.UnramifiedDimension
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.LinearAlgebra.TensorProduct.Opposite

/-!
# Hopf algebras after an étale change of the centre

Let `U` be a Hopf algebra whose trivial module has projective dimension at most `n`, and `A` a ring
of central elements.  For a flat and unramified `A`-algebra `A'`, essentially of finite type, the
algebra `B = A' ⊗ U` has the homological dimensions of `U`.

## Main results

* `Hopf.hasProjectiveDimensionLT_etale`: modules over `B` have projective dimension at most `n`.
* `Hopf.hasProjectiveDimensionLT_etaleDiagonal`: so has `B` over its enveloping algebra.
* `Hopf.hasProjectiveDimensionLT_etaleBimodule`: all modules over the enveloping algebra have
  projective dimension at most `2 n`, if `U` is isomorphic to its opposite.
-/

universe u

open CategoryTheory TensorProduct

namespace Hopf

private theorem hasProjectiveDimensionLT_of_restrictScalars {R S : Type u} [Ring R] [Ring S]
    (e : R ≃+* S) {n : ℕ} (M : ModuleCat.{u} S)
    (h : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (e : R →+* S)).obj M) n) :
    HasProjectiveDimensionLT M (n + 1) := by
  let : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
    RingHomInvPair.of_ringEquiv e
  let : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
    RingHomInvPair.of_ringEquiv e.symm
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv
    (M := (ModuleCat.restrictScalars (e : R →+* S)).obj M) (N := M) e
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl } n

variable {k A A' U : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  [Algebra A A'] [IsScalarTower k A A'] [Module.Flat A A'] [Algebra.FormallyUnramified A A']
  [Algebra.EssFiniteType A A'] [Ring U] [HopfAlgebra k U] [Algebra A U] [IsScalarTower k A U]
  {n : ℕ} (hU : HasProjectiveDimensionLT (Bialgebra.counitAlgHom k U).augmentationModule (n + 1))

include hU

private theorem hasProjectiveDimensionLT_forall (X : ModuleCat.{u} U) :
    HasProjectiveDimensionLT X (n + 1) :=
  hasProjectiveDimensionLT_of_counit hU X

omit [Algebra k A] [Algebra k A'] [IsScalarTower k A A'] [IsScalarTower k A U] in
/-- **Étale changes of the centre** do not raise the global dimension. -/
theorem hasProjectiveDimensionLT_etale (M : ModuleCat.{u} (A' ⊗[A] U)) :
    HasProjectiveDimensionLT M (n + 1) :=
  Algebra.hasProjectiveDimensionLT_of_formallyUnramified M (hasProjectiveDimensionLT_forall hU _)

/-- Modules over the product of `A' ⊗ U` with an algebra. -/
theorem hasProjectiveDimensionLT_etaleTensor {V : Type u} [Ring V] [Algebra k V] {m : ℕ}
    (M : ModuleCat.{u} ((A' ⊗[A] U) ⊗[k] V))
    (hM : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : V →ₐ[k] (A' ⊗[A] U) ⊗[k] V).toRingHom).obj M) (m + 1)) :
    HasProjectiveDimensionLT M (n + m + 1) :=
  hasProjectiveDimensionLT_of_restrictScalars
    (Algebra.TensorProduct.assoc k A A A' U V).symm.toRingEquiv M
    (Algebra.hasProjectiveDimensionLT_of_formallyUnramified _
      (hasProjectiveDimensionLT_tensorProduct hU _ hM))

attribute [local instance] TensorProduct.Algebra.module

/-- **The diagonal bimodule** has projective dimension at most that of the trivial module. -/
theorem hasProjectiveDimensionLT_etaleDiagonal : HasProjectiveDimensionLT
    (ModuleCat.of ((A' ⊗[A] U) ⊗[k] (A' ⊗[A] U)ᵐᵒᵖ) (A' ⊗[A] U)) (n + 1) := by
  let B := A' ⊗[A] U
  let N := (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight : Bᵐᵒᵖ →ₐ[k] B ⊗[k] Bᵐᵒᵖ).toRingHom).obj
      (ModuleCat.of (B ⊗[k] Bᵐᵒᵖ) B)
  let e : Bᵐᵒᵖ ≃ₗ[Bᵐᵒᵖ] N :=
    { MulOpposite.opAddEquiv.symm with
      map_smul' := fun b x => by
        change x.unop * b.unop = (1 ⊗ₜ[k] b : B ⊗[k] Bᵐᵒᵖ) • x.unop
        rw [TensorProduct.Algebra.smul_def, one_smul]
        rfl }
  have : Projective N := (IsProjective.iff_projective (R := Bᵐᵒᵖ) N).1 (.of_equiv e)
  exact hasProjectiveDimensionLT_etaleTensor hU (m := 0) _
    (projective_iff_hasProjectiveDimensionLT_one.1 this)

/-- **All bimodules** have projective dimension at most twice that of the trivial module, if the
Hopf algebra is isomorphic to its opposite. -/
theorem hasProjectiveDimensionLT_etaleBimodule (σ : U ≃+* Uᵐᵒᵖ)
    (M : ModuleCat.{u} ((A' ⊗[A] U) ⊗[k] (A' ⊗[A] U)ᵐᵒᵖ)) :
    HasProjectiveDimensionLT M (n + n + 1) :=
  hasProjectiveDimensionLT_etaleTensor hU M <| hasProjectiveDimensionLT_of_restrictScalars
    ((Algebra.TensorProduct.congr (AlgEquiv.toOpposite A A') AlgEquiv.refl).trans
      (Algebra.TensorProduct.opAlgEquiv A A A' U)).toRingEquiv _ <|
    Algebra.hasProjectiveDimensionLT_of_formallyUnramified _ <|
      hasProjectiveDimensionLT_of_restrictScalars σ _ <| hasProjectiveDimensionLT_forall hU _

end Hopf

/-
Trivial, tensor product and quotient comodule algebras.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Subalgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Constructions of comodule algebras

The trivial coaction, the diagonal coaction on a tensor product and the coaction on the
quotient by a stable ideal.  With a normalised integral, invariants commute with tensoring by
a trivial algebra.

## Main results

* `RightComodule.invariants_tensor_trivial`: the invariants of `A ⊗ C` for a trivial `C`.
* `RightComodule.IsAlgebraCoaction.quotient`: the quotient by a stable ideal.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

variable {k H A B : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The comodule laws pass to the image of an intertwining map. -/
theorem laws_apply_of_intertwine {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (P : RightComodule k H M) (f : M →ₗ[k] N) (ρ : N →ₗ[k] N ⊗[k] H)
    (hf : f.rTensor H ∘ₗ P.coact = ρ ∘ₗ f) (m : M) :
    TensorProduct.assoc k N H H (ρ.rTensor H (ρ (f m))) =
        (comul (R := k) (A := H)).lTensor N (ρ (f m)) ∧
      TensorProduct.rid k N ((counit (R := k) (A := H)).lTensor N (ρ (f m))) = f m := by
  have h : ρ (f m) = f.rTensor H (P.coact m) := (LinearMap.congr_fun hf m).symm
  constructor
  · rw [h, ← LinearMap.rTensor_comp_apply, ← hf, LinearMap.rTensor_comp_apply]
    have e : ∀ z : (M ⊗[k] H) ⊗[k] H, TensorProduct.assoc k N H H ((f.rTensor H).rTensor H z) =
        f.rTensor (H ⊗[k] H) (TensorProduct.assoc k M H H z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x c =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
        | tmul a b => simp
    rw [e, P.assoc_rTensor_coact]
    induction P.coact m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  · rw [h, rid_lTensor_rTensor, P.rid_lTensor_counit_coact]

/-- An algebra map is a coaction when the laws hold on a tensor product's two factors. -/
def ofAlgHomTensor (ρ : A ⊗[k] B →ₐ[k] (A ⊗[k] B) ⊗[k] H)
    (ha : ∀ a, TensorProduct.assoc k (A ⊗[k] B) H H (ρ.toLinearMap.rTensor H (ρ (a ⊗ₜ 1))) =
        (comul (R := k) (A := H)).lTensor (A ⊗[k] B) (ρ (a ⊗ₜ 1)) ∧
      TensorProduct.rid k (A ⊗[k] B)
        ((counit (R := k) (A := H)).lTensor (A ⊗[k] B) (ρ (a ⊗ₜ 1))) = a ⊗ₜ 1)
    (hb : ∀ b, TensorProduct.assoc k (A ⊗[k] B) H H (ρ.toLinearMap.rTensor H (ρ (1 ⊗ₜ b))) =
        (comul (R := k) (A := H)).lTensor (A ⊗[k] B) (ρ (1 ⊗ₜ b)) ∧
      TensorProduct.rid k (A ⊗[k] B)
        ((counit (R := k) (A := H)).lTensor (A ⊗[k] B) (ρ (1 ⊗ₜ b))) = 1 ⊗ₜ b) :
    RightComodule k H (A ⊗[k] B) :=
  ofAlgHom ρ
    (by
      have key : ((Algebra.TensorProduct.assoc k k k (A ⊗[k] B) H H).toAlgHom.comp
          (Algebra.TensorProduct.map ρ (AlgHom.id k H))).comp ρ =
          (Algebra.TensorProduct.map (AlgHom.id k (A ⊗[k] B))
            (Bialgebra.comulAlgHom k H)).comp ρ :=
        Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ (ha a).1) (AlgHom.ext fun b ↦ (hb b).1)
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)
    (by
      have key : ((Algebra.TensorProduct.rid k k (A ⊗[k] B)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (A ⊗[k] B))
            (Bialgebra.counitAlgHom k H))).comp ρ = AlgHom.id k _ :=
        Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ (ha a).2) (AlgHom.ext fun b ↦ (hb b).2)
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)

variable (k H A) in
/-- The trivial coaction `a ↦ a ⊗ 1`. -/
def trivialAlgebra : RightComodule k H A :=
  ofAlgHom (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)
    (LinearMap.ext fun a ↦ by simp [Algebra.TensorProduct.one_def])
    (LinearMap.ext fun a ↦ by simp)

/-- The trivial coaction is an algebra map. -/
theorem isAlgebraCoaction_trivialAlgebra : (trivialAlgebra k H A).IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- The coaction of the trivial comodule algebra. -/
@[simp]
theorem trivialAlgebra_coact (a : A) : (trivialAlgebra k H A).coact a = a ⊗ₜ 1 :=
  rfl

/-- The diagonal coaction on a tensor product of algebras as an algebra map. -/
def tensorAlgHom (ρ : A →ₐ[k] A ⊗[k] H) (σ : B →ₐ[k] B ⊗[k] H) :
    A ⊗[k] B →ₐ[k] (A ⊗[k] B) ⊗[k] H :=
  Algebra.TensorProduct.productMap
    ((Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k H)).comp ρ)
    ((Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H)).comp σ)

namespace IsAlgebraCoaction

variable {P : RightComodule k H A} {Q : RightComodule k H B}

/-- The first inclusion intertwines a coaction with the diagonal one. -/
theorem tensorAlgHom_tmul_one (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) (a : A) :
    tensorAlgHom hP.algHom hQ.algHom (a ⊗ₜ 1) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
        (AlgHom.id k H)) (P.coact a) :=
  Algebra.TensorProduct.productMap_left_apply _ _ a

/-- The second inclusion intertwines a coaction with the diagonal one. -/
theorem tensorAlgHom_one_tmul (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) (b : B) :
    tensorAlgHom hP.algHom hQ.algHom (1 ⊗ₜ b) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
        (AlgHom.id k H)) (Q.coact b) :=
  Algebra.TensorProduct.productMap_right_apply _ _ b

/-- The diagonal comodule algebra on a tensor product. -/
def tensor (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) :
    RightComodule k H (A ⊗[k] B) :=
  ofAlgHomTensor (tensorAlgHom hP.algHom hQ.algHom)
    (fun a ↦ laws_apply_of_intertwine P
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toLinearMap _
      (LinearMap.ext fun x ↦ (hP.tensorAlgHom_tmul_one hQ x).symm) a)
    (fun b ↦ laws_apply_of_intertwine Q
      (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toLinearMap _
      (LinearMap.ext fun x ↦ (hP.tensorAlgHom_one_tmul hQ x).symm) b)

/-- The diagonal coaction is an algebra map. -/
theorem isAlgebraCoaction_tensor (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) :
    (hP.tensor hQ).IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- The diagonal coaction on a product of pure tensors. -/
theorem tensor_coact_tmul (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) (a : A) (b : B) :
    (hP.tensor hQ).coact (a ⊗ₜ b) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
        (AlgHom.id k H)) (P.coact a) *
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
        (AlgHom.id k H)) (Q.coact b) :=
  rfl

/-- The first inclusion is equivariant. -/
theorem isEquivariant_includeLeft (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) :
    P.IsEquivariant (hP.tensor hQ)
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toLinearMap :=
  LinearMap.ext fun a ↦ (hP.tensorAlgHom_tmul_one hQ a).symm

/-- The second inclusion is equivariant. -/
theorem isEquivariant_includeRight (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) :
    Q.IsEquivariant (hP.tensor hQ)
      (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toLinearMap :=
  LinearMap.ext fun b ↦ (hP.tensorAlgHom_one_tmul hQ b).symm

/-- Invariants of `A ⊗ C` for a trivial factor `C` are the invariants tensored with `C`. -/
theorem invariants_tensor_trivial (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) :
    (hP.tensor (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := B))).invariants =
      LinearMap.range (P.invariants.subtype.rTensor B) := by
  set T := hP.tensor (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := B))
  have hco : ∀ (a : A) (b : B), T.coact (a ⊗ₜ b) =
      ((TensorProduct.mk k A B).flip b).rTensor H (P.coact a) := by
    intro a b
    rw [tensor_coact_tmul]
    induction P.coact a using TensorProduct.induction_on with
    | zero => simp
    | tmul x c => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [← T.reynolds_of_mem hμ hx]
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a b =>
      refine ⟨⟨P.reynolds μ a, P.reynolds_mem_invariants hμ a⟩ ⊗ₜ b, ?_⟩
      rw [LinearMap.rTensor_tmul, T.reynolds_apply, hco, rid_lTensor_rTensor]
      rfl
  · rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a b =>
      show T.coact ((a : A) ⊗ₜ b) = _
      rw [hco, mem_invariants.mp a.2]
      rfl

section Quotient

variable (hP : P.IsAlgebraCoaction) (I : Ideal A) (hI : P.IsStable (I.restrictScalars k))

/-- The coaction induced on the quotient by a stable ideal. -/
def quotientAlgHom : A ⧸ I →ₐ[k] (A ⧸ I) ⊗[k] H :=
  Ideal.Quotient.liftₐ I
    ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k H)).comp hP.algHom)
    fun a ha ↦ by
      obtain ⟨y, hy⟩ := hI a ha
      rw [AlgHom.comp_apply, algHom_apply, ← hy]
      show (Ideal.Quotient.mkₐ k I).toLinearMap.rTensor H _ = 0
      rw [← LinearMap.rTensor_comp_apply,
        show (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ (I.restrictScalars k).subtype = 0 from
          LinearMap.ext fun x ↦ Ideal.Quotient.eq_zero_iff_mem.mpr x.2]
      simp

/-- The quotient comodule algebra by a stable ideal. -/
def quotient : RightComodule k H (A ⧸ I) :=
  ofAlgHom (hP.quotientAlgHom I hI)
    (LinearMap.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (laws_apply_of_intertwine P (Ideal.Quotient.mkₐ k I).toLinearMap
        (hP.quotientAlgHom I hI).toLinearMap (LinearMap.ext fun _ ↦ rfl) a).1)
    (LinearMap.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (laws_apply_of_intertwine P (Ideal.Quotient.mkₐ k I).toLinearMap
        (hP.quotientAlgHom I hI).toLinearMap (LinearMap.ext fun _ ↦ rfl) a).2)

/-- The quotient coaction is an algebra map. -/
theorem isAlgebraCoaction_quotient : (hP.quotient I hI).IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- The quotient map is equivariant. -/
theorem isEquivariant_mk :
    P.IsEquivariant (hP.quotient I hI) (Ideal.Quotient.mkₐ k I).toLinearMap :=
  LinearMap.ext fun _ ↦ rfl

end Quotient

end IsAlgebraCoaction

end RightComodule

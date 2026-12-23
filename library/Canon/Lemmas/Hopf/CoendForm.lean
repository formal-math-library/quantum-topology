/-
The number of a tangle as a composite of morphisms of modules over a Hopf algebra.
-/
import Canon.Lemmas.Hopf.DualCoeff
import Canon.Lemmas.Hopf.DualBraidedIntegral
import Canon.Lemmas.Hopf.ModuleCoend
import Canon.Lyubashenko.LinkNumber

/-!
# The number of a tangle as a composite of morphisms of modules

Let `(A, R, κ)` be a 3-modular Hopf algebra and `F = ∫ X ⊗ X∨` the coend of its finite-dimensional
modules, the dual space of `A`.  A tangle whose `2m` ends lie on the bottom line gives a morphism
`Φ : F^{⊗m} ⟶ 𝟙`, and a morphism `Λ : 𝟙 ⟶ F` is an invariant linear form `α` on `A`.  The number of
`Hopf.IsLyubashenkoValue` is the composite `Φ ∘ Λ^{⊗m}`.

## Main definitions

* `Hopf.FDRep.powTensor V m`: the pure tensors of `V^{⊗m}`, as a multilinear map.
* `Hopf.FDRep.cutTensor m X z`: the pure tensors of `X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨`.

## Main results

* `Hopf.isLyubashenkoValue_iff_powPoint_comp`: the number is the composite `Φ ∘ Λ^{⊗m}`.
-/

namespace Hopf

universe u v

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra TensorCat

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

namespace FDRep

/-- The pure tensors of the tensor power of a module. -/
noncomputable def powTensor (V : FDRep k A) :
    (m : ℕ) → MultilinearMap k (fun _ : Fin m => V.V) (BraidRep.tensorPow V m).V
  | 0 => MultilinearMap.constOfIsEmpty k _ (1 : k)
  | m + 1 => LinearMap.uncurryLeft
      { toFun := fun v => (TensorProduct.mk k V.V (BraidRep.tensorPow V m).V v).compMultilinearMap
          (powTensor V m)
        map_add' := fun v w => by
          ext x
          exact TensorProduct.add_tmul v w _
        map_smul' := fun c v => by
          ext x
          exact (TensorProduct.smul_tmul' c v _).symm }

/-- The pure tensor of a family of `m + 1` vectors. -/
theorem powTensor_succ_apply (V : FDRep k A) (m : ℕ) (v : Fin (m + 1) → V.V) :
    powTensor V (m + 1) v = v 0 ⊗ₜ[k] powTensor V m fun j => v j.succ := rfl

section Legs

attribute [local instance] rigidCategory

variable [Module.Finite k A]

/-- The pure tensors of the source `X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨`. -/
noncomputable def cutTensor : (m : ℕ) → (X : Fin m → FDRep k A) →
    (∀ j, (X j).V ⊗[k] Module.Dual k (X j).V) → (Lyubashenko.cutObj m X).V
  | 0, _, _ => (1 : k)
  | m + 1, X, z => z 0 ⊗ₜ[k] cutTensor m (fun j => X j.succ) fun j => z j.succ

variable {F : FDRep k A} {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F}
  {e : F.V ≃ₗ[k] Module.Dual k A}

/-- The legs `i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` on pure tensors. -/
theorem powLegs_cutTensor : ∀ (m : ℕ) (X : Fin m → FDRep k A)
    (z : ∀ j, (X j).V ⊗[k] Module.Dual k (X j).V),
    (Lyubashenko.powLegs (𝟭 (FDRep k A)) i m X).1 (cutTensor m X z) =
      powTensor F m fun j => (i (X j)).1 (z j)
  | 0, _, _ => rfl
  | m + 1, X, z => by
    rw [powTensor_succ_apply, ← powLegs_cutTensor m]
    rfl

omit [Module.Finite k A] in
/-- The power `Λ^{⊗m}` of a morphism `Λ : 𝟙 ⟶ F` is the pure tensor of `m` times its vector. -/
theorem powPoint_apply (Λ : 𝟙_ (FDRep k A) ⟶ F) : ∀ m : ℕ,
    (Lyubashenko.powPoint Λ m).1 (1 : k) = powTensor F m fun _ => Λ.1 (1 : k)
  | 0 => rfl
  | m + 1 => by
    rw [powTensor_succ_apply, ← powPoint_apply Λ m]
    rfl

end Legs

end FDRep

attribute [local instance] FDRep.rigidCategory

variable [Module.Finite k A] {F : FDRep k A} {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F}
  {e : F.V ≃ₗ[k] Module.Dual k A} {R : A ⊗[k] A} {κ : A} {T : List (List Diagram.Elementary)}
  {m : ℕ}

/-- **The number of a tangle as a composite of morphisms.**  Let `(A, R, κ)` be a 3-modular Hopf
algebra, and let `e` identify the coend `F = ∫ X ⊗ X∨` of its finite-dimensional modules with the
dual space of `A`, the legs with the matrix coefficients.  Let `Φ : F^{⊗m} ⟶ 𝟙` be the morphism that
a bottom tangle `T` induces: its value at matrix coefficients of duals of modules is
`Hopf.tangleForm`.  For a morphism `Λ : 𝟙 ⟶ F` whose linear form the antipode fixes, the scalar of
`Hopf.IsLyubashenkoValue` is the composite `Φ ∘ Λ^{⊗m}`. -/
theorem isLyubashenkoValue_iff_powPoint_comp (H : IsThreeModular k R κ)
    (he : ∀ X z, e ((i X).1 z) = matrixCoeff X.ρ z) {Λ : 𝟙_ (FDRep k A) ⟶ F}
    (hΛ : e (Λ.1 (1 : k)) ∘ₗ dualBraidedAntipode R = e (Λ.1 (1 : k)))
    (hT : Diagram.Sliced.IsBottomTangle T m) {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ (FDRep k A)}
    (hΦ : ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
      ∃ (X : Fin m → FDRep k A) (z : ∀ j, (X j).V ⊗[k] Module.Dual k (X j).V),
        (∀ j, matrixCoeff (X j).ρ (z j) = dualCoeff ρ (a j) (b j)) ∧
        (Lyubashenko.powLegs (𝟭 (FDRep k A)) i m X ≫ Φ).1 (FDRep.cutTensor m X z) =
          tangleForm ρ R κ T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]))
    (z : k) :
    IsLyubashenkoValue k R κ (e (Λ.1 (1 : k))) T m z ↔
      Lyubashenko.powPoint Λ m ≫ Φ = z • 𝟙 (𝟙_ (FDRep k A)) := by
  let Ψ : MultilinearMap k (fun _ : Fin m => Module.Dual k A) k :=
    (Φ.1.compMultilinearMap (FDRep.powTensor F m)).compLinearMap fun _ => e.symm.toLinearMap
  have hΨ : ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
      tangleForm ρ R κ T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
        Ψ fun j => dualCoeff ρ (a j) (b j) := by
    intro n ρ a b
    obtain ⟨X, y, hy, h⟩ := hΦ n ρ a b
    have h1 : (fun j => (i (X j)).1 (y j)) = fun j => e.symm (dualCoeff ρ (a j) (b j)) :=
      funext fun j => (e.symm_apply_eq.mpr ((hy j).symm.trans (he _ _).symm)).symm
    rw [← h]
    refine (congrArg Φ.1 (FDRep.powLegs_cutTensor m X y)).trans ?_
    rw [h1]
    rfl
  have hz : Ψ (fun _ => e (Λ.1 (1 : k))) = (Lyubashenko.powPoint Λ m ≫ Φ).1 (1 : k) := by
    refine Eq.trans ?_ (congrArg Φ.1 (FDRep.powPoint_apply Λ m)).symm
    change Φ.1 (FDRep.powTensor F m fun _ => e.symm (e (Λ.1 (1 : k)))) = _
    rw [e.symm_apply_apply]
  have key : (z = Ψ fun _ => e (Λ.1 (1 : k))) ↔
      Lyubashenko.powPoint Λ m ≫ Φ = z • 𝟙 (𝟙_ (FDRep k A)) := by
    rw [hz]
    constructor
    · intro h
      refine FDRep.hom_ext (LinearMap.ext_ring (h.symm.trans ?_))
      exact (mul_one z).symm
    · intro h
      rw [h]
      exact (mul_one z).symm
  rw [← key]
  constructor
  · rintro ⟨-, -, -, -, Ψ', hΨ', rfl⟩
    rw [multilinearMap_ext_dualCoeff (antipode_bijective k A) Ψ' Ψ fun n ρ a b =>
      (hΨ' n ρ a b).symm.trans (hΨ n ρ a b)]
  · exact fun h => ⟨H, (isAdInvariant_iff_apply_mul_comm _).mp
      ((FDRep.exists_unitHom_iff he _).mp ⟨Λ, rfl⟩), hΛ, hT, Ψ, hΨ, h⟩

end Hopf

/-
The complex of several ends is the tensor product of the complexes of the ends.
-/
import Canon.InstantonFloer.Admissible.Complex
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Matrices

/-!
# Complexes of several ends

The differential of a family of complexes of admissible bundles.

## Main results

* `FurtherProofs.AdmissibleFloer.operatorOfMatrix_familyCount_comp_familyEquiv`: the differential
  of a family is that of the tensor product of the first complex and the others.
* `FurtherProofs.AdmissibleFloer.operatorOfMatrix_familyCount_comp_self`: its square is zero.
-/

open InstantonFloer.Admissible TensorProduct

noncomputable section

namespace FurtherProofs.AdmissibleFloer

theorem operatorOfMatrix_single_apply {α : Type*} [Finite α] (n : α → α → ℂ) (x : α) (c : ℂ)
    (y : α) : operatorOfMatrix n (Finsupp.single x c) y = c * n x y :=
  mapOfMatrix_single_apply n x c y

theorem operatorOfMatrix_comp_parityInvolution {α : Type*} [Finite α] {ε : α → ZMod 2}
    {n : α → α → ℂ} (h : ∀ x y, n x y ≠ 0 → ε x = ε y + 1) :
    operatorOfMatrix n ∘ₗ parityInvolution ε = -(parityInvolution ε ∘ₗ operatorOfMatrix n) :=
  mapOfMatrix_comp_parityInvolution h

variable {m : ℕ}

/-- **The differential of a family** is that of the tensor product of the first complex and the
others. -/
theorem operatorOfMatrix_familyCount_comp_familyEquiv {C : Fin (m + 1) → Type*} [∀ i, Finite (C i)]
    (ε : ∀ i, C i → ZMod 2) (n : ∀ i, C i → C i → ℂ) :
    operatorOfMatrix (familyCount ε n) ∘ₗ (familyEquiv C).toLinearMap =
      (familyEquiv C).toLinearMap ∘ₗ
        (TensorProduct.map (operatorOfMatrix (n 0)) LinearMap.id +
          TensorProduct.map (parityInvolution (ε 0))
            (operatorOfMatrix (familyCount (fun i => ε i.succ) fun i => n i.succ))) :=
  mapOfMatrix_familyCount_comp_familyEquiv ε n

/-- The differential of a family of one complex. -/
theorem operatorOfMatrix_familyCount_one {C : Fin 1 → Type*} [∀ i, Finite (C i)]
    (ε : ∀ i, C i → ZMod 2) (n : ∀ i, C i → C i → ℂ) :
    operatorOfMatrix (familyCount ε n) ∘ₗ
        (Finsupp.domLCongr (R := ℂ) (M := ℂ) (Equiv.piUnique C).symm).toLinearMap =
      (Finsupp.domLCongr (R := ℂ) (M := ℂ) (Equiv.piUnique C).symm).toLinearMap ∘ₗ
        operatorOfMatrix (n default) :=
  mapOfMatrix_familyCount_one ε n

/-- The square of the differential of a family is zero. -/
theorem operatorOfMatrix_familyCount_comp_self {C : Fin m → Type*} [∀ i, Finite (C i)]
    {ε : ∀ i, C i → ZMod 2} {n : ∀ i, C i → C i → ℂ}
    (h : ∀ i, operatorOfMatrix (n i) ∘ₗ operatorOfMatrix (n i) = 0)
    (h' : ∀ i x y, n i x y ≠ 0 → ε i x = ε i y + 1) :
    operatorOfMatrix (familyCount ε n) ∘ₗ operatorOfMatrix (familyCount ε n) = 0 :=
  mapOfMatrix_familyCount_comp_self h h'

end FurtherProofs.AdmissibleFloer

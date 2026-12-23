/-
Maps of free modules given by matrices, and the differential of a tensor product of complexes with
bases.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Matrices of Floer complexes

A Floer complex is a free module with a basis, and its differential is given by its matrix.  A
manifold with several ends has as generators the families of generators at its ends, and one
generator changes at a time.  This is the tensor product of the complexes of the ends.

## Main definitions

* `FurtherProofs.AdmissibleFloer.mapOfMatrix`: the map with a given matrix.
* `FurtherProofs.AdmissibleFloer.familyCount`: the matrix of the differential of a family.
* `FurtherProofs.AdmissibleFloer.familyEquiv`: the chains of a family as a tensor product.

## Main results

* `FurtherProofs.AdmissibleFloer.mapOfMatrix_familyCount_comp_familyEquiv`: the differential of a
  family is that of the tensor product of the first complex and the others.
* `FurtherProofs.AdmissibleFloer.mapOfMatrix_familyCount_comp_self`: its square is zero.
-/

open TensorProduct

noncomputable section

namespace FurtherProofs.AdmissibleFloer

variable {R : Type*} [CommRing R]

/-- The sign `(-1) ^ p`. -/
def paritySign (p : ZMod 2) : R := if p = 0 then 1 else -1

theorem paritySign_mul_self (p : ZMod 2) : paritySign p * paritySign p = (1 : R) := by
  unfold paritySign
  split_ifs <;> simp

theorem paritySign_add_one (p : ZMod 2) : paritySign (p + 1) = -(paritySign p : R) := by
  have h : p + 1 = 0 ↔ p ≠ 0 := by decide +revert
  by_cases hp : p = 0 <;> simp [paritySign, h, hp]

/-- The involution of the chains that belongs to a parity of the generators. -/
def parityInvolution {α : Type*} (ε : α → ZMod 2) : (α →₀ R) →ₗ[R] (α →₀ R) :=
  Finsupp.linearCombination R fun x => Finsupp.single x (paritySign (ε x))

theorem parityInvolution_single {α : Type*} (ε : α → ZMod 2) (x : α) (c : R) :
    parityInvolution ε (Finsupp.single x c) = Finsupp.single x (paritySign (ε x) * c) := by
  simp [parityInvolution, mul_comm]

theorem parityInvolution_apply {α : Type*} (ε : α → ZMod 2) (v : α →₀ R) (x : α) :
    parityInvolution ε v x = paritySign (ε x) * v x := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw, mul_add]
  | single y c => by_cases h : y = x <;> simp [parityInvolution_single, h]

theorem parityInvolution_comp_self {α : Type*} (ε : α → ZMod 2) :
    parityInvolution ε ∘ₗ parityInvolution ε = (LinearMap.id : (α →₀ R) →ₗ[R] (α →₀ R)) := by
  refine LinearMap.ext fun v => Finsupp.ext fun x => ?_
  simp [parityInvolution_apply, ← mul_assoc, paritySign_mul_self]

/-- The map of chains with the matrix `f`. -/
def mapOfMatrix {α β : Type*} (f : α → β → R) : (α →₀ R) →ₗ[R] (β →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ y, Finsupp.single y (f x y)

theorem mapOfMatrix_single_apply {α β : Type*} [Finite β] (f : α → β → R) (x : α) (c : R) (y : β) :
    mapOfMatrix f (Finsupp.single x c) y = c * f x y := by
  have := Fintype.ofFinite β
  classical
  simp [mapOfMatrix, finsum_eq_sum_of_fintype, Finsupp.single_apply]

theorem mapOfMatrix_apply {α β : Type*} [Fintype α] [Finite β] (f : α → β → R) (v : α →₀ R)
    (y : β) : mapOfMatrix f v y = ∑ x, v x * f x y := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw, add_mul, Finset.sum_add_distrib]
  | single x c => simp [mapOfMatrix_single_apply, Finsupp.single_apply]

theorem mapOfMatrix_comp {α β γ : Type*} [Fintype β] [Finite γ] (f : α → β → R) (g : β → γ → R) :
    mapOfMatrix g ∘ₗ mapOfMatrix f = mapOfMatrix fun x z => ∑ y, f x y * g y z := by
  refine Finsupp.lhom_ext fun x c => Finsupp.ext fun z => ?_
  simp [mapOfMatrix_apply, mapOfMatrix_single_apply, Finset.mul_sum, mul_assoc]

theorem mapOfMatrix_comp_parityInvolution {α : Type*} [Finite α] {ε : α → ZMod 2}
    {n : α → α → R} (h : ∀ x y, n x y ≠ 0 → ε x = ε y + 1) :
    mapOfMatrix n ∘ₗ parityInvolution ε = -(parityInvolution ε ∘ₗ mapOfMatrix n) := by
  refine Finsupp.lhom_ext fun x c => Finsupp.ext fun y => ?_
  by_cases hxy : n x y = 0
  · simp [parityInvolution_single, parityInvolution_apply, mapOfMatrix_single_apply, hxy]
  · simp [parityInvolution_single, parityInvolution_apply, mapOfMatrix_single_apply, h x y hxy,
      paritySign_add_one, mul_assoc]

variable {m : ℕ}

open Classical in
/-- The matrix of the differential of a tensor product of complexes with bases: one of the
generators changes, with the sign for passing those before it. -/
def familyCount {C : Fin m → Type*} (ε : ∀ i, C i → ZMod 2) (n : ∀ i, C i → C i → R)
    (x y : ∀ i, C i) : R :=
  ∑ i, if Function.update x i (y i) = y then
    (∏ j ∈ Finset.Iio i, paritySign (ε j (x j))) * n i (x i) (y i) else 0

open Classical in
/-- The first generator changes or one of the others. -/
theorem familyCount_cons {C : Fin (m + 1) → Type*} (ε : ∀ i, C i → ZMod 2)
    (n : ∀ i, C i → C i → R) (a b : C 0) (x y : ∀ i : Fin m, C i.succ) :
    familyCount ε n (Fin.cons a x) (Fin.cons b y) = (if x = y then n 0 a b else 0) +
      if a = b then paritySign (ε 0 a) *
        familyCount (fun i => ε i.succ) (fun i => n i.succ) x y else 0 := by
  have h (i : Fin m) (f : Fin (m + 1) → R) :
      ∏ j ∈ Finset.Iio i.succ, f j = f 0 * ∏ j ∈ Finset.Iio i, f j.succ := by
    simp only [← Finset.filter_gt_eq_Iio, Finset.prod_filter, Fin.prod_univ_succ]
    simp
  have h0 : Finset.Iio (0 : Fin (m + 1)) = ∅ := rfl
  rw [familyCount, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_inj, h,
    true_and, familyCount, Finset.mul_sum, h0, Finset.prod_empty, one_mul]
  by_cases hab : a = b <;> simp [hab, mul_assoc]

/-- The chains of a family as a tensor product. -/
def familyEquiv (C : Fin (m + 1) → Type*) :
    (C 0 →₀ R) ⊗[R] ((∀ i : Fin m, C i.succ) →₀ R) ≃ₗ[R] ((∀ i, C i) →₀ R) :=
  finsuppTensorFinsupp' R (C 0) (∀ i : Fin m, C i.succ) ≪≫ₗ Finsupp.domLCongr (Fin.consEquiv C)

theorem familyEquiv_single (C : Fin (m + 1) → Type*) (a : C 0) (x : ∀ i : Fin m, C i.succ) :
    familyEquiv C (Finsupp.single a (1 : R) ⊗ₜ Finsupp.single x 1) =
      Finsupp.single (Fin.cons a x) 1 := by
  simp [familyEquiv, Fin.consEquiv]

theorem familyEquiv_tmul_apply (C : Fin (m + 1) → Type*) (u : C 0 →₀ R)
    (v : (∀ i : Fin m, C i.succ) →₀ R) (b : C 0) (y : ∀ i : Fin m, C i.succ) :
    familyEquiv C (u ⊗ₜ v) (Fin.cons b y) = u b * v y := by
  simp [familyEquiv, Fin.consEquiv]

/-- **The differential of a family** is that of the tensor product of the first complex and the
others. -/
theorem mapOfMatrix_familyCount_comp_familyEquiv {C : Fin (m + 1) → Type*} [∀ i, Finite (C i)]
    (ε : ∀ i, C i → ZMod 2) (n : ∀ i, C i → C i → R) :
    mapOfMatrix (familyCount ε n) ∘ₗ (familyEquiv C).toLinearMap =
      (familyEquiv C).toLinearMap ∘ₗ
        (TensorProduct.map (mapOfMatrix (n 0)) LinearMap.id +
          TensorProduct.map (parityInvolution (ε 0))
            (mapOfMatrix (familyCount (fun i => ε i.succ) fun i => n i.succ))) := by
  classical
  ext a x y
  obtain ⟨b, y, rfl⟩ : ∃ b z, y = Fin.cons b z := ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
  simp [familyEquiv_single, mapOfMatrix_single_apply, familyCount_cons, familyEquiv_tmul_apply,
    parityInvolution_single, Finsupp.single_apply]

/-- The differential of a family of one complex. -/
theorem mapOfMatrix_familyCount_one {C : Fin 1 → Type*} [∀ i, Finite (C i)]
    (ε : ∀ i, C i → ZMod 2) (n : ∀ i, C i → C i → R) :
    mapOfMatrix (familyCount ε n) ∘ₗ
        (Finsupp.domLCongr (R := R) (M := R) (Equiv.piUnique C).symm).toLinearMap =
      (Finsupp.domLCongr (R := R) (M := R) (Equiv.piUnique C).symm).toLinearMap ∘ₗ
        mapOfMatrix (n default) := by
  ext x y
  have h : Function.update (uniqueElim x) 0 (y 0) = y := funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    simp
  have hx : (uniqueElim x : ∀ i, C i) 0 = x := uniqueElim_default x
  simp [mapOfMatrix_single_apply, familyCount, h, hx, show Finset.Iio (0 : Fin 1) = ∅ from rfl]

/-- The square of the differential of a family is zero. -/
theorem mapOfMatrix_familyCount_comp_self : ∀ {m : ℕ} {C : Fin m → Type*} [∀ i, Finite (C i)]
    {ε : ∀ i, C i → ZMod 2} {n : ∀ i, C i → C i → R},
    (∀ i, mapOfMatrix (n i) ∘ₗ mapOfMatrix (n i) = 0) →
    (∀ i x y, n i x y ≠ 0 → ε i x = ε i y + 1) →
    mapOfMatrix (familyCount ε n) ∘ₗ mapOfMatrix (familyCount ε n) = 0
  | 0, _, _, ε, n, _, _ => by
    have h : mapOfMatrix (familyCount ε n) = 0 := by
      refine Finsupp.lhom_ext fun x c => Finsupp.ext fun y => ?_
      simp [mapOfMatrix_single_apply, familyCount]
    rw [h, LinearMap.zero_comp]
  | m + 1, C, _, ε, n, hn, hε => by
    have h := mapOfMatrix_familyCount_comp_familyEquiv ε n
    have h' := mapOfMatrix_familyCount_comp_self (fun i : Fin m => hn i.succ)
      fun i => hε i.succ
    have h0 : parityInvolution (ε 0) ∘ₗ mapOfMatrix (n 0) +
        mapOfMatrix (n 0) ∘ₗ parityInvolution (ε 0) = 0 := by
      rw [mapOfMatrix_comp_parityInvolution (hε 0)]
      exact LinearMap.ext fun _ => add_neg_cancel _
    rw [← LinearMap.cancel_right (familyEquiv C).surjective, LinearMap.comp_assoc, h,
      ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, LinearMap.zero_comp]
    simp only [LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp, hn, h',
      LinearMap.id_comp, LinearMap.comp_id, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right, zero_add, add_zero]
    rw [← LinearMap.comp_add, ← TensorProduct.map_add_left, h0, TensorProduct.map_zero_left,
      LinearMap.comp_zero]

end FurtherProofs.AdmissibleFloer

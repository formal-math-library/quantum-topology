/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.LowestForms
import Canon.Lemmas.FurtherProofs.AffineModules.SlTwoStrings
import Mathlib.Algebra.Lie.TensorProduct

/-!
# Forms of a tensor product

Let `V` and `W` be irreducible representations of a simple complex Lie algebra, of the highest
weights `a` and `x`.  The forms of lowest weight `y` on `V ⊗ W` are determined by their values at
`V ⊗ w`, with `w` the vector of highest weight.  These are forms of weight `y - x` on `V` that
vanish on the images of `e i ^ (y i + 1)`.  So there are at least as many of these as summands of
highest weight `y` in `V ⊗ W`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra Module QuantumGroup
open scoped TensorProduct

namespace FurtherNotions.FusionRing

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (R : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (T : g →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- The tensor product of two representations. -/
def tensorAction : g →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W) where
  toFun x := (R x).rTensor W + (T x).lTensor V
  map_add' x y := by
    rw [map_add, map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]
    abel
  map_smul' c x := by
    rw [map_smul, map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, smul_add,
      RingHom.id_apply]
  map_lie' {x y} := by
    rw [LieHom.map_lie, LieHom.map_lie]
    refine TensorProduct.ext' fun v w => ?_
    simp only [LieRing.of_associative_ring_bracket, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Module.End.mul_apply, map_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

/-- The values of the action on the tensor product at pure tensors. -/
@[simp]
theorem tensorAction_tmul (x : g) (v : V) (w : W) :
    tensorAction R T x (v ⊗ₜ w) = R x v ⊗ₜ w + v ⊗ₜ T x w := rfl

/-- The forms of weight `y - x` that vanish on the images of the powers `y i + 1` of the raising
generators. -/
def tensorForms (x y : ι → ℕ) : Submodule ℂ (Dual ℂ V) where
  carrier := {ζ | (∀ i z, ζ (R (b.h i) z) = ((y i : ℂ) - x i) * ζ z) ∧
    ∀ i z, ζ ((R (b.e i) ^ (y i + 1)) z) = 0}
  add_mem' := fun ⟨h, h'⟩ ⟨k, k'⟩ =>
    ⟨fun i z => by simp [h, k, mul_add], fun i z => by simp [h', k']⟩
  zero_mem' := by simp
  smul_mem' c ζ := fun ⟨h, h'⟩ => ⟨fun i z => by simp [h, mul_left_comm], fun i z => by simp [h']⟩

/-- The dual representation. -/
def dualAction : g →ₗ⁅ℂ⁆ Module.End ℂ (Dual ℂ V) where
  toFun x := -(R x).dualMap
  map_add' x y := by
    ext ζ z
    simp [add_comm]
  map_smul' c x := by
    ext ζ z
    simp
  map_lie' {x y} := by
    ext ζ z
    simp [LieRing.of_associative_ring_bracket]

variable {b R T}

/-- The powers of the action on the dual space are the duals of those of the action, up to sign. -/
theorem dualAction_pow_apply (x : g) (n : ℕ) (ζ : Dual ℂ V) (z : V) :
    (dualAction R x ^ n) ζ z = (-1) ^ n * ζ ((R x ^ n) z) := by
  induction n generalizing ζ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ' (R x), Module.End.mul_apply]
    change (-1) ^ n * -ζ (R x _) = _
    ring

/-- A form of lowest weight `y` vanishes on the images of the powers `y i + 1` of the raising
generators. -/
theorem apply_pow_e_eq_zero [FiniteDimensional ℂ V] {y : ι → ℕ} {η : Dual ℂ V}
    (hη : η ∈ lowestForms b R fun i => y i) (i : ι) (z : V) :
    η ((R (b.e i) ^ (y i + 1)) z) = 0 := by
  have h := IsSl2Triple.rep_pow_f_eq_zero (dualAction R) (b.symm.sl2 i) (z := η) (p := y i) (q := 0)
    (LinearMap.ext fun z => ?_) (LinearMap.ext fun z => ?_)
  · have h1 := LinearMap.congr_fun h z
    rw [show b.symm.f i = b.e i from rfl, dualAction_pow_apply, LinearMap.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  · change -η (R (-b.h i) z) = _
    rw [map_neg, LinearMap.neg_apply, map_neg, neg_neg, hη.2, Nat.cast_zero, sub_zero,
      LinearMap.smul_apply, smul_eq_mul, Int.cast_natCast]
  · rw [zero_add, pow_one]
    change -η (R (b.f i) z) = 0
    rw [hη.1, neg_zero]

variable {w : W} {x : ι → ℕ}

/-- A form of lowest weight on `V ⊗ W` at a vector of highest weight of `W`. -/
theorem comp_mem_tensorForms [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (he : ∀ i, T (b.e i) w = 0) (hw : w ∈ b.weightVectors T fun i => x i) {y : ι → ℕ}
    {η : Dual ℂ (V ⊗[ℂ] W)} (hη : η ∈ lowestForms b (tensorAction R T) fun i => y i) :
    η ∘ₗ (TensorProduct.mk ℂ V W).flip w ∈ tensorForms b R x y := by
  refine ⟨fun i z => ?_, fun i z => ?_⟩
  · change η (R (b.h i) z ⊗ₜ w) = _ * η (z ⊗ₜ w)
    have h := hη.2 i (z ⊗ₜ w)
    rw [tensorAction_tmul, Basis.mem_weightVectors.1 hw, TensorProduct.tmul_smul, map_add,
      map_smul, smul_eq_mul] at h
    push_cast at h
    linear_combination h
  · have h (n : ℕ) : (tensorAction R T (b.e i) ^ n) (z ⊗ₜ w) = (R (b.e i) ^ n) z ⊗ₜ w := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, tensorAction_tmul, he, TensorProduct.tmul_zero,
          add_zero, pow_succ', Module.End.mul_apply]
    change η (_ ⊗ₜ w) = 0
    rw [← h]
    exact apply_pow_e_eq_zero hη i _

/-- A vector of highest weight generates an irreducible representation under the lowering
generators. -/
theorem eq_top_of_apply_f_mem
    (hT : ∀ S : Submodule ℂ W, (∀ x, ∀ u ∈ S, T x u ∈ S) → S = ⊥ ∨ S = ⊤) (hw0 : w ≠ 0)
    (he : ∀ i, T (b.e i) w = 0) (hw : w ∈ b.weightVectors T fun i => x i) {S : Submodule ℂ W}
    (hS : w ∈ S) (hf : ∀ i, ∀ u ∈ S, T (b.f i) u ∈ S) : S = ⊤ := by
  classical
  have := IsAddTorsionFree.of_isTorsionFree ℂ g
  have hrel : IsChevalley ℂ (fun i j => b.A j i) b.e b.f :=
    ⟨fun i => b.A_diag_eq_two i, fun i j h => b.lie_e_f_ne i j h, fun i j => by
      rw [(b.sl2 i).lie_e_f, b.lie_h_f, neg_smul, Int.cast_smul_eq_zsmul], fun i j => by
      rw [(b.sl2 i).lie_e_f, b.lie_h_e, Int.cast_smul_eq_zsmul]⟩
  have h := lieSpan_le_stabilizer hrel he (a := fun i => ((x i : ℤ) : ℂ)) fun i => by
    rw [(b.sl2 i).lie_e_f]
    exact Basis.mem_weightVectors.1 hw i
  rw [b.span_ef] at h
  have hbase : w ∈ ⨆ c, loweredSpace T b.f w c :=
    Submodule.mem_iSup_of_mem 0 (Submodule.subset_span Lowered.base)
  have htop := (hT _ fun a => h (LieSubalgebra.mem_top (x := a))).resolve_left fun h =>
    hw0 ((Submodule.mem_bot ℂ).1 (h ▸ hbase))
  refine eq_top_iff.2 (htop.ge.trans (iSup_le fun c => Submodule.span_le.2 fun u hu => ?_))
  induction hu with
  | base => exact hS
  | lower i _ ih => exact hf i _ ih

/-- **The forms of lowest weight on `V ⊗ W`** are at most as many as those of a tensor product
on `V`. -/
theorem finrank_lowestForms_tensorAction_le [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hT : ∀ S : Submodule ℂ W, (∀ x, ∀ u ∈ S, T x u ∈ S) → S = ⊥ ∨ S = ⊤) (hw0 : w ≠ 0)
    (he : ∀ i, T (b.e i) w = 0) (hw : w ∈ b.weightVectors T fun i => x i) (y : ι → ℕ) :
    finrank ℂ (lowestForms b (tensorAction R T) fun i => y i) ≤
      finrank ℂ (tensorForms b R x y) := by
  let F : (lowestForms b (tensorAction R T) fun i => y i) →ₗ[ℂ] tensorForms b R x y :=
    { toFun := fun η => ⟨_, comp_mem_tensorForms he hw η.2⟩
      map_add' := fun η ζ => rfl
      map_smul' := fun c η => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := F) ((injective_iff_map_eq_zero F).2
    fun η h => Subtype.ext (TensorProduct.ext' fun v u => ?_))
  let S : Submodule ℂ W := ⨅ v, LinearMap.ker (η.1 ∘ₗ TensorProduct.mk ℂ V W v)
  have hS {u : W} : u ∈ S ↔ ∀ v, η.1 (v ⊗ₜ u) = 0 := by
    rw [Submodule.mem_iInf]
    rfl
  have htop := eq_top_of_apply_f_mem hT hw0 he hw (S := S)
    (hS.2 fun v => LinearMap.congr_fun (congrArg Subtype.val h) v) fun i u hu => hS.2 fun v => by
      have h1 := η.2.1 i (v ⊗ₜ u)
      rwa [tensorAction_tmul, map_add, hS.1 hu, zero_add] at h1
  exact hS.1 (htop ▸ Submodule.mem_top) v

end FurtherNotions.FusionRing

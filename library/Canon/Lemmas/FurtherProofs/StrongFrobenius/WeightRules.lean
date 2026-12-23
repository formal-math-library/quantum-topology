/-
Rules for the weights of a semisimple module category.
-/
import Canon.Lemmas.FurtherProofs.StrongFrobenius.BosonStep

/-!
# Rules for the weights of a semisimple module category

Let `M` be a semisimple module category with finitely many classes of simple objects over a fusion
category `C`.  The weight `moduleWeight k C m n`, the Frobenius–Perron dimension of the object of
morphisms from `m` to `n`, satisfies

* `moduleWeight_action`: the weight of `n` seen from `Q ⊙ m` is `FPdim Q` times that seen from `m`;
* `moduleWeight_comm`: the weight is symmetric;
* `moduleWeight_eq_sum`: the weight is additive;
* `moduleWeight_self_pos`: a non-zero object has a positive weight, seen from itself.
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Module TensorCat

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M]

/-- The weight of `n` seen from `Q ⊙ m` is the dimension of `Q` times the weight seen from `m`. -/
theorem moduleWeight_action (Q : C) (m n : M) :
    moduleWeight k C (Q ⊙ₗ m) n = FPdim Q * moduleWeight k C m n := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsC := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have h1 : ∀ i : SimpleClass C, finrank k (i.out ⊙ₗ Q ⊙ₗ m ⟶ n) =
      ∑ j : SimpleClass C, finrank k (i.out ⊗ Q ⟶ j.out) * finrank k (j.out ⊙ₗ m ⟶ n) :=
    fun i => by
    rw [← (Linear.homCongr k (αₗ i.out Q m) (Iso.refl n)).finrank_eq,
      finrank_hom_action_eq_sum k (i.out ⊗ Q) m n]
    exact Finset.sum_congr rfl fun j _ => by rw [finrank_hom_symm_of_split k hsC]
  simp only [moduleWeight, finsum_eq_sum_of_fintype, h1]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← sum_FPdim_mul_finrank_tensor_hom k Q j.out, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

variable [IsSemisimple M]

/-- The weight of `n` seen from `m` is the weight of `m` seen from `n`. -/
theorem moduleWeight_comm (m n : M) : moduleWeight k C m n = moduleWeight k C n m := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsM := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)
  rw [moduleWeight, moduleWeight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (Equiv.sum_comp (SimpleClass.dual_involutive k (C := C)).toPerm _).symm.trans
    (Finset.sum_congr rfl fun a _ => ?_)
  change FPdim (SimpleClass.dual k a).out *
    (finrank k ((SimpleClass.dual k a).out ⊙ₗ m ⟶ n) : ℝ) = _
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
  rw [FrobeniusPerron.FPdim_dual_out k a,
    ← finrank_hom_action_right k a.out (SimpleClass.dual k a).out m n,
    finrank_hom_symm_of_split k hsM]

/-- The weight of `n` seen from `m` is the sum of the weights seen from the simple constituents
of `m`. -/
theorem moduleWeight_eq_sum [Fintype (SimpleClass M)] (m n : M) :
    moduleWeight k C m n =
      ∑ j : SimpleClass M, (finrank k (m ⟶ j.out) : ℝ) * moduleWeight k C j.out n := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  simp only [moduleWeight, finsum_eq_sum_of_fintype, finrank_hom_action_eq_sum_right k _ m n]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

omit [IsAlgClosed k] [ActionLinear k C M] [IsSemisimple M] in
/-- A non-zero object has a positive weight, seen from itself. -/
theorem moduleWeight_self_pos {m : M} (hm : ¬ IsZero m) : 0 < moduleWeight k C m m := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hpos : ∀ a : SimpleClass C, 0 < FPdim a.out := fun a =>
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))
  rw [moduleWeight, finsum_eq_sum_of_fintype]
  refine Finset.sum_pos' (fun a _ => mul_nonneg (hpos a).le (Nat.cast_nonneg _))
    ⟨SimpleClass.unit k C, Finset.mem_univ _, mul_pos (hpos _) (Nat.cast_pos.2 ?_)⟩
  have hf := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  let f : (SimpleClass.unit k C).out ⊙ₗ m ≅ m := (actionRight C m).mapIso e ≪≫ λₗ m
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨f.hom, fun h0 => hm ?_⟩
  rw [IsZero.iff_id_eq_zero, ← f.inv_hom_id, h0, comp_zero]

end FurtherProofs.StrongFrobenius

/-
Vassiliev invariants of braids as linear maps on the group algebra of the pure braid group.
-/
import Canon.Lemmas.Braid.VassilievAugmentation
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.AugmentationPower

/-!
# Vassiliev invariants of braids and powers of the augmentation ideal

`Canon.IsVassilievMap k v` says that a linear map `v` on the group algebra of a group vanishes on
the power `k + 1` of the augmentation ideal.  The official `Braid.IsVassilievOn s k v` says that a
function `v` on the braids with permutation `s` extends by zero to the singular braids with more
than `k` double points.  For the linear extension of a function to the group algebra of the pure
braid group, over any commutative ring, the two conditions agree; the braids with a given
permutation are a coset of the pure braid group, which is translated to the pure braid group.

## Main results

* `Published3.Links.augmentationPower_eq`: the powers of the augmentation ideal are the same.
* `Published3.Links.isVassilievMap_iff_int`: the ring of coefficients does not matter.
* `Published3.Links.isVassilievOn_iff_isVassilievMap`: the two notions agree.
-/

open Braid MonoidAlgebra

noncomputable section

namespace Published3.Links

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The two recursions define the same powers of the augmentation ideal. -/
theorem augmentationPower_eq (n : ℕ) :
    Canon.augmentationPower R G n = GroupAlgebra.augPow R G n := by
  have hcomm : ∀ n : ℕ, Canon.augmentationIdeal R G * Canon.augmentationPower R G n =
      Canon.augmentationPower R G n * Canon.augmentationIdeal R G := by
    intro n
    induction n with
    | zero =>
      refine le_antisymm (Submodule.mul_le.2 fun x hx y _ => ?_)
        (Submodule.mul_le.2 fun x _ y hy => ?_)
      · rw [← one_mul (x * y)]
        exact Submodule.mul_mem_mul trivial (Canon.mul_augmentationIdeal_mem y hx).2
      · rw [← mul_one (x * y)]
        exact Submodule.mul_mem_mul (Canon.mul_augmentationIdeal_mem x hy).1 trivial
    | succ n ih => rw [Canon.augmentationPower, ← mul_assoc, ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [GroupAlgebra.augPow_succ, ← ih, Canon.augmentationPower, ← hcomm]; rfl

/-- The linear extensions of a function on a group to its group algebras over a ring and over the
integers agree on integral combinations. -/
theorem groupAlgebraExtend_mapRingHom (f : G → V) (x : MonoidAlgebra ℤ G) :
    Canon.groupAlgebraExtend (R := R) f (mapRingHom G (Int.castRingHom R) x) =
      Canon.groupAlgebraExtend (R := ℤ) f x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r => simp [Canon.groupAlgebraExtend_single, Int.cast_smul_eq_zsmul]

/-- The powers of the augmentation ideal over a ring are spanned by those over the integers. -/
theorem augmentationPower_le_span_int (n : ℕ) :
    Canon.augmentationPower R G n ≤ Submodule.span R
      (mapRingHom G (Int.castRingHom R) '' Canon.augmentationPower ℤ G n) := by
  have hI : Canon.augmentationIdeal R G ≤ Submodule.span R
      (mapRingHom G (Int.castRingHom R) '' Canon.augmentationIdeal ℤ G) := by
    rw [Canon.augmentationIdeal_eq_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨Canon.groupDelta g, Canon.groupDelta_mem g, by simp [Canon.groupDelta]⟩
  induction n with
  | zero =>
    intro x _
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | single g r =>
      rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨single g 1, trivial, by simp⟩)
  | succ n ih =>
    rw [Canon.augmentationPower]
    refine (mul_le_mul' ih hI).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * b, Submodule.mul_mem_mul ha hb, map_mul _ a b⟩

/-- Whether the linear extension of a function on a group vanishes on a power of the augmentation
ideal does not depend on the ring of coefficients. -/
theorem isVassilievMap_iff_int (k : ℕ) (f : G → V) :
    Canon.IsVassilievMap k (Canon.groupAlgebraExtend (R := R) f) ↔
      Canon.IsVassilievMap k (Canon.groupAlgebraExtend (R := ℤ) f) := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · rw [← groupAlgebraExtend_mapRingHom (R := R)]
    exact h _ (Canon.mapRingHom_mem_augmentationPower _ hx)
  · refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => ?_) (fun r a _ ha => ?_)
      (augmentationPower_le_span_int _ hx)
    · rintro _ ⟨y, hy, rfl⟩
      rw [groupAlgebraExtend_mapRingHom]
      exact h y hy
    · rw [map_add, ha, hb, add_zero]
    · rw [map_smul, ha, smul_zero]

/-- Let `b` be a braid on `n` strands.  A function `v` on the braids with the permutation of `b` is
a Vassiliev invariant of order at most `k`, in the official sense, exactly when the linear extension
of `p ↦ v (b p)` to the group algebra of the pure braid group, over any ring that acts on the
values, satisfies `Canon.IsVassilievMap k`. -/
theorem isVassilievOn_iff_isVassilievMap {n : ℕ} (b : BraidGroup n) (k : ℕ)
    (v : BraidGroup n → V) :
    IsVassilievOn (BraidGroup.toPerm n b) k v ↔ Canon.IsVassilievMap k
      (Canon.groupAlgebraExtend (R := R) fun p : PureBraidGroup n => v (b * p)) := by
  rw [isVassilievOn_toPerm_iff, isVassilievOn_one_iff_augPow, isVassilievMap_iff_int,
    Canon.IsVassilievMap, augmentationPower_eq]
  suffices h : ∀ y, GroupAlgebra.linExt (fun p => v (b * p))
      (GroupAlgebra.subgroupIncl ℤ (PureBraidGroup n) y) =
        Canon.groupAlgebraExtend (fun p : PureBraidGroup n => v (b * p)) y by simp only [h]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r => simp [Canon.groupAlgebraExtend_single]

end Published3.Links

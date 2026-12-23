/-
The differential of the cup product of group cochains.
-/
import Canon.FurtherTheory.GroupCup
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The differential of the cup product of group cochains

Mathlib's differential of the cup product `FurtherTheory.groupCup` of a `p`-cochain `u` and a
`q`-cochain `v` is `(-1) ^ q` times `d u ∪ v` plus `u ∪ d v`.

## Main statements

* `FurtherTheory.d_groupCup`: the differential of a cup product.
* `FurtherTheory.d_groupCup_eq_zero`: the cup product of two cocycles is a cocycle.
* `FurtherTheory.groupCup_d_right`, `FurtherTheory.groupCup_d_left`: the cup product of a cocycle
  and a coboundary is a coboundary.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

variable {k Γ : Type u} [CommRing k] [Group Γ] (A B : Rep.{u} k Γ) {p q : ℕ}

/-- The product of the entries of a tuple does not change when two neighbours are multiplied. -/
theorem prod_contractNth (j : Fin p) (g : Fin (p + 1) → Γ) :
    (List.ofFn (Fin.contractNth j.castSucc (· * ·) g)).prod = (List.ofFn g).prod := by
  have key (n : ℕ) (f : Fin n → Γ) : Fin.partialProd f (Fin.last n) = (List.ofFn f).prod := by
    rw [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp)]
  have h := congrFun (Fin.partialProd_contractNth g j.castSucc) (Fin.last p)
  have h1 : j.castSucc.succ.succAbove (Fin.last p) = Fin.last (p + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]), Fin.succ_last]
  rwa [Function.comp_apply, h1, key, key] at h

/-- The front face when two neighbours of the first `p + 1` entries are multiplied. -/
theorem contractNth_castAdd_front (i : Fin p) (x : Fin (p + q + 1) → Γ) :
    (fun s : Fin p => Fin.contractNth (Fin.castAdd (q + 1) i : Fin (p + (q + 1))) (· * ·) x
      (Fin.castAdd q s)) =
      Fin.contractNth i.castSucc (· * ·) fun s : Fin (p + 1) => x ⟨s, by omega⟩ := by
  funext s
  simp only [Fin.contractNth]
  rfl

/-- The back face when two neighbours of the first `p + 1` entries are multiplied. -/
theorem contractNth_castAdd_back (i : Fin p) (x : Fin (p + q + 1) → Γ) :
    (fun s : Fin q => Fin.contractNth (Fin.castAdd (q + 1) i : Fin (p + (q + 1))) (· * ·) x
      (Fin.natAdd p s)) =
      fun s : Fin q => x ⟨p + 1 + s, by omega⟩ := by
  funext s
  rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
  congr 1
  ext
  simp
  omega

/-- The front face when two neighbours of the last `q + 1` entries are multiplied. -/
theorem contractNth_natAdd_front (j : Fin (q + 1)) (x : Fin (p + q + 1) → Γ) :
    (fun s : Fin p => Fin.contractNth (Fin.natAdd p j : Fin (p + (q + 1))) (· * ·) x
      (Fin.castAdd q s)) =
      fun s : Fin p => x (Fin.castAdd (q + 1) s) := by
  funext s
  rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
  rfl

/-- The back face when two neighbours of the last `q + 1` entries are multiplied. -/
theorem contractNth_natAdd_back (j : Fin (q + 1)) (x : Fin (p + q + 1) → Γ) :
    (fun s : Fin q => Fin.contractNth (Fin.natAdd p j : Fin (p + (q + 1))) (· * ·) x
      (Fin.natAdd p s)) =
      Fin.contractNth j (· * ·) fun s : Fin (q + 1) => x (Fin.natAdd p s) := by
  funext s
  simp only [Fin.contractNth, Fin.val_natAdd, Nat.add_lt_add_iff_left, Nat.add_left_cancel_iff]
  rfl

/-- The differential of a cup product, in terms of Mathlib's differential. -/
theorem d_groupCup (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) (x : Fin (p + q + 1) → Γ) :
    inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v) x =
      (-1 : k) ^ q • groupCup A B (inhomogeneousCochains.d A p u) v
          (fun i : Fin (p + 1 + q) => x (i.cast (by omega))) +
        groupCup A B u (inhomogeneousCochains.d B q v) x := by
  let front (s : Fin p) : Γ := x (Fin.castAdd (q + 1) s)
  let front' (s : Fin (p + 1)) : Γ := x ⟨s, by omega⟩
  let back (s : Fin (q + 1)) : Γ := x (Fin.natAdd p s)
  let back' (s : Fin q) : Γ := x ⟨p + 1 + s, by omega⟩
  have h1 : (List.ofFn front').prod = x 0 * (List.ofFn fun s : Fin p => front' s.succ).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    rfl
  have h2 : (List.ofFn front').prod = (List.ofFn front).prod * back 0 := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rfl
  have h3 : Fin.contractNth (Fin.last p) (· * ·) front' = front := by
    funext s
    rw [Fin.contractNth_apply_of_lt _ _ _ _ s.2]
    rfl
  have h4 : (fun s : Fin q => back s.succ) = back' := by
    funext s
    exact congrArg x (Fin.ext (by simp; omega))
  have h5 : (fun s : Fin q => x (Fin.natAdd p s).succ) = back' := by
    funext s
    exact congrArg x (Fin.ext (by simp; omega))
  have hsum (f : Fin (p + q + 1) → A ⊗[k] B) :
      ∑ j, f j = ∑ i : Fin p, f (Fin.castAdd (q + 1) i) +
        ∑ j : Fin (q + 1), f (Fin.natAdd p j : Fin (p + (q + 1))) :=
    Fin.sum_univ_add (a := p) (b := q + 1) f
  have e0 : (A ⊗ B).ρ (x 0) (groupCup A B u v fun s => x s.succ) =
      (-1 : k) ^ (p * q) • A.ρ (x 0) (u fun s => front' s.succ) ⊗ₜ[k]
        B.ρ (List.ofFn front').prod (v back') := by
    rw [groupCup, map_smul, h5, h1, map_mul]
    rfl
  have e1 (i : Fin p) : groupCup A B u v
        (Fin.contractNth (Fin.castAdd (q + 1) i : Fin (p + (q + 1))) (· * ·) x) =
      (-1 : k) ^ (p * q) • u (Fin.contractNth i.castSucc (· * ·) front') ⊗ₜ[k]
        B.ρ (List.ofFn front').prod (v back') := by
    rw [groupCup, contractNth_castAdd_front, contractNth_castAdd_back, prod_contractNth]
  have e2 (j : Fin (q + 1)) : groupCup A B u v
        (Fin.contractNth (Fin.natAdd p j : Fin (p + (q + 1))) (· * ·) x) =
      (-1 : k) ^ (p * q) • u front ⊗ₜ[k]
        B.ρ (List.ofFn front).prod (v (Fin.contractNth j (· * ·) back)) := by
    rw [groupCup, contractNth_natAdd_front, contractNth_natAdd_back]
  have r1 : groupCup A B (inhomogeneousCochains.d A p u) v
      (fun i : Fin (p + 1 + q) => x (i.cast (by omega))) =
      (-1 : k) ^ ((p + 1) * q) • inhomogeneousCochains.d A p u front' ⊗ₜ[k]
        B.ρ (List.ofFn front').prod (v back') := rfl
  have r2 : groupCup A B u (inhomogeneousCochains.d B q v) x =
      (-1 : k) ^ (p * (q + 1)) • u front ⊗ₜ[k]
        B.ρ (List.ofFn front).prod (inhomogeneousCochains.d B q v back) := rfl
  rw [inhomogeneousCochains.d_hom_apply, hsum, e0, r1, r2]
  simp only [e1, e2, inhomogeneousCochains.d_hom_apply]
  have s1 : (-1 : k) ^ q * (-1) ^ ((p + 1) * q) = (-1) ^ (p * q) := by
    rw [add_mul, one_mul, pow_add, mul_left_comm, ← pow_add, Even.neg_one_pow ⟨q, rfl⟩, mul_one]
  have s2 : (-1 : k) ^ (p * (q + 1)) = (-1) ^ (p * q) * (-1) ^ p := by
    rw [mul_add, mul_one, pow_add]
  have t1 : (∑ i : Fin p, (-1 : k) ^ ((Fin.castAdd (q + 1) i : ℕ) + 1) • (-1 : k) ^ (p * q) •
        u (Fin.contractNth i.castSucc (· * ·) front') ⊗ₜ[k] B.ρ (List.ofFn front').prod (v back')) =
      (-1 : k) ^ (p * q) • (∑ i : Fin p, (-1 : k) ^ ((i : ℕ) + 1) •
        u (Fin.contractNth i.castSucc (· * ·) front')) ⊗ₜ[k]
          B.ρ (List.ofFn front').prod (v back') := by
    rw [TensorProduct.sum_tmul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_comm, TensorProduct.smul_tmul', Fin.val_castAdd]
  have t2 : (∑ j : Fin (q + 1), (-1 : k) ^ ((Fin.natAdd p j : ℕ) + 1) • (-1 : k) ^ (p * q) •
        u front ⊗ₜ[k] B.ρ (List.ofFn front).prod (v (Fin.contractNth j (· * ·) back))) =
      ((-1 : k) ^ (p * q) * (-1) ^ p) • u front ⊗ₜ[k] B.ρ (List.ofFn front).prod
        (∑ j : Fin (q + 1), (-1 : k) ^ ((j : ℕ) + 1) • v (Fin.contractNth j (· * ·) back)) := by
    rw [map_sum, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, TensorProduct.tmul_smul, smul_smul, smul_smul, Fin.val_natAdd]
    congr 1
    ring
  have w : B.ρ (List.ofFn front).prod (B.ρ (back 0) (v fun s => back s.succ)) =
      B.ρ (List.ofFn front').prod (v back') := by
    rw [h2, map_mul, h4]
    rfl
  have t3 : (∑ j : Fin (p + 1), (-1 : k) ^ ((j : ℕ) + 1) •
        u (Fin.contractNth j (· * ·) front')) =
      (∑ i : Fin p, (-1 : k) ^ ((i : ℕ) + 1) •
        u (Fin.contractNth i.castSucc (· * ·) front')) + (-1 : k) ^ (p + 1) • u front := by
    rw [Fin.sum_univ_castSucc, h3]
    rfl
  rw [smul_smul, s1, s2, t1, t2, t3, map_add, w, show front' 0 = x 0 from rfl,
    TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul']
  module

/-- The cup product of two cocycles is a cocycle. -/
theorem d_groupCup_eq_zero (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (hu : inhomogeneousCochains.d A p u = 0) (hv : inhomogeneousCochains.d B q v = 0) :
    inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v) = 0 := by
  have hu' (s) : inhomogeneousCochains.d A p u s = 0 := congrFun hu s
  have hv' (t) : inhomogeneousCochains.d B q v t = 0 := congrFun hv t
  funext x
  rw [d_groupCup]
  simp only [groupCup, hu', hv', map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    smul_zero, add_zero]
  rfl

/-- The cup product of a cocycle and a coboundary is a coboundary. -/
theorem groupCup_d_right (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (hu : inhomogeneousCochains.d A p u = 0) :
    groupCup A B u (inhomogeneousCochains.d B q v) =
      inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v) := by
  have hu' (s) : inhomogeneousCochains.d A p u s = 0 := congrFun hu s
  funext x
  rw [d_groupCup]
  simp only [groupCup, hu', TensorProduct.zero_tmul, smul_zero, zero_add]

/-- The cup product of a coboundary and a cocycle is a coboundary. -/
theorem groupCup_d_left (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (hv : inhomogeneousCochains.d B q v = 0) (x : Fin (p + 1 + q) → Γ) :
    groupCup A B (inhomogeneousCochains.d A p u) v x =
      (-1 : k) ^ q • inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v)
        fun i => x (i.cast (by omega)) := by
  have hv' (t) : inhomogeneousCochains.d B q v t = 0 := congrFun hv t
  rw [d_groupCup, smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨q, rfl⟩]
  simp only [groupCup, hv', map_zero, TensorProduct.tmul_zero, smul_zero, add_zero, one_smul]
  rfl

end FurtherTheory

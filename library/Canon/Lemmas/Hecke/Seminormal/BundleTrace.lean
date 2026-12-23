/-
Traces of powers of the cyclic crossing of bundles on products of idempotents.
-/
import Canon.Lemmas.Hecke.Seminormal.Bundles
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Collapsing the bundles under a trace

The `n`-th power `U` of the cyclic crossing of `k + 1` bundles carries the bundle `i` to the
bundle `i + n`.  For `n` prime to `k + 1`, a trace of `U` times the product of the copies of an
idempotent on all bundles is the trace of `U` times the idempotent on one bundle: each copy is
carried around into the next one of its orbit and absorbed.

* `HeckeAlgebraB.apply_mul_bundleProd_eq_of_shift`: this identity, for any element that shifts
  the bundles.
* `HeckeAlgebraB.apply_mul_slot_mul_comm_of_shift`: such an element times an element on one bundle
  gives a trace on the algebra of one bundle.
* `HeckeAlgebraB.apply_braidHom_zpow_mul_bundleProd_eq`: the identity for the cyclic crossing.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] {a b : R} {l : ℕ}

/-- The product over bundles as the product of a list. -/
theorem bundleProd_eq_list_prod (N p : ℕ) (e : HeckeAlgebraB R a b l) (k : ℕ) :
    bundleProd a b N e p k =
      ((List.range k).map fun j => slot a b N (p + j * l) e).prod := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bundleProd_succ, ih, List.range_succ, List.map_append, List.prod_append]
    simp

/-- If `U` carries the member `i` of a commuting family of idempotents to the member `i + d`, then
a trace of `U` times the product of the members `0, d, …, r d` is the trace of `U` times the
member `0`. -/
theorem apply_mul_list_prod_eq_of_shift {A S G : Type*} [Monoid A] [AddCommMonoid G]
    (τ : A → S) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (U : A) (s : G → A) (d : G)
    (hidem : ∀ i, IsIdempotentElem (s i)) (hcomm : ∀ i j, Commute (s i) (s j))
    (hshift : ∀ i, U * s i = s (i + d) * U) (r : ℕ) :
    τ (U * ((List.range (r + 1)).map fun j => s (j • d)).prod) = τ (U * s 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    set Q := ((List.range (r + 1)).map fun j => s (j • d)).prod with hQ
    have hab : s (r • d) * Q = Q := by
      have hc : Commute (s (r • d)) Q := Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact hcomm _ _
      rw [hc.eq, hQ, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_assoc, (hidem _).eq]
    rw [List.range_succ, List.map_append, List.prod_append, ← hQ, List.map_singleton,
      List.prod_singleton, ← mul_assoc, hτ, succ_nsmul, ← mul_assoc, ← hshift, mul_assoc, hab, ih]

/-- Elements on two different bundles commute. -/
theorem commute_slot_val {N k : ℕ} {i j : ZMod (k + 1)} (h : i ≠ j) (x y : HeckeAlgebraB R a b l) :
    Commute (slot a b N (i.val * l) x) (slot a b N (j.val * l) y) := by
  rcases Nat.lt_or_gt_of_ne fun h' => h (ZMod.val_injective _ h') with h | h
  · refine commute_slot a b ?_ x y
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right l h
  · refine (commute_slot a b ?_ y x).symm
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right l h

/-- **The bundles collapse under a trace.**  If `U` carries the bundle `i` to the bundle `i + d`,
with `d` a unit modulo `k + 1`, a trace of `U` times the product of the copies of an idempotent on
all bundles is the trace of `U` times the idempotent on the first one. -/
theorem apply_mul_bundleProd_eq_of_shift {S : Type*} {N k : ℕ} (τ : HeckeAlgebraB R a b N → S)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (U : HeckeAlgebraB R a b N) {d c : ZMod (k + 1)}
    (hdc : d * c = 1)
    (hshift : ∀ (i : ZMod (k + 1)) (y : HeckeAlgebraB R a b l),
      U * slot a b N (i.val * l) y = slot a b N ((i + d).val * l) y * U)
    {e : HeckeAlgebraB R a b l} (he : IsIdempotentElem e) :
    τ (U * bundleProd a b N e 0 (k + 1)) = τ (U * slot a b N 0 e) := by
  set s : ZMod (k + 1) → HeckeAlgebraB R a b N := fun i => slot a b N (i.val * l) e with hs
  have hidem : ∀ i, IsIdempotentElem (s i) := fun i => isIdempotentElem_slot a b N _ he
  have hcomm : ∀ i j, Commute (s i) (s j) := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · exact Commute.refl _
    · exact commute_slot_val h e e
  have hperm : List.Perm ((List.range (k + 1)).map fun j => s (j • d))
      ((List.range (k + 1)).map fun j => slot a b N (0 + j * l) e) := by
    have h1 : ((List.range (k + 1)).map fun j : ℕ => slot a b N (0 + j * l) e) =
        ((List.range (k + 1)).map fun j : ℕ => (j : ZMod (k + 1))).map s := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      simp [hs, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 hj)]
    have h2 : ((List.range (k + 1)).map fun j : ℕ => s (j • d)) =
        ((List.range (k + 1)).map fun j : ℕ => j • d).map s := by
      rw [List.map_map]
      rfl
    rw [h1, h2]
    refine List.Perm.map s ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun i => ?_)
    · refine (List.nodup_range).map_on fun u hu v hv huv => ?_
      have huv' := congrArg (· * c) huv
      simp only [nsmul_eq_mul, mul_assoc, hdc, mul_one] at huv'
      have := congrArg ZMod.val huv'
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 hu),
        Nat.mod_eq_of_lt (List.mem_range.1 hv)] at this
    · refine (List.nodup_range).map_on fun u hu v hv huv => ?_
      have := congrArg ZMod.val huv
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 hu),
        Nat.mod_eq_of_lt (List.mem_range.1 hv)] at this
    · constructor
      · intro _
        exact List.mem_map.2 ⟨i.val, List.mem_range.2 (ZMod.val_lt i), ZMod.natCast_zmod_val i⟩
      · intro _
        refine List.mem_map.2 ⟨(i * c).val, List.mem_range.2 (ZMod.val_lt _), ?_⟩
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, mul_comm c, hdc, mul_one]
  rw [bundleProd_eq_list_prod, ← hperm.prod_eq' (List.pairwise_map.2
      (List.pairwise_iff_getElem.2 fun _ _ _ _ _ => hcomm _ _)),
    apply_mul_list_prod_eq_of_shift τ hτ U s d hidem hcomm (fun i => hshift i e) k]
  simp [hs]

/-- **A trace on one bundle.**  If `U` carries the bundle `i` to the bundle `i + d`, with `d` a
unit modulo `k + 1`, then a trace of `U` times an element on the first bundle is a trace in this
element. -/
theorem apply_mul_slot_mul_comm_of_shift {S : Type*} {N k : ℕ} (hl : l ≤ N)
    (τ : HeckeAlgebraB R a b N → S) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (U : HeckeAlgebraB R a b N) {d c : ZMod (k + 1)} (hdc : d * c = 1)
    (hshift : ∀ (i : ZMod (k + 1)) (y : HeckeAlgebraB R a b l),
      U * slot a b N (i.val * l) y = slot a b N ((i + d).val * l) y * U)
    (y z : HeckeAlgebraB R a b l) :
    τ (U * slot a b N 0 (y * z)) = τ (U * slot a b N 0 (z * y)) := by
  have h0 : 0 + l ≤ N := by omega
  have hmul : ∀ x w : HeckeAlgebraB R a b l,
      slot a b N 0 (x * w) = slot a b N 0 x * slot a b N 0 w := fun x w => by
    rw [slot_of_le a b h0, slot_of_le a b h0, slot_of_le a b h0, map_mul, map_mul]
  set g : ZMod (k + 1) → S := fun i => τ (slot a b N (i.val * l) z * U * slot a b N 0 y) with hg
  have hz : slot a b N ((0 : ZMod (k + 1)).val * l) z = slot a b N 0 z := by
    rw [ZMod.val_zero, Nat.zero_mul]
  have hstep : ∀ i, i ≠ d → g i = g (i - d) := by
    intro i hi
    have h1 := hshift (i - d) z
    rw [sub_add_cancel] at h1
    have hne : i - d ≠ 0 := sub_ne_zero.2 hi
    have hc := commute_slot_val (N := N) (a := a) (b := b) hne z y
    rw [ZMod.val_zero, Nat.zero_mul] at hc
    simp only [hg]
    rw [← h1, mul_assoc, hc.eq, ← mul_assoc, hτ, mul_assoc]
  have hzero : g 0 = τ (U * slot a b N 0 (y * z)) := by
    simp only [hg]
    rw [hz, mul_assoc, hτ, mul_assoc, hmul]
  have hlast : g d = τ (U * slot a b N 0 (z * y)) := by
    have h1 := hshift 0 z
    rw [zero_add, hz] at h1
    simp only [hg]
    rw [← h1, mul_assoc, hmul]
  have hchain : ∀ j : ℕ, j < k + 1 → g (-(j • d)) = g 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih (by omega), hstep (-(j • d)) fun h => ?_]
      · rw [succ_nsmul, neg_add, sub_eq_add_neg]
      · have h1 : ((j + 1 : ℕ) : ZMod (k + 1)) * (d * c) = 0 := by
          rw [← mul_assoc, ← nsmul_eq_mul, succ_nsmul, neg_eq_iff_add_eq_zero.1 h, zero_mul]
        rw [hdc, mul_one, ZMod.natCast_eq_zero_iff] at h1
        exact absurd (Nat.le_of_dvd (Nat.succ_pos j) h1) (by omega)
  have hk : -(k • d) = d := by
    rw [neg_eq_iff_add_eq_zero, ← succ_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [← hzero, ← hlast, ← hchain k (Nat.lt_succ_self k), hk]

section Braid

variable [Invertible b]

open Braid

/-- A braid that carries every bundle to the next has powers that carry them so many places
further. -/
theorem braidHom_zpow_mul_slot_of_shift {N k : ℕ} (β : BraidGroup N)
    (hβ : ∀ (i : ZMod (k + 1)) (y : HeckeAlgebraB R a b l),
      braidHom a b N β * slot a b N (i.val * l) y =
        slot a b N ((i + 1).val * l) y * braidHom a b N β)
    (z : ℤ) (i : ZMod (k + 1)) (y : HeckeAlgebraB R a b l) :
    braidHom a b N (β ^ z) * slot a b N (i.val * l) y =
      slot a b N ((i + (z : ZMod (k + 1))).val * l) y * braidHom a b N (β ^ z) := by
  induction z using Int.induction_on generalizing i with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, map_mul, mul_assoc, hβ, ← mul_assoc, ih, mul_assoc]
    congr 4
    push_cast
    ring
  | pred j ih =>
    have hinv : braidHom a b N β⁻¹ * slot a b N (i.val * l) y =
        slot a b N ((i - 1).val * l) y * braidHom a b N β⁻¹ := by
      have h := congrArg (fun x => braidHom a b N β⁻¹ * x * braidHom a b N β⁻¹) (hβ (i - 1) y)
      simp only [sub_add_cancel] at h
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h
      simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h
      exact h.symm
    rw [zpow_sub_one, map_mul, mul_assoc, hinv, ← mul_assoc, ih, mul_assoc]
    congr 4
    push_cast
    ring

/-- The cyclic crossing carries every bundle to the next. -/
theorem braidHom_blockProd_mul_slot_val {N k : ℕ} (hN : N = (k + 1) * l) (i : ZMod (k + 1))
    (y : HeckeAlgebraB R a b l) :
    braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l) *
        slot a b N (i.val * l) y =
      slot a b N ((i + 1).val * l) y *
        braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l) := by
  have hkl : k * l + l ≤ N := by rw [hN, Nat.succ_mul]
  have h2 : i + 1 = ((i.val + 1 : ℕ) : ZMod (k + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rcases Nat.lt_or_ge i.val k with hi | hi
  · have h1 : i.val * l + l ≤ k * l := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right l hi
    rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.succ_mul,
      braidHom_blockProd_mul_slot a b hkl h1]
  · have hk : i.val = k := le_antisymm (Nat.lt_succ_iff.1 (ZMod.val_lt i)) hi
    rw [h2, hk, ZMod.natCast_self, ZMod.val_zero, Nat.zero_mul,
      braidHom_blockProd_mul_slot_last a b hkl]

/-- A unit modulo `k + 1` from coprimality. -/
theorem exists_mul_intCast_eq_one {k : ℕ} {n : ℤ} (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    ∃ c : ZMod (k + 1), (n : ZMod (k + 1)) * c = 1 := by
  obtain ⟨x, y, hxy⟩ := hn
  exact ⟨y, by simpa [mul_comm] using congrArg (fun z : ℤ => (z : ZMod (k + 1))) hxy⟩

/-- **The cyclic crossing collapses the bundles under a trace.**  For `n` prime to `k + 1` and a
trace `τ`, the value at the `n`-th power of the cyclic crossing of `k + 1` bundles times the
product of the copies of an idempotent on all of them is the value at this power times the
idempotent on the first bundle. -/
theorem apply_braidHom_zpow_mul_bundleProd_eq {S : Type*} {N k : ℕ} (hN : N = (k + 1) * l)
    (τ : HeckeAlgebraB R a b N → S) (hτ : ∀ x y, τ (x * y) = τ (y * x)) {e : HeckeAlgebraB R a b l}
    (he : IsIdempotentElem e) (n : ℤ) (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    τ (braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l ^ n) *
        bundleProd a b N e 0 (k + 1)) =
      τ (braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l ^ n) *
        slot a b N 0 e) := by
  obtain ⟨c, hc⟩ := exists_mul_intCast_eq_one hn
  exact apply_mul_bundleProd_eq_of_shift τ hτ _ hc
    (braidHom_zpow_mul_slot_of_shift _ (braidHom_blockProd_mul_slot_val hN) n) he

end Braid

end HeckeAlgebraB

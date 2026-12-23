/-
Power classes in groups with an infinite cyclic normal subgroup.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Mathlib.GroupTheory.Transfer

/-!
# Power classes over a surface group

Let every element of a torsion free group conjugate `t` to `t` or to its inverse, and let a normal
subgroup of finite index commute with `t` and become, modulo `t`, like the group of a surface:
elements commute when powers do, and what conjugates powers of `u` to each other has a common power
with `u`.  Then all squares commute in the stabiliser of a power class that is not the class of `t`
or of the identity.  So the class of `t` is the only possible fibre class.  The fundamental group of
a closed Seifert fibred manifold with its fibre `t` is such a group.

## Main results

* `UniversalPairing.commute_of_finiteIndex_center`: centres of finite index.
* `UniversalPairing.commute_sq_of_mem_stabilizer`: squares in the stabiliser of a class.
-/

open MulAction Subgroup
open scoped commutatorElement

namespace UniversalPairing

variable {G H : Type*} [Group G] [Group H]

/-- The square of an element that conjugates `t` to `t` or to its inverse commutes with `t`. -/
theorem commute_sq_of_conj {a t : G} (h : a * t * a⁻¹ = t ∨ a * t * a⁻¹ = t⁻¹) :
    Commute (a * a) t := by
  refine mul_inv_eq_iff_eq_mul.1 ?_
  rw [mul_inv_rev, ← mul_assoc, mul_assoc a a t, mul_assoc a (a * t)]
  rcases h with h | h
  · rw [h, h]
  · rw [h, ← conj_inv, h, inv_inv]

/-- A torsion free group whose centre has finite index is commutative. -/
theorem commute_of_finiteIndex_center [(center G).FiniteIndex]
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) (a b : G) : Commute a b := by
  have h : ⁅a, b⁆ = 1 := htf _ <| isOfFinOrder_iff_pow_eq_one.2
    ⟨(center G).index, Nat.pos_of_ne_zero FiniteIndex.index_ne_zero, by
      rw [← MonoidHom.transferCenterPow_apply, map_commutatorElement,
        commutatorElement_eq_one_iff_commute.2 (Subtype.ext (mem_center_iff.1 (Subtype.prop _) _)),
        OneMemClass.coe_one]⟩
  exact commutatorElement_eq_one_iff_commute.1 h

/-- In a torsion free group commuting elements with the same power are equal. -/
theorem eq_of_zpow_eq (htf : ∀ g : G, IsOfFinOrder g → g = 1) {a b : G} (hab : Commute a b)
    {i : ℤ} (hi : i ≠ 0) (h : a ^ i = b ^ i) : a = b := by
  refine mul_inv_eq_one.1 (htf _ (isOfFinOrder_iff_zpow_eq_one.2 ⟨i, hi, ?_⟩))
  rw [hab.inv_right.mul_zpow, h, inv_zpow, mul_inv_cancel]

/-- In a torsion free group an element `x` commutes with `y` when a power of `x` does and the
commutator of `x` and `y` commutes with `x`. -/
theorem commute_of_commute_zpow (htf : ∀ g : G, IsOfFinOrder g → g = 1) {x y : G} {i : ℤ}
    (hi : i ≠ 0) (h : Commute (x ^ i) y) (hc : Commute (y * x * y⁻¹) x) : Commute x y := by
  have h1 : y * x * y⁻¹ = x := eq_of_zpow_eq htf hc hi (by
    rw [conj_zpow, ← h.eq, mul_inv_cancel_right])
  exact (mul_inv_eq_iff_eq_mul.1 h1).symm

/-- **Squares in the stabiliser of a power class commute** when the class is not that of `1` or `t`,
and a normal subgroup of finite index is, modulo `t`, like the group of a surface. -/
theorem commute_sq_of_mem_stabilizer (htf : ∀ g : G, IsOfFinOrder g → g = 1) {N : Subgroup G}
    [N.Normal] [N.FiniteIndex] (p : N →* H) {t : G} (hker : ∀ x : N, p x = 1 → (x : G) ∈ zpowers t)
    (hcent : ∀ x ∈ N, Commute x t) (hnorm : ∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹)
    (hH : ∀ x u : H, u ≠ 1 → ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → x * u ^ m * x⁻¹ = u ^ n →
      ∃ i : ℤ, i ≠ 0 ∧ ∃ j : ℤ, x ^ i = u ^ j)
    (hH' : ∀ (x y : H) (i : ℤ), i ≠ 0 → Commute (x ^ i) y → Commute x y)
    {c : PowerClass G} (hc1 : c ≠ .mk 1) (hct : c ≠ .mk t) {a b : G} (ha : a ∈ stabilizer G c)
    (hb : b ∈ stabilizer G c) : Commute (a * a) (b * b) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ N, .mk u = c := by
    obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
    exact ⟨h ^ N.index, N.pow_index_mem h, by
      simpa using PowerClass.mk_zpow h (Int.natCast_ne_zero.2 (FiniteIndex.index_ne_zero (H := N)))⟩
  -- no power of `u` is a power of `t`
  have hut : ∀ {m l : ℤ}, u ^ m = t ^ l → m = 0 := fun {m l} e => by
    by_contra hm
    rcases eq_or_ne l 0 with rfl | hl
    · exact hc1 (PowerClass.mk_eq_mk_one.2 ⟨m, hm, by rw [e, zpow_zero]⟩)
    · exact hct (PowerClass.mk_eq_mk.2 ⟨m, l, hm, hl, e⟩)
  have hpu : p ⟨u, hu⟩ ≠ 1 := fun e => by
    obtain ⟨l, hl⟩ := hker _ e
    exact one_ne_zero (hut (m := 1) (l := l) (by rw [zpow_one]; exact hl.symm))
  have htu := (hcent u hu).symm
  -- commuting in `N` can be seen modulo `t` and on powers
  have key : ∀ x y : N, Commute (p x) (p y) → ∀ i : ℤ, i ≠ 0 → Commute ((x : G) ^ i) y →
      Commute (x : G) y := fun x y hxy i hi h => by
    refine commute_of_commute_zpow htf hi h ?_
    obtain ⟨l, hl⟩ := hker (y * x * y⁻¹ * x⁻¹) (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hxy.symm.eq, mul_inv_cancel_right,
        mul_inv_cancel])
    have e : (y : G) * x * (y : G)⁻¹ = t ^ l * x := by
      rw [← mul_inv_eq_iff_eq_mul]
      exact hl.symm
    rw [e]
    exact ((hcent x x.2).symm.zpow_left l).mul_left (Commute.refl _)
  -- the elements of `N` that fix the class commute
  have hN : ∀ x : N, (x : G) ∈ stabilizer G (PowerClass.mk u) → ∃ i : ℤ, i ≠ 0 ∧ ∃ j k : ℤ,
      p x ^ i = p ⟨u, hu⟩ ^ j ∧ (x : G) ^ i = t ^ k * u ^ j := fun x hx => by
    obtain ⟨m, n, hm, hn, e⟩ := PowerClass.mem_stabilizer_mk.1 hx
    obtain ⟨i, hi, j, hij⟩ := hH (p x) (p ⟨u, hu⟩) hpu m n hm hn (by
      rw [← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← map_zpow]
      exact congrArg p (Subtype.ext e))
    obtain ⟨k, hk⟩ := hker (x ^ i * (⟨u, hu⟩ ^ j)⁻¹) (by
      rw [map_mul, map_inv, map_zpow, map_zpow, hij, mul_inv_cancel])
    exact ⟨i, hi, j, k, hij, mul_inv_eq_iff_eq_mul.1 hk.symm⟩
  have hNu : ∀ x : N, (x : G) ∈ stabilizer G (PowerClass.mk u) → Commute (p x) (p ⟨u, hu⟩) ∧
      Commute (x : G) u := fun x hx => by
    obtain ⟨i, hi, j, k, h1, h2⟩ := hN x hx
    have h3 : Commute (p x) (p ⟨u, hu⟩) := hH' _ _ i hi (by
      rw [h1]
      exact (Commute.refl _).zpow_left j)
    refine ⟨h3, key x ⟨u, hu⟩ h3 i hi ?_⟩
    rw [h2]
    exact (htu.zpow_left k).mul_left ((Commute.refl u).zpow_left j)
  have hcomm : ∀ x y : N, (x : G) ∈ stabilizer G (PowerClass.mk u) →
      (y : G) ∈ stabilizer G (PowerClass.mk u) → Commute (x : G) y := fun x y hx hy => by
    obtain ⟨i, hi, j, k, h1, h2⟩ := hN x hx
    obtain ⟨h3, h4⟩ := hNu y hy
    refine key x y (hH' _ _ i hi ?_) i hi ?_
    · rw [h1]
      exact h3.symm.zpow_left j
    · rw [h2]
      exact ((hcent y y.2).symm.zpow_left k).mul_left (h4.symm.zpow_left j)
  -- squares commute with them
  have hsq : ∀ a ∈ stabilizer G (PowerClass.mk u), ∀ x : N,
      (x : G) ∈ stabilizer G (PowerClass.mk u) → Commute (a * a) x := fun a ha x hx => by
    obtain ⟨m, n, hm, hn, e⟩ := PowerClass.mem_stabilizer_mk.1 ha
    have hpow : ∀ k : ℕ, a ^ k * u ^ (m ^ k) * (a ^ k)⁻¹ = u ^ (n ^ k) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have e1 : a ^ (k + 1) * u ^ (m ^ (k + 1)) * (a ^ (k + 1))⁻¹ =
            a * (a ^ k * u ^ (m ^ k) * (a ^ k)⁻¹) ^ m * a⁻¹ := by
          rw [conj_zpow, ← zpow_mul, ← pow_succ, pow_succ' a, mul_inv_rev]
          simp only [mul_assoc]
        rw [e1, ih, ← zpow_mul, mul_comm, zpow_mul, ← conj_zpow, e, ← zpow_mul, pow_succ']
    have hmn : m * m = n * n := by
      have h1 := hpow N.index
      rw [(((hNu ⟨a ^ N.index, N.pow_index_mem a⟩ (pow_mem ha _)).2).zpow_right _).eq,
        mul_inv_cancel_right] at h1
      have h2 : m ^ N.index = n ^ N.index := sub_eq_zero.1 (hut (l := 0) (by
        rw [zpow_sub, h1, mul_inv_cancel, zpow_zero]))
      refine mul_self_eq_mul_self_iff.2 (Int.natAbs_eq_natAbs_iff.1
        (Nat.pow_left_injective (FiniteIndex.index_ne_zero (H := N)) ?_))
      simpa only [Int.natAbs_pow] using congrArg Int.natAbs h2
    have hau : Commute (a * a) (u ^ (m * m)) := by
      have h1 := hpow 2
      rw [pow_two, pow_two, pow_two, ← hmn] at h1
      exact mul_inv_eq_iff_eq_mul.1 h1
    obtain ⟨i, hi, j, k, -, h2⟩ := hN x hx
    refine (commute_of_commute_zpow htf (mul_ne_zero hi (mul_ne_zero hm hm)) ?_ ?_).symm
    · rw [zpow_mul, h2, ((htu.zpow_left k).zpow_right j).mul_zpow, ← zpow_mul u, mul_comm j,
        zpow_mul u]
      exact (((commute_sq_of_conj (hnorm a)).symm.zpow_left k).zpow_left _).mul_left
        (hau.symm.zpow_left j)
    · exact hcomm ⟨a * a * x * (a * a)⁻¹, Normal.conj_mem inferInstance _ x.2 _⟩ x
        (mul_mem (mul_mem (mul_mem ha ha) hx) (inv_mem (mul_mem ha ha))) hx
  let L : Subgroup G := stabilizer G (PowerClass.mk u) ⊓
    centralizer (N ⊓ stabilizer G (PowerClass.mk u) : Subgroup G)
  have hL : ∀ {a : G}, a ∈ stabilizer G (PowerClass.mk u) → a * a ∈ L := fun {a} ha =>
    ⟨mul_mem ha ha, mem_centralizer_iff.2 fun x hx => (hsq a ha ⟨x, hx.1⟩ hx.2).symm⟩
  have : (center L).FiniteIndex := finiteIndex_of_le (H := N.subgroupOf L) fun x hx =>
    mem_center_iff.2 fun y => Subtype.ext (mem_centralizer_iff.1 y.2.2 x ⟨hx, x.2.1⟩).symm
  exact congrArg Subtype.val (commute_of_finiteIndex_center (G := L)
    (fun g hg => Subtype.ext (htf g (Submonoid.isOfFinOrder_coe.2 hg))) ⟨_, hL ha⟩ ⟨_, hL hb⟩).eq

end UniversalPairing

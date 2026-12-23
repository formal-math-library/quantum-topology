/-
The algebra of reflections of braidings.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reflections of braidings

The values of the bicharacter, the length of a string, and the braiding reflected at an index.

## Main results

* `GarsideBaxter.FiniteGeneration.Pointed.stringLength_spec`: the defining property of a string.
* `GarsideBaxter.FiniteGeneration.Pointed.edge_eq_zpow`: short strings give edges of Cartan type.
* `GarsideBaxter.FiniteGeneration.Pointed.stringLength_reflect`, `reflect_reflect`: the reflection
  keeps the strings along its index and is an involution.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k]

/-! ### Roots of unity -/

/-- The entries of a large braiding are not zero. -/
theorem IsLargeBraiding.ne_zero {q : ι → ι → k} (hq : IsLargeBraiding q) (a b : ι) :
    q a b ≠ 0 := by
  obtain ⟨e, he, -, hqe⟩ := hq
  intro h
  have := hqe a b
  rw [h, zero_pow he.ne'] at this
  exact zero_ne_one this

/-- The order of a diagonal entry other than one of a large braiding is at least eleven. -/
theorem IsLargeBraiding.orderOf_diag {q : ι → ι → k} (hq : IsLargeBraiding q) {i : ι}
    (h1 : q i i ≠ 1) :
    11 ≤ orderOf (q i i) ∧ ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ orderOf (q i i) := by
  obtain ⟨e, he, hp, hqe⟩ := hq
  have hdvd : orderOf (q i i) ∣ e := orderOf_dvd_of_pow_eq_one (hqe i i)
  refine ⟨?_, fun p hpp hlt h => hp p hpp hlt (h.trans hdvd)⟩
  have hne : orderOf (q i i) ≠ 1 := fun h => h1 (orderOf_eq_one_iff.1 h)
  by_contra hlt
  exact hp _ (Nat.minFac_prime hne)
    ((Nat.minFac_le (Nat.pos_of_dvd_of_pos hdvd he)).trans_lt (not_le.1 hlt))
    ((Nat.minFac_dvd _).trans hdvd)

/-- A geometric sum at a scalar other than one vanishes exactly when the order divides its
length. -/
theorem geom_sum_eq_zero_iff_orderOf_dvd {a : k} (ha : a ≠ 1) {n : ℕ} :
    ∑ r ∈ Finset.range n, a ^ r = 0 ↔ orderOf a ∣ n := by
  rw [geom_sum_eq ha, div_eq_zero_iff, sub_eq_zero, or_iff_left (sub_ne_zero.2 ha),
    orderOf_dvd_iff_pow_eq_one]

/-! ### Strings -/

/-- There is a string along an index whose diagonal entry is a root of unity other than one. -/
theorem exists_stringLength {q : ι → ι → k} {i : ι} (h1 : q i i ≠ 1) (hN : 0 < orderOf (q i i))
    (j : ι) : orderOf (q i i) - 1 ∈ {n | ∑ r ∈ Finset.range (n + 1), q i i ^ r = 0 ∨
      q i i ^ n * (q i j * q j i) = 1} :=
  Or.inl ((geom_sum_eq_zero_iff_orderOf_dvd h1).2
    (dvd_of_eq (by omega : orderOf (q i i) = orderOf (q i i) - 1 + 1)))

/-- The defining property of the length of a string, and its bound by the order. -/
theorem stringLength_spec {q : ι → ι → k} {i : ι} (h1 : q i i ≠ 1) (hN : 0 < orderOf (q i i))
    (j : ι) : stringLength q i j < orderOf (q i i) ∧
      (stringLength q i j + 1 = orderOf (q i i) ∨
        q i i ^ stringLength q i j * (q i j * q j i) = 1) ∧
      ∀ n < stringLength q i j, q i i ^ n * (q i j * q j i) ≠ 1 := by
  have hlt : stringLength q i j < orderOf (q i i) := by
    have h : stringLength q i j ≤ orderOf (q i i) - 1 :=
      Nat.sInf_le (exists_stringLength h1 hN j)
    omega
  refine ⟨hlt, ?_, fun n hn h => Nat.notMem_of_lt_sInf hn (Or.inr h)⟩
  rcases Nat.sInf_mem ⟨_, exists_stringLength h1 hN j⟩ with h | h
  · left
    have hd := (geom_sum_eq_zero_iff_orderOf_dvd h1).1 h
    have : orderOf (q i i) ≤ stringLength q i j + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
    omega
  · exact Or.inr h

/-- A string of length at most nine in a large braiding gives an edge of Cartan type. -/
theorem edge_eq_zpow {q : ι → ι → k} (hq : IsLargeBraiding q) {i : ι} (h1 : q i i ≠ 1) {j : ι}
    (hm : stringLength q i j ≤ 9) :
    q i j * q j i = q i i ^ (-(stringLength q i j : ℤ)) := by
  have hN := (hq.orderOf_diag h1).1
  rcases (stringLength_spec h1 (by omega) j).2.1 with h | h
  · omega
  · rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right h

/-- An edge of Cartan type determines the string. -/
theorem stringLength_eq_of_edge {q : ι → ι → k} {i : ι} (h1 : q i i ≠ 1) (h0 : q i i ≠ 0) {j : ι}
    {c : ℕ} (hc : c < orderOf (q i i)) (he : q i j * q j i = q i i ^ (-(c : ℤ))) :
    stringLength q i j = c := by
  have hN : 0 < orderOf (q i i) := by omega
  have hc1 : q i i ^ c * (q i j * q j i) = 1 := by
    rw [he, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  obtain ⟨hlt, hs, hmin⟩ := stringLength_spec h1 hN j
  rcases lt_trichotomy (stringLength q i j) c with h | h | h
  · rcases hs with hs | hs
    · omega
    · refine absurd (pow_injOn_Iio_orderOf hlt hc ?_) h.ne
      exact mul_right_cancel₀ (right_ne_zero_of_mul (hc1.trans_ne one_ne_zero)) (hs.trans hc1.symm)
  · exact h
  · exact absurd hc1 (hmin c h)

variable [DecidableEq ι]

/-! ### Degrees -/

/-- The reflection negates its own unit vector. -/
theorem reflectBasis_self (q : ι → ι → k) (i : ι) : reflectBasis q i i = -Pi.single i 1 :=
  if_pos rfl

/-- The reflection of another unit vector. -/
theorem reflectBasis_of_ne (q : ι → ι → k) {i j : ι} (h : j ≠ i) :
    reflectBasis q i j = Pi.single j 1 + (stringLength q i j : ℤ) • Pi.single i 1 :=
  if_neg h

variable [Fintype ι]

/-- The change of coordinates of a reflection, on degrees. -/
def reflectDegree (q : ι → ι → k) (i : ι) : (ι → ℤ) →+ (ι → ℤ) where
  toFun v := ∑ a, v a • reflectBasis q i a
  map_zero' := by simp
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]

@[simp]
theorem reflectDegree_single (q : ι → ι → k) (i a : ι) :
    reflectDegree q i (Pi.single a 1) = reflectBasis q i a := by
  simp [reflectDegree, Pi.single_apply]

/-- The change of coordinates fixes every coordinate but that of the reflection. -/
theorem reflectDegree_apply_of_ne (q : ι → ι → k) {i b : ι} (hb : b ≠ i) (v : ι → ℤ) :
    reflectDegree q i v b = v b := by
  rw [reflectDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply,
    Finset.sum_eq_single b (fun a _ hab => ?_) (by simp)]
  · simp [reflectBasis_of_ne q hb, hb]
  · by_cases ha : a = i
    · simp [ha, reflectBasis_self, hb]
    · simp [reflectBasis_of_ne q ha, Ne.symm hab, hb]

/-- The coordinate of the reflection. -/
theorem reflectDegree_apply_self (q : ι → ι → k) (i : ι) (v : ι → ℤ) :
    reflectDegree q i v i = -v i + ∑ a ∈ Finset.univ.erase i, (stringLength q i a : ℤ) * v a := by
  rw [reflectDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [reflectBasis_self]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    simp [reflectBasis_of_ne q hai, hai.symm, mul_comm]

/-! ### The bicharacter -/

variable {q : ι → ι → k}

omit [DecidableEq ι] in
/-- The bicharacter is multiplicative on the left. -/
theorem bichar_add_left (hq : ∀ a b, q a b ≠ 0) (u v w : ι → ℤ) :
    bichar q (u + v) w = bichar q u w * bichar q v w := by
  simp [bichar, add_mul, zpow_add₀ (hq _ _), Finset.prod_mul_distrib]

omit [DecidableEq ι] in
/-- The bicharacter is multiplicative on the right. -/
theorem bichar_add_right (hq : ∀ a b, q a b ≠ 0) (u v w : ι → ℤ) :
    bichar q u (v + w) = bichar q u v * bichar q u w := by
  simp [bichar, mul_add, zpow_add₀ (hq _ _), Finset.prod_mul_distrib]

omit [DecidableEq ι] in
/-- Multiples on the left give powers. -/
theorem bichar_zsmul_left (n : ℤ) (u w : ι → ℤ) :
    bichar q (n • u) w = bichar q u w ^ n := by
  simp [bichar, ← Finset.prod_zpow, ← zpow_mul, mul_comm, mul_left_comm]

omit [DecidableEq ι] in
/-- Multiples on the right give powers. -/
theorem bichar_zsmul_right (n : ℤ) (u w : ι → ℤ) :
    bichar q u (n • w) = bichar q u w ^ n := by
  simp [bichar, ← Finset.prod_zpow, ← zpow_mul, mul_comm, mul_left_comm]

omit [DecidableEq ι] in
/-- A negation on the left gives the inverse. -/
theorem bichar_neg_left (u w : ι → ℤ) : bichar q (-u) w = (bichar q u w)⁻¹ := by
  simpa using bichar_zsmul_left (q := q) (-1) u w

omit [DecidableEq ι] in
/-- A negation on the right gives the inverse. -/
theorem bichar_neg_right (u w : ι → ℤ) : bichar q u (-w) = (bichar q u w)⁻¹ := by
  simpa using bichar_zsmul_right (q := q) (-1) u w

/-- On unit vectors the bicharacter is the braiding. -/
theorem bichar_single_single (a b : ι) :
    bichar q (Pi.single a 1) (Pi.single b 1) = q a b := by
  rw [bichar, Finset.prod_eq_single a, Finset.prod_eq_single b] <;> simp +contextual

/-- The bicharacter of the reflected braiding is the bicharacter at the reflected degrees. -/
theorem bichar_reflect (hq : ∀ a b, q a b ≠ 0) (i : ι) (v w : ι → ℤ) :
    bichar (reflect q i) v w = bichar q (reflectDegree q i v) (reflectDegree q i w) := by
  let L : ∀ x : ι → ℤ, Multiplicative (ι → ℤ) →* k := fun x =>
    { toFun := fun u => bichar q u.toAdd x
      map_one' := by simp [bichar]
      map_mul' := fun u v => bichar_add_left hq _ _ _ }
  let R : ∀ x : ι → ℤ, Multiplicative (ι → ℤ) →* k := fun x =>
    { toFun := fun u => bichar q x u.toAdd
      map_one' := by simp [bichar]
      map_mul' := fun u v => bichar_add_right hq _ _ _ }
  calc bichar (reflect q i) v w
      = ∏ a, bichar q (v a • reflectBasis q i a) (reflectDegree q i w) := by
        simp only [bichar_zsmul_left]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [show bichar q (reflectBasis q i a) (reflectDegree q i w) =
          R (reflectBasis q i a) (Multiplicative.ofAdd (∑ b, w b • reflectBasis q i b)) from rfl,
          ofAdd_sum, map_prod, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun b _ => ?_
        change _ = bichar q (reflectBasis q i a) (w b • reflectBasis q i b) ^ v a
        rw [bichar_zsmul_right, ← zpow_mul, mul_comm (w b)]
        rfl
    _ = L (reflectDegree q i w) (Multiplicative.ofAdd (∑ a, v a • reflectBasis q i a)) := by
        rw [ofAdd_sum, map_prod]
        rfl
    _ = _ := rfl

/-! ### The reflected braiding -/

/-- The diagonal entry of the reflection is kept. -/
theorem reflect_diag (i : ι) : reflect q i i i = q i i := by
  simp [reflect, reflectBasis_self, bichar_neg_left, bichar_neg_right, bichar_single_single]

/-- The edges at the index of the reflection. -/
theorem reflect_edge_self (hq : ∀ a b, q a b ≠ 0) {i j : ι} (hj : j ≠ i) :
    reflect q i i j * reflect q i j i =
      (q i i ^ (2 * stringLength q i j) * (q i j * q j i))⁻¹ := by
  simp only [reflect, reflectBasis_self, reflectBasis_of_ne q hj, bichar_neg_left,
    bichar_neg_right, bichar_add_left hq, bichar_add_right hq, bichar_zsmul_left,
    bichar_zsmul_right, bichar_single_single, zpow_natCast, mul_inv, two_mul, pow_add]
  ring

/-- The entries away from the index of the reflection. -/
theorem reflect_apply (hq : ∀ a b, q a b ≠ 0) {i a b : ι} (ha : a ≠ i) (hb : b ≠ i) :
    reflect q i a b = q a b * q i b ^ stringLength q i a * q a i ^ stringLength q i b *
      q i i ^ (stringLength q i a * stringLength q i b) := by
  simp only [reflect, reflectBasis_of_ne q ha, reflectBasis_of_ne q hb, bichar_add_left hq,
    bichar_add_right hq, bichar_zsmul_left, bichar_zsmul_right, bichar_single_single,
    zpow_natCast, ← pow_mul]
  ring

/-- The reflection of a large braiding is large. -/
theorem isLargeBraiding_reflect (hq : IsLargeBraiding q) (i : ι) :
    IsLargeBraiding (reflect q i) := by
  obtain ⟨e, he, hp, hqe⟩ := hq
  refine ⟨e, he, hp, fun a b => ?_⟩
  simp only [reflect, bichar, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hqe, one_zpow]

/-- The strings along the index of a reflection keep their lengths. -/
theorem stringLength_reflect (hq : IsLargeBraiding q) {i : ι} (hne : q i i ≠ 1) (j : ι)
    (hj : j ≠ i) :
    stringLength (reflect q i) i j = stringLength q i j := by
  have hq0 := hq.ne_zero
  have hN : 0 < orderOf (q i i) := lt_of_lt_of_le (by omega) (hq.orderOf_diag hne).1
  have hd := reflect_diag (q := q) i
  obtain ⟨hlt, hm, hmin⟩ := stringLength_spec hne hN j
  obtain ⟨hlt', hm', hmin'⟩ := stringLength_spec (q := reflect q i) (by rwa [hd]) (by rwa [hd]) j
  rw [hd] at hlt' hm' hmin'
  have hN1 : q i i ^ orderOf (q i i) = 1 := pow_orderOf_eq_one _
  set e := q i j * q j i
  set m := stringLength q i j
  have he' := reflect_edge_self hq0 hj
  rcases hm with hm | hm
  · -- no edge of Cartan type, before or after
    rcases hm' with hm' | hm'
    · omega
    · have hne' : ∀ n < m, q i i ^ n * e ≠ 1 := hmin
      by_contra hcon
      set n := stringLength (reflect q i) i j
      rw [he', mul_inv_eq_one₀ (mul_ne_zero (pow_ne_zero _ (hq0 i i))
        (mul_ne_zero (hq0 i j) (hq0 j i)))] at hm'
      -- `e = q i i ^ (n - 2 m)` gives an earlier edge
      obtain ⟨l, hl, hl'⟩ : ∃ l, l < m ∧ q i i ^ (l + n) = q i i ^ (2 * m) := by
        refine ⟨orderOf (q i i) - 2 - n, by omega, ?_⟩
        rw [show orderOf (q i i) - 2 - n + n = orderOf (q i i) - 2 by omega,
          ← mul_right_inj' (pow_ne_zero 2 (hq0 i i)), ← pow_add, ← pow_add,
          show 2 + (orderOf (q i i) - 2) = orderOf (q i i) by omega,
          show 2 + 2 * m = orderOf (q i i) * 2 by omega, pow_mul, hN1, one_pow]
      refine hne' l hl (mul_left_cancel₀ (pow_ne_zero n (hq0 i i)) ?_)
      rw [mul_one, ← mul_assoc, ← pow_add, add_comm, hl', ← hm']
  · -- the edge is kept
    have hedge : reflect q i i j * reflect q i j i = e := by
      rw [he', two_mul, pow_add, mul_assoc, hm, mul_one]
      exact inv_eq_of_mul_eq_one_right hm
    unfold m stringLength
    rw [hd, hedge]

/-- The reflection is an involution. -/
theorem reflect_reflect (hq : IsLargeBraiding q) {i : ι} (hne : q i i ≠ 1) :
    reflect (reflect q i) i = q := by
  funext a b
  have hbasis : ∀ c, reflectDegree q i (reflectBasis (reflect q i) i c) = Pi.single c 1 := by
    intro c
    by_cases hc : c = i
    · rw [hc, reflectBasis_self, map_neg, reflectDegree_single, reflectBasis_self, neg_neg]
    · rw [reflectBasis_of_ne _ hc, map_add, map_zsmul, reflectDegree_single,
        reflectDegree_single, stringLength_reflect hq hne c hc, reflectBasis_self,
        reflectBasis_of_ne q hc]
      module
  rw [reflect, bichar_reflect hq.ne_zero, hbasis, hbasis, bichar_single_single]

end GarsideBaxter.FiniteGeneration.Pointed

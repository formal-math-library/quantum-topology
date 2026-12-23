import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.Basic
import Canon.Lemmas.FurtherTheorems.PointedHopf.Subword
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.QuantumGroup.Component

/-!
# Diagonal entries of finite Cartan type

Let the diagonal entries of a braiding of finite Cartan type have odd order, prime to three at a
triple bond.  On each component of the Dynkin diagram they are even powers of one root of unity,
with the symmetrisers as half of the exponents.

## Main definitions

* `FurtherTheorems.PointedHopf.IsOddCartanType`, `FurtherTheorems.PointedHopf.IsCartanType`: conditions on
  the diagonal entries.

## Main statements

* `FurtherTheorems.PointedHopf.IsOddCartanType.exists_root`: the root of unity of a component.
-/

noncomputable section

open QuantumGroup GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {ι M : Type*} [Fintype ι] {C : CartanDatum ι}

omit [Fintype ι] in
/-- The numbered components are the connected components of the Dynkin diagram. -/
theorem component_eq_component_iff [Finite ι] {i j : ι} :
    component C i = component C j ↔ C.component i = C.component j :=
  component_eq_iff.trans Quot.eq.symm

/-- Vertices of different components are not joined. -/
theorem cartan_eq_zero_of_component {n : ℕ} (i j : ι) (hi : component C i = n)
    (hj : ¬component C j = n) : C.cartan i j = 0 :=
  GarsideBaxter.FiniteGeneration.Pointed.cartan_eq_zero_of_component_ne
    fun e => hj (e.symm.trans hi)

/-- In finite type the entries of the Cartan matrix of joined vertices. -/
theorem cartan_bounds (hC : C.IsFiniteType) {i j : ι} (hij : i ≠ j) (h : C.cartan i j ≠ 0) :
    -3 ≤ C.cartan i j ∧ C.cartan i j ≤ -1 ∧ (C.cartan i j = -1 ∨ C.cartan j i = -1) := by
  have h1 := C.cartan_nonpos i j hij
  have h2 := C.cartan_nonpos j i hij.symm
  have h3 := cartan_ne_zero_symm h
  have h4 := hC.cartan_mul_cartan_lt_four hij
  refine ⟨by nlinarith [h1.lt_of_ne h, h2.lt_of_ne h3], by omega, ?_⟩
  by_contra! hn
  nlinarith [h1.lt_of_ne h, h2.lt_of_ne h3, show C.cartan i j ≤ -2 by omega,
    show C.cartan j i ≤ -2 by omega]

/-- In finite type a triple bond is a factor of type `G₂`. -/
theorem hasFactorG2_of_mul_eq_three (hC : C.IsFiniteType) {i j : ι}
    (h : C.cartan i j * C.cartan j i = 3) : C.HasFactorG2 := by
  have hij : i ≠ j := fun e => by simp [e, C.cartan_diag] at h
  obtain ⟨-, -, e | e⟩ := cartan_bounds hC hij fun e => by simp [e] at h
  · exact hC.hasFactorG2_of_cartan_eq_neg_three (i := j) (j := i) (by rw [e] at h; omega)
  · exact hC.hasFactorG2_of_cartan_eq_neg_three (i := i) (j := j) (by rw [e] at h; omega)

/-- A component of a normalised datum has a symmetriser one. -/
theorem exists_d_eq_one (hC : C.IsNormalized) (i : ι) :
    ∃ j, component C j = component C i ∧ C.d j = 1 := by
  classical
  obtain ⟨j, hj, hd⟩ := hC (Finset.univ.filter fun a => component C a = component C i)
    ⟨i, by simp⟩ fun a ha b hb hab => by
      rw [Finset.mem_filter_univ] at ha hb
      exact hb ((component_eq_of_cartan_ne_zero hab.ne).symm.trans ha)
  exact ⟨j, (Finset.mem_filter.1 hj).2, hd⟩

variable [CommGroup M] {t : ι → M}

variable (C t) in
/-- The diagonal entries of a braiding of finite Cartan type, of odd order and prime to three at a
triple bond. -/
structure IsOddCartanType : Prop where
  /-- The Cartan datum is of finite type with the smallest symmetrisers. -/
  semisimple : C.IsSemisimple
  /-- The entries at the ends of an edge. -/
  edge : ∀ i j, t i ^ C.cartan i j = t j ^ C.cartan j i
  /-- The diagonal entries are not one. -/
  ne_one : ∀ i, t i ≠ 1
  /-- They have odd order. -/
  odd : ∀ i, Odd (orderOf (t i))
  /-- The orders are prime to three at a triple bond. -/
  coprime : ∀ i j, C.cartan i j * C.cartan j i = 3 → (orderOf (t i)).Coprime 3

variable (C t) in
/-- Such diagonal entries, with the order three at a double bond only if its ends have no further
neighbour. -/
structure IsCartanType : Prop extends IsOddCartanType C t where
  /-- The order three occurs at a double bond only if its ends have no further neighbour. -/
  isolated : ∀ i j, orderOf (t i) = 3 → C.cartan i j = -2 →
    ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0

namespace IsOddCartanType

variable (h : IsOddCartanType C t)
include h

/-- At an edge one diagonal entry is a power of the other. -/
theorem exists_eq_pow {i j : ι} (hij : C.cartan i j = -1) :
    ∃ m : ℕ, m.Coprime (orderOf (t j)) ∧ t i = t j ^ m ∧ C.d i = m * C.d j := by
  have hne : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at hij
    omega
  obtain ⟨h1, h2, -⟩ := cartan_bounds h.semisimple.1 hne.symm
    (cartan_ne_zero_symm (C := C) (by rw [hij]; norm_num))
  have hm : ((-C.cartan j i).toNat : ℤ) = -C.cartan j i := Int.toNat_of_nonneg (by omega)
  have hd := C.symm i j
  have he := h.edge i j
  refine ⟨(-C.cartan j i).toNat, ?_, ?_, ?_⟩
  · obtain e | e | e : C.cartan j i = -1 ∨ C.cartan j i = -2 ∨ C.cartan j i = -3 := by omega
    · simp [e]
    · simpa [e] using h.odd j
    · rw [e]
      exact (h.coprime j i (by rw [hij, e]; rfl)).symm
  · rw [← zpow_natCast, hm, zpow_neg, ← he, hij, zpow_neg_one, inv_inv]
  · zify
    rw [hm]
    rw [hij] at hd
    linarith

/-- What an edge with the entry minus one preserves is constant on a component. -/
theorem iff_of_component_eq {p : ι → Prop} (hp : ∀ i j, C.cartan i j = -1 → (p i ↔ p j)) {i j : ι}
    (hij : component C i = component C j) : p i ↔ p j := by
  refine (eq_of_component_eq (f := p) (fun a b hab => propext ?_) hij).to_iff
  by_cases hne : a = b
  · rw [hne]
  · exact (cartan_bounds h.semisimple.1 hne hab).2.2.elim (hp a b) fun e => (hp b a e).symm

/-- The orders of the diagonal entries are constant on a component. -/
theorem orderOf_eq {i j : ι} (hij : component C i = component C j) :
    orderOf (t i) = orderOf (t j) := by
  refine (h.iff_of_component_eq (p := fun a => orderOf (t a) = orderOf (t j))
    (fun a b hab => ?_) hij).2 rfl
  obtain ⟨m, hm, ht, -⟩ := h.exists_eq_pow hab
  rw [ht, Nat.Coprime.orderOf_pow hm.symm]

/-- The orders are prime to the symmetrisers of their component. -/
theorem coprime_d {i j : ι} (hij : component C i = component C j) :
    (orderOf (t i)).Coprime (C.d j) := by
  obtain ⟨a, ha, hd⟩ := exists_d_eq_one h.semisimple.2 j
  rw [h.orderOf_eq hij]
  refine (h.iff_of_component_eq (p := fun a => (orderOf (t a)).Coprime (C.d a))
    (fun a b hab => ?_) ha).1 (hd ▸ Nat.coprime_one_right _)
  obtain ⟨m, hm, ht, hd'⟩ := h.exists_eq_pow hab
  rw [ht, Nat.Coprime.orderOf_pow hm.symm, hd', Nat.coprime_mul_iff_right]
  exact and_iff_right hm.symm

/-- The diagonal entries of a component are powers of each one with the symmetriser one. -/
theorem eq_pow {i j : ι} (hij : component C i = component C j) (hd : C.d j = 1) :
    t i = t j ^ C.d i := by
  refine ((h.iff_of_component_eq (p := fun a => component C a = component C j → t a = t j ^ C.d a)
    (fun a b hab => ?_) hij).2 fun _ => by rw [hd, pow_one]) hij
  have hc := GarsideBaxter.FiniteGeneration.Pointed.component_eq_of_cartan_ne_zero (C := C)
    (show C.cartan a b ≠ 0 by rw [hab]; norm_num)
  refine imp_congr_ctx (by rw [hc]) fun hb => ?_
  obtain ⟨m, hm, ht, hd'⟩ := h.exists_eq_pow hab
  rw [ht, hd', mul_comm, pow_mul]
  refine ⟨fun e => div_eq_one.1 ?_, fun e => by rw [← e]⟩
  have h1 : (t b / t j ^ C.d b) ^ m = 1 := by rw [div_pow, e, div_self']
  have h2 : (t b / t j ^ C.d b) ^ orderOf (t b) = 1 := by
    rw [div_pow, pow_orderOf_eq_one, h.orderOf_eq hb, ← pow_mul, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow, div_one]
  rw [← pow_one (t b / _), ← hm.gcd_eq_one]
  exact pow_gcd_eq_one.2 ⟨h1, h2⟩

/-- **The diagonal entries of a component are powers of one root of unity.** -/
theorem exists_root (i : ι) : ∃ ζ : M, orderOf ζ = orderOf (t i) ∧
    ∀ j, component C j = component C i → t j = ζ ^ (2 * C.d j) := by
  obtain ⟨a, ha, hd⟩ := exists_d_eq_one h.semisimple.2 i
  obtain ⟨m, hm⟩ := h.odd a
  have hsq : (t a ^ (m + 1)) ^ 2 = t a := by
    rw [← pow_mul, show (m + 1) * 2 = orderOf (t a) + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  refine ⟨t a ^ (m + 1), ?_, fun j hj => ?_⟩
  · rw [← h.orderOf_eq ha]
    refine Nat.dvd_antisymm (orderOf_pow_dvd _) ?_
    conv_lhs => rw [← hsq]
    exact orderOf_pow_dvd _
  · rw [pow_mul, hsq]
    exact h.eq_pow (hj.trans ha.symm) hd

/-- A scalar of odd order whose even powers are the diagonal entries of a component has their
order. -/
theorem orderOf_eq_of_forall {i : ι} {ζ : M} (hodd : Odd (orderOf ζ))
    (hζ : ∀ j, component C j = component C i → t j = ζ ^ (2 * C.d j)) :
    orderOf ζ = orderOf (t i) := by
  obtain ⟨a, ha, hd⟩ := exists_d_eq_one h.semisimple.2 i
  rw [← h.orderOf_eq ha, hζ a ha, hd, mul_one, (Nat.coprime_two_right.2 hodd).orderOf_pow]

end IsOddCartanType

end FurtherTheorems.PointedHopf

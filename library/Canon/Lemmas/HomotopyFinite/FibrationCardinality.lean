/-
Homotopy cardinalities in a Serre fibration.
-/
import Canon.Lemmas.HomotopyFinite.FibrationExact
import Canon.Lemmas.HomotopyFinite.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Homotopy cardinalities in a Serre fibration

If the total space and the base of a Serre fibration are π-finite then so are the fibres, and a
weighted sum over the components of the fibre over `b`, of a function pulled back from the
components of the total space, is the weighted sum over the components above that of `b`, divided
by the weight of the base at `b`.

## Main results

* `HomotopyFinite.hasFiniteTotalHomotopy_fibre`: the fibres are π-finite.
* `HomotopyFinite.card_mul_homotopyWeight_fibre`: the weights of a component of the total space
  and of the components of the fibre inside it.
* `HomotopyFinite.weightSum_fibre`, `HomotopyFinite.weightSum_total`: the master formula.
-/

open DeltaGeneratedQuillen Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace HomotopyFinite

/-- A telescoping alternating product: if `a i * (P (i + 1) * P i) = b (i + 1) * e i` then the
alternating products of `a`, `e` and `b` differ by the ends only. -/
theorem prod_zpow_telescope {a e b P : ℕ → ℚ} (hb : ∀ i, b i ≠ 0) (hP : ∀ i, P i ≠ 0)
    (h : ∀ i, a i * (P (i + 1) * P i) = b (i + 1) * e i) (N : ℕ) :
    (∏ i ∈ Finset.range N, a i ^ ((-1 : ℤ) ^ (i + 1))) *
        (∏ i ∈ Finset.range (N + 1), b i ^ ((-1 : ℤ) ^ (i + 1))) * b 0 =
      (∏ i ∈ Finset.range N, e i ^ ((-1 : ℤ) ^ (i + 1))) * P 0 * P N ^ ((-1 : ℤ) ^ (N + 1)) := by
  induction N with
  | zero => simp [hb 0, hP 0]
  | succ N ih =>
    rw [Finset.prod_range_succ (f := fun i => a i ^ ((-1 : ℤ) ^ (i + 1))),
      Finset.prod_range_succ (f := fun i => b i ^ ((-1 : ℤ) ^ (i + 1))) (n := N + 1),
      Finset.prod_range_succ (f := fun i => e i ^ ((-1 : ℤ) ^ (i + 1)))]
    set A := ∏ i ∈ Finset.range N, a i ^ ((-1 : ℤ) ^ (i + 1))
    set Bp := ∏ i ∈ Finset.range (N + 1), b i ^ ((-1 : ℤ) ^ (i + 1))
    set Ep := ∏ i ∈ Finset.range N, e i ^ ((-1 : ℤ) ^ (i + 1))
    rw [show ((-1 : ℤ) ^ (N + 1 + 1)) = -((-1 : ℤ) ^ (N + 1)) by rw [pow_succ]; ring]
    set s : ℤ := (-1) ^ (N + 1)
    have hs : a N ^ s * (P (N + 1) ^ s * P N ^ s) = b (N + 1) ^ s * e N ^ s := by
      rw [← mul_zpow, ← mul_zpow, ← mul_zpow, h]
    rw [zpow_neg, zpow_neg]
    have h₁ : b (N + 1) ^ s ≠ 0 := zpow_ne_zero _ (hb _)
    have h₂ : P (N + 1) ^ s ≠ 0 := zpow_ne_zero _ (hP _)
    field_simp
    linear_combination (a N ^ s * P (N + 1) ^ s) * ih + (Ep * P 0) * hs

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (hp : IsSerreFibration p) {b : B}
include hp

/-- The components of the fibre inside one component of the total space are finite in number. -/
theorem finite_components_fibre_over (e : Fibre p b) [Finite (π_ 1 B b)] :
    Finite {C : ZerothHomotopy (Fibre p b) //
      pi0Map (fibreIncl p b) C = ZerothHomotopy.mk e.1} := by
  refine Nat.finite_of_card_ne_zero fun h => ?_
  have := card_zerothHomotopy_fibre_mul hp e
  rw [h, zero_mul] at this
  exact Nat.card_pos.ne' this.symm

/-- **The fibres are π-finite** when the total space and the base are. -/
theorem isFiniteGroupoid_fibre {n : ℕ} (hE : IsFiniteGroupoid n E) (hB : IsFiniteGroupoid n B)
    (b : B) : IsFiniteGroupoid n (Fibre p b) := by
  have := hE.finite_zerothHomotopy
  have hπ₁ := hB.finite_homotopyGroup 1 b one_pos
  have : ∀ D : ZerothHomotopy E,
      Finite {C : ZerothHomotopy (Fibre p b) // pi0Map (fibreIncl p b) C = D} := fun D => by
    rcases isEmpty_or_nonempty {C // pi0Map (fibreIncl p b) C = D} with h | ⟨⟨C, hC⟩⟩
    · infer_instance
    · obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective C
      subst hC
      exact finite_components_fibre_over hp e
  refine ⟨fun k e hk => ?_, Finite.of_equiv _ (Equiv.sigmaFiberEquiv (pi0Map (fibreIncl p b))),
    fun k e hk => ?_⟩ <;> obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  · have := hB.subsingleton_homotopyGroup (i + 2) b (by omega)
    have := hE.subsingleton_homotopyGroup (i + 1) e.1 (by omega)
    exact subsingleton_fibre hp e i
  · have := hB.finite_homotopyGroup (i + 2) b (by omega)
    have := hE.finite_homotopyGroup (i + 1) e.1 (by omega)
    exact finite_fibre hp e i

/-- **The fibres are π-finite** when the total space and the base are. -/
theorem hasFiniteTotalHomotopy_fibre (hE : HasFiniteTotalHomotopy E)
    (hB : HasFiniteTotalHomotopy B) (b : B) : HasFiniteTotalHomotopy (Fibre p b) := by
  obtain ⟨m, hm⟩ := hE
  obtain ⟨n, hn⟩ := hB
  exact ⟨max m n, isFiniteGroupoid_fibre hp (isFiniteGroupoid_mono hm (le_max_left m n))
    (isFiniteGroupoid_mono hn (le_max_right m n)) b⟩

/-- **The weights in one component**: the number of components of the fibre inside the component
of `e`, times the weight of the fibre there and that of the base, is the weight of the total
space. -/
theorem card_mul_homotopyWeight_fibre (hE : HasFiniteTotalHomotopy E)
    (hB : HasFiniteTotalHomotopy B) (e : Fibre p b) :
    (Nat.card {C : ZerothHomotopy (Fibre p b) //
        pi0Map (fibreIncl p b) C = ZerothHomotopy.mk e.1} : ℚ) *
      homotopyWeight (Fibre p b) e * homotopyWeight B b = homotopyWeight E e.1 := by
  obtain ⟨m, hm⟩ := hE
  obtain ⟨n, hn⟩ := hB
  have hE' := isFiniteGroupoid_mono hm (le_max_left m n)
  have hB' := isFiniteGroupoid_mono hn (le_max_right m n)
  set N := max m n
  have hP : ∀ i, (Nat.card (projHom e i).range : ℚ) ≠ 0 := fun i => by
    have := hB'.finite_homotopyGroup (i + 1) b i.succ_pos
    exact_mod_cast Nat.card_pos.ne'
  have key := prod_zpow_telescope (a := fun i => (Nat.card (π_ (i + 1) (Fibre p b) e) : ℚ))
    (e := fun i => (Nat.card (π_ (i + 1) E e.1) : ℚ))
    (b := fun i => (Nat.card (π_ (i + 1) B b) : ℚ))
    (fun i => Nat.cast_ne_zero.2 (card_homotopyGroup_ne_zero hB' b i)) hP
    (fun i => by exact_mod_cast card_fibre_mul hp e i) N
  have hPN : Nat.card (projHom e N).range = 1 := by
    have := hB'.subsingleton_homotopyGroup (N + 1) b N.lt_succ_self
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  rw [← homotopyWeight_eq_prod (isFiniteGroupoid_fibre hp hE' hB' b) le_rfl,
    ← homotopyWeight_eq_prod hB' N.le_succ, ← homotopyWeight_eq_prod hE' le_rfl, hPN,
    Nat.cast_one, one_zpow, mul_one] at key
  refine mul_right_cancel₀ (hP 0) ?_
  have h₀ : (Nat.card {C : ZerothHomotopy (Fibre p b) //
      pi0Map (fibreIncl p b) C = ZerothHomotopy.mk e.1} : ℚ) * Nat.card (projHom e 0).range =
      Nat.card (π_ 1 B b) := by exact_mod_cast card_zerothHomotopy_fibre_mul hp e
  linear_combination key + (homotopyWeight (Fibre p b) e * homotopyWeight B b) * h₀

variable {K : Type*} [Field K] [CharZero K]

open scoped Classical in
/-- **The master formula**: a weighted sum over the components of the fibre over `b`, of a
function of the components of the total space, is the weighted sum over the components above
that of `b` divided by the weight of the base. -/
theorem weightSum_fibre (hE : HasFiniteTotalHomotopy E) (hB : HasFiniteTotalHomotopy B) (b : B)
    (φ : ZerothHomotopy E → K) :
    weightSum (Fibre p b) (fun C => φ (pi0Map (fibreIncl p b) C)) =
      (homotopyWeight B b : K)⁻¹ * weightSum E fun D =>
        if pi0Map p D = ZerothHomotopy.mk b then φ D else 0 := by
  obtain ⟨m, hm⟩ := hE
  have := hm.finite_zerothHomotopy
  have := (hasFiniteTotalHomotopy_fibre hp ⟨m, hm⟩ hB b).choose_spec.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy E)
  have := Fintype.ofFinite (ZerothHomotopy (Fibre p b))
  rw [weightSum_eq_sum, weightSum_eq_sum, Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ (pi0Map (fibreIncl p b))]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hD : pi0Map p D = ZerothHomotopy.mk b
  · obtain ⟨C₀, rfl⟩ := (mem_range_pi0Map_fibreIncl hp D).2 hD
    obtain ⟨e₀, rfl⟩ := ZerothHomotopy.mk_surjective C₀
    rw [if_pos hD]
    set S := Finset.univ.filter fun C : ZerothHomotopy (Fibre p b) =>
      pi0Map (fibreIncl p b) C = pi0Map (fibreIncl p b) (ZerothHomotopy.mk e₀)
    have hS : Nat.card {C : ZerothHomotopy (Fibre p b) //
        pi0Map (fibreIncl p b) C = ZerothHomotopy.mk e₀.1} = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    have hS0 : (S.card : K) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
      ⟨ZerothHomotopy.mk e₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
    have hwB : (homotopyWeight B b : K) ≠ 0 :=
      Rat.cast_ne_zero.2 (homotopyWeight_pos hB b).ne'
    have hterm : ∀ C ∈ S, (homotopyWeight (Fibre p b) C.out : K) *
        φ (pi0Map (fibreIncl p b) C) = (homotopyWeight B b : K)⁻¹ * (S.card : K)⁻¹ *
          ((homotopyWeight E e₀.1 : K) * φ (ZerothHomotopy.mk e₀.1)) := fun C hC => by
      obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective C
      have he : ZerothHomotopy.mk e.1 = ZerothHomotopy.mk e₀.1 := (Finset.mem_filter.1 hC).2
      have h := card_mul_homotopyWeight_fibre hp ⟨m, hm⟩ hB e
      rw [he, hS, homotopyWeight_eq_of_joined (Quotient.exact he : Joined e.1 e₀.1)] at h
      rw [homotopyWeight_out, pi0Map_mk, show fibreIncl p b e = e.1 from rfl, he, ← h,
        Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, pi0Map_mk,
      homotopyWeight_out]
    show _ = (homotopyWeight B b : K)⁻¹ * ((homotopyWeight E e₀.1 : K) * φ (ZerothHomotopy.mk e₀.1))
    field_simp
  · rw [if_neg hD, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun C hC => ?_
    exact absurd ((mem_range_pi0Map_fibreIncl hp D).1 ⟨C, (Finset.mem_filter.1 hC).2⟩) hD

open scoped Classical in
/-- The fibre sums over two points of one component of the base agree. -/
theorem weightSum_fibre_eq_of_joined (hE : HasFiniteTotalHomotopy E)
    (hB : HasFiniteTotalHomotopy B) {b b' : B} (h : Joined b b') (φ : ZerothHomotopy E → K) :
    weightSum (Fibre p b) (fun C => φ (pi0Map (fibreIncl p b) C)) =
      weightSum (Fibre p b') (fun C => φ (pi0Map (fibreIncl p b') C)) := by
  have hbb' : ZerothHomotopy.mk b = ZerothHomotopy.mk b' := Quotient.sound h
  rw [weightSum_fibre hp hE hB, weightSum_fibre hp hE hB, homotopyWeight_eq_of_joined h, hbb']

open scoped Classical in
/-- **The total formula**: a weighted sum over the total space is the weighted sum over the base
of the weighted sums over the fibres. -/
theorem weightSum_total (hE : HasFiniteTotalHomotopy E) (hB : HasFiniteTotalHomotopy B)
    (φ : ZerothHomotopy E → K) :
    weightSum E φ = weightSum B fun β =>
      weightSum (Fibre p β.out) fun C => φ (pi0Map (fibreIncl p β.out) C) := by
  obtain ⟨m, hm⟩ := hE
  obtain ⟨n, hn⟩ := hB
  have := hm.finite_zerothHomotopy
  have := hn.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy E)
  have := Fintype.ofFinite (ZerothHomotopy B)
  have hterm : ∀ β : ZerothHomotopy B, (homotopyWeight B β.out : K) *
      weightSum (Fibre p β.out) (fun C => φ (pi0Map (fibreIncl p β.out) C)) =
      ∑ D : ZerothHomotopy E, if pi0Map p D = β then (homotopyWeight E D.out : K) * φ D else 0 :=
    fun β => by
      rw [weightSum_fibre hp ⟨m, hm⟩ ⟨n, hn⟩, ← mul_assoc,
        mul_inv_cancel₀ (Rat.cast_ne_zero.2 (homotopyWeight_pos ⟨n, hn⟩ _).ne'), one_mul,
        weightSum_eq_sum, show ZerothHomotopy.mk β.out = β from Quotient.out_eq β]
      simp only [mul_ite, mul_zero]
  rw [weightSum_eq_sum, weightSum_eq_sum, Finset.sum_congr rfl (fun β _ => hterm β),
    Finset.sum_comm]
  simp

end HomotopyFinite

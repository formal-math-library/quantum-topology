/-
Functions on a curve with prescribed simple values and multiplicities divisible by an integer.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Basic

/-!
# Functions with multiplicities divisible by an integer

Let `N` be invertible in an algebraically closed field `k`. Two points of a curve differ by the
divisor of a function `f` and `N` times a divisor. Multiplied by a suitable `N`-th power the
function takes the value one at given further points. Then `t = f / (f - 1)` has poles there, a
simple zero at the first point and the value one, once, at the second. All other multiplicities of
`t` and `t - 1` are divisible by `N`.

## Main results

* `CurveLine.exists_function`: the function.
-/

open AlgebraicSet CurveField StatementNotions.CurveField.Divisible

namespace ComparisonTheorems.GeometricCanonicalBasis.CurveLine

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Principal units are closed under products. -/
theorem mul_sub_one_mem {Q : Place k L} {f g : L} (hf : f - 1 ∈ ordGE Q 1)
    (hg : g - 1 ∈ ordGE Q 1) : f * g - 1 ∈ ordGE Q 1 := by
  have h1 : g ∈ ordGE Q 0 := by
    have h2 : (1 : L) ∈ ordGE Q 0 := Or.inr (ord_one Q).ge
    have h3 : g - 1 ∈ ordGE Q 0 := hg.imp_right (zero_le_one.trans ·)
    simpa using add_mem h3 h2
  have h2 := mul_mem_ordGE hf h1
  rw [add_zero] at h2
  convert add_mem h2 hg using 1
  ring

/-- Powers of principal units are principal units. -/
theorem pow_sub_one_mem {Q : Place k L} {f : L} (hf : f - 1 ∈ ordGE Q 1) (n : ℕ) :
    f ^ n - 1 ∈ ordGE Q 1 := by
  induction n with
  | zero => simp
  | succ n ih => exact pow_succ f n ▸ mul_sub_one_mem ih hf

variable [IsAlgClosed k] [IsCurveField k L]

/-- **Weak approximation** to a given order. -/
theorem exists_forall_sub_mem_ordGE (s : Finset (Place k L)) (a : Place k L → L) (n : ℕ) :
    ∃ u : L, ∀ Q ∈ s, u - a Q ∈ ordGE Q n := by
  classical
  have := infinite_place (k := k) (K := L)
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset s
  obtain ⟨w, hw, -, hws⟩ := exists_ord_neg_forall_ord_pos P s hP
  obtain ⟨v, hv⟩ := exists_forall_sub_mem s fun Q => a Q / w ^ n
  refine ⟨w ^ n * v, fun Q hQ => ?_⟩
  have h1 : v - a Q / w ^ n ∈ ordGE Q 0 := by
    rw [ordGE_zero]
    exact hv Q hQ
  have h2 : w ^ n ∈ ordGE Q n := Or.inr (by
    rw [ord_pow]
    exact le_mul_of_one_le_right (by positivity) (hws Q hQ))
  have h3 := mul_mem_ordGE h2 h1
  rwa [add_zero, mul_sub, mul_div_cancel₀ _ (pow_ne_zero n hw)] at h3

/-- A function whose order is a multiple of `N` is a principal unit times an `N`-th power. -/
theorem exists_mul_pow_sub_one_mem {N : ℕ} (hN : N ≠ 0) (Q : Place k L) {f : L} (hf : f ≠ 0) {e : ℤ}
    (he : ord Q f = N * e) : ∃ a : L, a ≠ 0 ∧ ord Q a = -e ∧ f * a ^ N - 1 ∈ ordGE Q 1 := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one Q
  have hg0 : f * (π ^ (-e)) ^ N ≠ 0 := mul_ne_zero hf (pow_ne_zero N (zpow_ne_zero _ hπ0))
  have hg : ord Q (f * (π ^ (-e)) ^ N) = 0 := by
    rw [ord_mul Q hf (pow_ne_zero N (zpow_ne_zero _ hπ0)), ord_pow, ord_zpow, hπ, he]
    ring
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos Q ((mem_ring_iff Q hg0).2 hg.ge)
  have hc0 : c ≠ 0 := fun h => by
    rw [h, map_zero, sub_zero, hg] at hc
    exact hc.elim hg0 (lt_irrefl 0)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero hN)
  have hr0 : r ≠ 0 := fun h => inv_ne_zero hc0 (by rw [← hr, h, zero_pow hN])
  have hr0' : algebraMap k L r ≠ 0 := (_root_.map_ne_zero _).2 hr0
  refine ⟨algebraMap k L r * π ^ (-e), mul_ne_zero hr0' (zpow_ne_zero _ hπ0), ?_, ?_⟩
  · rw [ord_mul Q hr0' (zpow_ne_zero _ hπ0), ord_algebraMap, ord_zpow, hπ]
    ring
  · have h1 : f * (algebraMap k L r * π ^ (-e)) ^ N - 1 =
        c⁻¹ • (f * (π ^ (-e)) ^ N - algebraMap k L c) := by
      rw [mul_pow, ← map_pow, hr, smul_sub, Algebra.smul_def, Algebra.smul_def, ← map_mul,
        inv_mul_cancel₀ hc0, map_one]
      ring
    rw [h1]
    exact Submodule.smul_mem _ _ (hc.imp sub_eq_zero.2 fun h => by omega)

/-- **A function on a curve** that takes the values `0` and `1` at two given places once, and at all
other places with multiplicities divisible by `N`, with poles at given places. -/
theorem exists_function {N : ℕ} (hN : (N : k) ≠ 0) {Q₀ Q₁ : Place k L} (hQ : Q₀ ≠ Q₁)
    {s : Finset (Place k L)} (h0 : Q₀ ∉ s) (h1 : Q₁ ∉ s) :
    ∃ t : L, ord Q₀ t = 1 ∧ ord Q₁ (t - 1) = 1 ∧ (∀ Q ∈ s, t ∉ Q.ring) ∧
      ∀ Q, t ∈ Q.ring → (Q ≠ Q₀ → (N : ℤ) ∣ ord Q t) ∧ (Q ≠ Q₁ → (N : ℤ) ∣ ord Q (t - 1)) := by
  classical
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  obtain ⟨f, hf, hfe⟩ := exists_ord_eq hN Q₀ Q₁
  choose e he using hfe
  have ha : ∀ Q, ∃ a : L, a ≠ 0 ∧ ord Q a = -e Q ∧ (Q ∈ s → f * a ^ N - 1 ∈ ordGE Q 1) := by
    intro Q
    by_cases hs : Q ∈ s
    · obtain ⟨a, h⟩ := exists_mul_pow_sub_one_mem hN0 Q hf (e := e Q) (by
        rw [he, Finsupp.single_eq_of_ne fun h : Q = Q₀ => h0 (h ▸ hs),
          Finsupp.single_eq_of_ne fun h : Q = Q₁ => h1 (h ▸ hs), sub_zero, zero_add])
      exact ⟨a, h.1, h.2.1, fun _ => h.2.2⟩
    · obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one Q
      exact ⟨π ^ (-e Q), zpow_ne_zero _ hπ0, by rw [ord_zpow, hπ, mul_one], fun h => absurd h hs⟩
  choose a ha0 hae has using ha
  -- approximate
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ Q ∈ insert Q₀ (insert Q₁ s), -e Q + 1 ≤ n :=
    ⟨∑ Q ∈ insert Q₀ (insert Q₁ s), (-e Q + 1).toNat, fun Q hQ => by
      have := Finset.single_le_sum (f := fun Q => (-e Q + 1).toNat) (fun _ _ => Nat.zero_le _) hQ
      omega⟩
  obtain ⟨u, hu⟩ := exists_forall_sub_mem_ordGE (insert Q₀ (insert Q₁ s)) a n
  have hu' : ∀ Q ∈ insert Q₀ (insert Q₁ s), a Q - u ∈ ordGE Q (-e Q + 1) := fun Q hQ => by
    rw [← neg_sub]
    exact neg_mem ((hu Q hQ).imp_right (hn Q hQ).trans)
  have huQ : ∀ Q ∈ insert Q₀ (insert Q₁ s), u ≠ 0 ∧ ord Q u = -e Q := fun Q hQ =>
    ord_eq_of_sub_mem (ha0 Q) (hae Q) (hu' Q hQ)
  have hu0 : u ≠ 0 := (huQ Q₀ (Finset.mem_insert_self _ _)).1
  set T := f * u ^ N with hT
  have hT0 : T ≠ 0 := mul_ne_zero hf (pow_ne_zero N hu0)
  have hTQ : ∀ Q, ord Q T = Finsupp.single Q₀ 1 Q - Finsupp.single Q₁ 1 Q + N * (e Q + ord Q u) :=
    fun Q => by
      rw [hT, ord_mul Q hf (pow_ne_zero N hu0), ord_pow, he]
      ring
  have hT₀ : ord Q₀ T = 1 := by
    rw [hTQ, (huQ Q₀ (Finset.mem_insert_self _ _)).2, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hQ]
    ring
  have hT₁ : ord Q₁ T = -1 := by
    rw [hTQ, (huQ Q₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hQ.symm]
    ring
  have hTs : ∀ Q ∈ s, T - 1 ∈ ordGE Q 1 := fun Q hs => by
    have h2 : u / a Q - 1 ∈ ordGE Q 1 := by
      have h3 := mul_mem_ordGE (hu' Q (by simp [hs])) (Or.inr (by rw [ord_inv, hae]) :
        (a Q)⁻¹ ∈ ordGE Q (- -e Q))
      rw [neg_neg, neg_add_cancel_comm, sub_mul, mul_inv_cancel₀ (ha0 Q)] at h3
      rw [← neg_sub, div_eq_mul_inv]
      exact neg_mem h3
    have h3 := mul_sub_one_mem (has Q hs) (pow_sub_one_mem h2 N)
    rwa [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero N (ha0 Q))] at h3
  have hT1 : T - 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, ord_one] at hT₀
    omega
  -- the function
  have ht : T / (T - 1) - 1 = (T - 1)⁻¹ := by
    rw [div_sub_one hT1, sub_sub_cancel, one_div]
  have hord : ∀ Q : Place k L, ord Q (T / (T - 1)) = ord Q T - ord Q (T - 1) := fun Q => by
    rw [div_eq_mul_inv, ord_mul Q hT0 (inv_ne_zero hT1), ord_inv, ← sub_eq_add_neg]
  have hneg : ∀ Q : Place k L, ord Q T < 0 → ord Q (T - 1) = ord Q T := fun Q h => by
    rw [sub_eq_add_neg, (ord_add_eq_of_lt Q hT0 (neg_ne_zero.2 one_ne_zero) (by
      rwa [ord_neg, ord_one])).2]
  have hpos : ∀ Q : Place k L, 0 < ord Q T → ord Q (T - 1) = 0 := fun Q h => by
    rw [← neg_sub, ord_neg, sub_eq_add_neg, (ord_add_eq_of_lt Q one_ne_zero (neg_ne_zero.2 hT0) (by
      rwa [ord_neg, ord_one])).2, ord_one]
  refine ⟨T / (T - 1), ?_, ?_, fun Q hs => ?_, fun Q ht' => ?_⟩
  · rw [hord, hpos Q₀ (by omega), hT₀, sub_zero]
  · rw [ht, ord_inv, hneg Q₁ (by omega), hT₁, neg_neg]
  · have h2 := (hTs Q hs).resolve_left hT1
    refine notMem_ring_of_ord_neg Q ?_
    rcases lt_trichotomy (ord Q T) 0 with h | h | h
    · rw [hneg Q h] at h2
      omega
    · rw [hord]
      omega
    · rw [hpos Q h] at h2
      omega
  · have h2 := (mem_ring_iff Q (div_ne_zero hT0 hT1)).1 ht'
    have h3 : Q ≠ Q₀ → Q ≠ Q₁ → (N : ℤ) ∣ ord Q T := fun h h' => by
      rw [hTQ, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h', sub_zero, zero_add]
      exact dvd_mul_right _ _
    rw [ht, ord_inv]
    rw [hord] at h2 ⊢
    rcases lt_trichotomy (ord Q T) 0 with h | h | h
    · rw [hneg Q h, sub_self]
      exact ⟨fun _ => dvd_zero _, fun h' => (h3 (fun h'' => by rw [h''] at h; omega) h').neg_right⟩
    · have h4 := le_ord_add Q (f := T) (g := -1) (by rwa [← sub_eq_add_neg])
      rw [← sub_eq_add_neg, h, ord_neg, ord_one, min_self] at h4
      rw [show ord Q (T - 1) = 0 by omega, h, sub_zero, neg_zero]
      exact ⟨fun _ => dvd_zero _, fun _ => dvd_zero _⟩
    · rw [hpos Q h, sub_zero, neg_zero]
      exact ⟨fun h' => h3 h' fun h'' => by rw [h''] at h; omega, fun _ => dvd_zero _⟩

end ComparisonTheorems.GeometricCanonicalBasis.CurveLine

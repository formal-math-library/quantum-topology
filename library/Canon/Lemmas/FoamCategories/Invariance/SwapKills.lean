/-
Dots that are too few are killed between a longest word and a dragged strand.
-/
import Canon.Lemmas.KLR.NilHeckeCut

/-!
# Too few dots before dragging a strand

Let `M` be fixed on its right by the idempotent `e` of a block and killed there by the crossings of
its first strands.  Then `M` followed by fewer than `q` dots on the strand `q` and the word that
drags this strand to the front vanishes (`FoamCat.mul_dot_pow_mul_nilCyc_eq_zero`).  Likewise
`N`, fixed on its left by `e` and killed there by the crossings, is killed by that word followed by
fewer than `q` dots on the first strand (`FoamCat.nilCyc_mul_dot_pow_mul_eq_zero`).  Neither `M`
nor `N` needs to commute with `e`: they may change the word.

## Main results

* `FoamCat.mul_dot_pow_mul_nilCyc_eq_zero`, `FoamCat.nilCyc_mul_dot_pow_mul_eq_zero`.
* `FoamCat.nilCyc_mul_dot_pow_mul_self`, `FoamCat.mul_nilCycUp_mul_dot_pow_mul`: the values for
  enough dots.
-/

open KLRAlgebra

namespace FoamCat

variable {A : Type*} [Ring A] {e : A} {X T : ℕ → A} {n : ℕ}

/-- An element fixed on the right by `e` and killed there by a crossing, followed by dots on the
upper strand and the crossing, is a sum of dots on the two strands, of one degree less. -/
theorem mul_dot_pow_mul_cross (h : IsNilHeckeAt e X T n) {q : ℕ} (hq : q + 1 < n) {M : A}
    (hM : M * e = M) (hT : M * T q = 0) (c : ℕ) :
    M * X (q + 1) ^ c * T q =
      ∑ a ∈ Finset.range c, M * X (q + 1) ^ a * (-X q ^ (c - 1 - a)) := by
  induction c with
  | zero => simp [hT]
  | succ c ih =>
    have hC : ∀ m, M * X (q + 1) ^ m * e = M * X (q + 1) ^ m := fun m => by
      rw [mul_assoc, ← ((show Commute e (X (q + 1)) from h.dot_idem _ hq).pow_right m).eq,
        ← mul_assoc, hM]
    have e1 : M * X (q + 1) ^ c * (X (q + 1) * T q) =
        M * X (q + 1) ^ c * T q * X q - M * X (q + 1) ^ c := by
      have e2 : M * X (q + 1) ^ c * (e * (T q * X q)) =
          M * X (q + 1) ^ c * (e * (X (q + 1) * T q + 1)) := by
        rw [h.cross_dot_lo q hq]
      rw [← mul_assoc, hC, ← mul_assoc _ e, hC, mul_add, mul_one] at e2
      rw [eq_sub_iff_add_eq, ← e2, mul_assoc _ (T q)]
    rw [pow_succ, ← mul_assoc, mul_assoc _ (X (q + 1)), e1, ih, Finset.sum_range_succ,
      Finset.sum_mul]
    simp only [add_tsub_cancel_right, Nat.sub_self, pow_zero, mul_neg, mul_one, sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    rw [neg_mul, mul_assoc, ← pow_succ, show c - 1 - a + 1 = c - a by omega]

/-- An element fixed on the left by `e` and killed there by a crossing, preceded by the crossing
and dots on the lower strand, is a sum of dots on the two strands, of one degree less. -/
theorem cross_mul_dot_pow_mul (h : IsNilHeckeAt e X T n) {q : ℕ} (hq : q + 1 < n) {N : A}
    (hN : e * N = N) (hT : T q * N = 0) (c : ℕ) :
    T q * (X q ^ c * N) = ∑ b ∈ Finset.range c, X (q + 1) ^ (c - 1 - b) * (X q ^ b * N) := by
  induction c with
  | zero => simp [hT]
  | succ c ih =>
    have hC : e * (X q ^ c * N) = X q ^ c * N := by
      rw [((show Commute e (X q) from h.dot_idem _ (by omega)).pow_right c).left_comm, hN]
    have e1 : T q * (X q * (X q ^ c * N)) =
        X (q + 1) * (T q * (X q ^ c * N)) + X q ^ c * N := by
      have e2 : e * (T q * X q) * (X q ^ c * N) = e * (X (q + 1) * T q + 1) * (X q ^ c * N) := by
        rw [h.cross_dot_lo q hq]
      have cl : Commute e (T q * X q) :=
        (show Commute e (T q) from h.cross_idem _ hq).mul_right (h.dot_idem _ (by omega))
      have cr : Commute e (X (q + 1) * T q + 1) :=
        ((show Commute e (X (q + 1)) from h.dot_idem _ hq).mul_right (h.cross_idem _ hq)).add_right
          (Commute.one_right e)
      rw [cl.eq, cr.eq, mul_assoc, mul_assoc _ e, hC, add_mul, one_mul] at e2
      simpa only [mul_assoc] using e2
    rw [pow_succ', mul_assoc, e1, ih, Finset.sum_range_succ, Finset.mul_sum]
    simp only [add_tsub_cancel_right, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.1 hb
    rw [← mul_assoc, ← pow_succ', show c - 1 - b + 1 = c - b by omega]

/-- Fewer than `q` dots on the strand `q` before it is dragged to the front vanish after an element
killed by the crossings. -/
theorem mul_dot_pow_mul_nilCyc_eq_zero (h : IsNilHeckeAt e X T n) {q : ℕ} (hq : q < n) {M : A}
    (hM : M * e = M) (hT : ∀ a, a < q → M * T a = 0) {c : ℕ} (hc : c < q) :
    M * X q ^ c * nilCyc T q = 0 := by
  induction q generalizing M c with
  | zero => omega
  | succ q ih =>
    rw [nilCyc_succ, ← mul_assoc, mul_dot_pow_mul_cross h hq hM (hT q (by omega)),
      Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    rw [mul_neg, neg_mul, ih (by omega) ?_ ?_ (by omega), neg_zero]
    · rw [mul_assoc, ← ((show Commute e (X (q + 1)) from h.dot_idem _ hq).pow_right a).eq,
        ← mul_assoc, hM]
    · intro b hb
      rw [mul_assoc, ← ((show Commute (T b) (X (q + 1)) from
        h.cross_dot b (q + 1) (by omega) hq (by omega) (by omega)).pow_right a).eq, ← mul_assoc,
        hT b (by omega), zero_mul]

/-- Fewer than `q` dots on the first strand after it is dragged to the place `q` vanish before an
element killed by the crossings. -/
theorem nilCyc_mul_dot_pow_mul_eq_zero (h : IsNilHeckeAt e X T n) {q : ℕ} (o : ℕ)
    (hq : o + q < n) {N : A} (hN : e * N = N) (hT : ∀ a, a < q → T (o + a) * N = 0) {c : ℕ}
    (hc : c < q) :
    nilCyc (fun a => T (o + a)) q * (X o ^ c * N) = 0 := by
  induction q generalizing N c o with
  | zero => omega
  | succ q ih =>
    have hs : nilCyc (fun a => T (o + a)) (q + 1) =
        nilCyc (fun a => T (o + 1 + a)) q * T o := by
      clear ih hq hN hT hc
      induction q with
      | zero => simp [nilCyc]
      | succ q ihq =>
        rw [nilCyc_succ, ihq, nilCyc_succ, mul_assoc, show o + (q + 1) = o + 1 + q by omega]
    rw [hs, mul_assoc, cross_mul_dot_pow_mul h (by omega) hN (by simpa using hT 0 (by omega)),
      Finset.mul_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := Finset.mem_range.1 hb
    refine ih (o + 1) (by omega) ?_ ?_ (by omega)
    · rw [((show Commute e (X o) from h.dot_idem _ (by omega)).pow_right b).left_comm, hN]
    · intro a ha
      rw [((show Commute (T (o + 1 + a)) (X o) from
        h.cross_dot (o + 1 + a) o (by omega) (by omega) (by omega) (by omega)).pow_right
          b).left_comm, show o + 1 + a = o + (a + 1) by omega, hT (a + 1) (by omega), mul_zero]

/-- Exactly `q` dots on the first strand after it is dragged to the place `q` act as the identity
on an element killed by the crossings. -/
theorem nilCyc_mul_dot_pow_mul_self (h : IsNilHeckeAt e X T n) {q : ℕ} (o : ℕ)
    (hq : o + q < n) {N : A} (hN : e * N = N) (hT : ∀ a, a < q → T (o + a) * N = 0) :
    nilCyc (fun a => T (o + a)) q * (X o ^ q * N) = N := by
  induction q generalizing N o with
  | zero => simp [nilCyc]
  | succ q ih =>
    have hs : nilCyc (fun a => T (o + a)) (q + 1) =
        nilCyc (fun a => T (o + 1 + a)) q * T o := by
      clear ih hq hN hT
      induction q with
      | zero => simp [nilCyc]
      | succ q ihq =>
        rw [nilCyc_succ, ihq, nilCyc_succ, mul_assoc, show o + (q + 1) = o + 1 + q by omega]
    have hT' : ∀ b, ∀ a < q, T (o + 1 + a) * (X o ^ b * N) = 0 := fun b a ha => by
      rw [((show Commute (T (o + 1 + a)) (X o) from
        h.cross_dot (o + 1 + a) o (by omega) (by omega) (by omega) (by omega)).pow_right
          b).left_comm, show o + 1 + a = o + (a + 1) by omega, hT (a + 1) (by omega), mul_zero]
    have hN' : ∀ b, e * (X o ^ b * N) = X o ^ b * N := fun b => by
      rw [((show Commute e (X o) from h.dot_idem _ (by omega)).pow_right b).left_comm, hN]
    rw [hs, mul_assoc, cross_mul_dot_pow_mul h (by omega) hN (by simpa using hT 0 (by omega)),
      Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.sum_eq_zero, zero_add]
    · simpa using ih (o + 1) (by omega) hN fun a ha => by simpa using hT' 0 a ha
    · intro b hb
      have := Finset.mem_range.1 hb
      exact nilCyc_mul_dot_pow_mul_eq_zero h (o + 1) (by omega) (hN' _) (hT' _) (by omega)

/-- Let `Y` be killed by the crossings and let `M` pass the dots of all strands but the first and
give zero with fewer than `s` dots on it before `Y`.  Then dragging the strand `q` to the front
after at most `q + s` dots on it leaves `(-1) ^ q` times `s` dots on the first strand for `q + s`
dots, and zero for fewer. -/
theorem mul_nilCycUp_mul_dot_pow_mul (h : IsNilHeckeAt e X T n) {q s : ℕ} (hq : q < n)
    {M : A} {X' : ℕ → A} (hM : ∀ a, 1 ≤ a → a ≤ q → M * X a = X' a * M) {Y : A} (hY : e * Y = Y)
    (hT : ∀ a, a < q → T a * Y = 0) (hK : ∀ c < s, M * (X 0 ^ c * Y) = 0) {m : ℕ}
    (hm : m ≤ q + s) :
    M * (nilCycUp T q * (X q ^ m * Y)) =
      if m = q + s then ((-1 : ℤ) ^ q) • (M * (X 0 ^ s * Y)) else 0 := by
  induction q generalizing Y m with
  | zero =>
    simp only [zero_add] at hm ⊢
    rcases hm.lt_or_eq with hlt | rfl
    · rw [if_neg hlt.ne]
      simpa [nilCycUp] using hK m hlt
    · simp [nilCycUp]
  | succ q ih =>
    have hq1 : Commute e (X (q + 1)) := h.dot_idem _ hq
    have step : ∀ m, T q * (X (q + 1) ^ m * Y) =
        -∑ a ∈ Finset.range m, X q ^ a * (X (q + 1) ^ (m - 1 - a) * Y) := by
      intro m
      induction m with
      | zero => simpa using hT q (by omega)
      | succ m ihm =>
        have hC : e * (X (q + 1) ^ m * Y) = X (q + 1) ^ m * Y := by
          rw [(hq1.pow_right m).left_comm, hY]
        have e1 : T q * (X (q + 1) * (X (q + 1) ^ m * Y)) =
            X q * (T q * (X (q + 1) ^ m * Y)) - X (q + 1) ^ m * Y := by
          have e2 : e * (X q * T q) * (X (q + 1) ^ m * Y) =
              e * (T q * X (q + 1) + 1) * (X (q + 1) ^ m * Y) := by
            rw [h.dot_cross_lo q hq]
          have cl : Commute e (X q * T q) :=
            (show Commute e (X q) from h.dot_idem _ (by omega)).mul_right (h.cross_idem _ hq)
          have cr : Commute e (T q * X (q + 1) + 1) :=
            ((show Commute e (T q) from h.cross_idem _ hq).mul_right hq1).add_right
              (Commute.one_right e)
          rw [cl.eq, cr.eq, mul_assoc, mul_assoc _ e, hC, add_mul, one_mul] at e2
          rw [eq_sub_iff_add_eq]
          simpa only [mul_assoc] using e2.symm
        rw [pow_succ', mul_assoc, e1, ihm, mul_neg, Finset.mul_sum, Finset.sum_range_succ']
        simp [pow_succ', mul_assoc, sub_eq_add_neg, add_comm,
          show ∀ a, m - 1 - a = m - (1 + a) from fun a => by omega]
    have hterm : ∀ b a, a + b < q + 1 + s → M * (nilCycUp T q * (X q ^ a * (X (q + 1) ^ b * Y))) =
        if a = q + s then ((-1 : ℤ) ^ q) • (M * (X 0 ^ s * (X (q + 1) ^ b * Y))) else 0 := by
      intro b a hab
      refine ih (by omega) (fun a h1 h2 => hM a h1 (by omega)) ?_ (fun x hx => ?_)
        (fun x hx => ?_) (by omega)
      · rw [(hq1.pow_right b).left_comm, hY]
      · rw [((show Commute (T x) (X (q + 1)) from
          h.cross_dot x (q + 1) (by omega) hq (by omega) (by omega)).pow_right b).left_comm,
          hT x (by omega), mul_zero]
      · have hMb : M * X (q + 1) ^ b = X' (q + 1) ^ b * M :=
          (show SemiconjBy M (X (q + 1)) (X' (q + 1)) from hM _ (by omega) le_rfl).pow_right b
        have hcx : Commute (X 0) (X (q + 1)) := h.dot_comm 0 (q + 1) (by omega) hq
        rw [(hcx.pow_pow x b).left_comm, ← mul_assoc, hMb, mul_assoc, hK x hx, mul_zero]
    have hs : nilCycUp T (q + 1) = nilCycUp T q * T q := nilCycUp_succ _ _
    rw [hs, mul_assoc, step m, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
    rcases hm.lt_or_eq with hlt | rfl
    · rw [if_neg hlt.ne, Finset.sum_eq_zero, neg_zero]
      intro a ha
      have := Finset.mem_range.1 ha
      rw [hterm _ a (by omega), if_neg (by omega)]
    · rw [if_pos rfl, show q + 1 + s = q + s + 1 by omega, Finset.sum_range_succ,
        Finset.sum_eq_zero, zero_add, hterm _ (q + s) (by omega), if_pos rfl]
      · simp [pow_succ']
      · intro a ha
        have := Finset.mem_range.1 ha
        rw [hterm _ a (by omega), if_neg (by omega)]

end FoamCat

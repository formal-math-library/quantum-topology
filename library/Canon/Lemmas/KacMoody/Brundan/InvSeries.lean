/-
The inverse power series used for the fake bubbles: compatibility with homomorphisms,
two-sidedness, orthogonality.
-/
import Canon.Lemmas.KacMoody.SameColour
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The inverse power series of the fake bubbles

The coefficients `KacMoody.invSeries k c q (j + 1) j` are defined by the recursion
`p_0 = c`, `p_j = -c ∑_{a < j} p_a q_{j-a}`, which makes `p` a left inverse of the power
series `c⁻¹ + ∑_{b ≥ 1} q_b t^b` over a possibly noncommutative ring. This file shows:

* `KacMoody.map_invSeries`: algebra homomorphisms commute with `KacMoody.invSeries`;
* `KacMoody.commute_invSeries`: an element commuting with all `q_b` commutes with the
  coefficients;
* `KacMoody.invSeries_succ_self_right`: the coefficients also satisfy the recursion with the
  products in the other order, `p_j = -c ∑_{a < j} q_{j-a} p_a`, because a power series with
  invertible constant term has a two-sided inverse;
* `KacMoody.sum_invSeries_mul_eq_ite`, `KacMoody.sum_mul_invSeries_eq_ite`: for a family `β`
  with `β m = 0` for `m < d - 1` and `β (d - 1) = c e`, where `e` is a right (left) unit for
  all `β m`, the coefficients `p_f` of the inverse of `∑_b β (d - 1 + b) t^b` satisfy
  `∑_{f < d - t} p_f β (d - 1 - t - f + s) = δ_{ts} e` (and the same with the products in the
  other order).
-/

namespace KacMoody

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- Algebra homomorphisms commute with the inverse power series `KacMoody.invSeries`. -/
theorem map_invSeries {B' : Type*} [Ring B'] [Algebra k B'] (φ : B →ₐ[k] B') (c : k)
    (q : ℕ → B) (n a : ℕ) :
    φ (invSeries k c q n a) = invSeries k c (fun b => φ (q b)) n a := by
  induction n generalizing a with
  | zero => exact map_zero φ
  | succ n ih =>
    rw [invSeries_succ, invSeries_succ]
    by_cases ha : a = n
    · subst ha
      rw [Function.update_self, Function.update_self]
      split_ifs with h0
      · exact φ.commutes c
      · rw [map_neg, map_smul, map_sum]
        simp only [map_mul, ih]
    · rw [Function.update_of_ne ha, Function.update_of_ne ha]
      exact ih a

/-- An element that commutes with all `q b` commutes with the coefficients of the inverse power
series `KacMoody.invSeries`. -/
theorem commute_invSeries {D : B} (c : k) {q : ℕ → B} (hD : ∀ b, Commute D (q b)) (n a : ℕ) :
    Commute D (invSeries k c q n a) := by
  induction n generalizing a with
  | zero => exact Commute.zero_right D
  | succ n ih =>
    rw [invSeries_succ]
    by_cases ha : a = n
    · subst ha
      rw [Function.update_self]
      split_ifs with h0
      · exact (Algebra.commutes c D).symm
      · exact ((Commute.sum_right _ _ _ fun b _ => (ih b).mul_right (hD _)).smul_right c).neg_right
    · rw [Function.update_of_ne ha]
      exact ih a

/-- The coefficients of the inverse power series `KacMoody.invSeries` also satisfy the
recursion with the products in the other order: `p_j = -c' ∑_{a < j} q_{j-a} p_a` for `j ≥ 1`,
when the constant term `c'` is invertible. -/
theorem invSeries_succ_self_right (c c' : k) (hcc' : c * c' = 1) (q : ℕ → B) {j : ℕ}
    (hj : j ≠ 0) :
    invSeries k c' q (j + 1) j =
      -(c' • ∑ a ∈ Finset.range j, q (j - a) * invSeries k c' q (a + 1) a) := by
  let p : ℕ → B := fun n => invSeries k c' q (n + 1) n
  let S : PowerSeries B := PowerSeries.mk p
  let T : PowerSeries B := PowerSeries.mk fun b => if b = 0 then algebraMap k B c else q b
  have hc : algebraMap k B c * algebraMap k B c' = 1 := by
    rw [← map_mul, hcc', map_one]
  have hc' : algebraMap k B c' * algebraMap k B c = 1 := by
    rw [← map_mul, mul_comm, hcc', map_one]
  have hST : S * T = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [S, T, PowerSeries.coeff_mk, Nat.sub_self, if_true]
    have e : ∀ a ∈ Finset.range n, p a * (if n - a = 0 then algebraMap k B c else q (n - a)) =
        p a * q (n - a) := fun a ha => by
      rw [if_neg (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 ha))]
    rw [Finset.sum_congr rfl e]
    by_cases hn : n = 0
    · subst hn
      rw [Finset.sum_range_zero, zero_add, if_pos rfl]
      show invSeries k c' q 1 0 * _ = 1
      rw [invSeries_one_zero, hc']
    · rw [if_neg hn]
      show _ + invSeries k c' q (n + 1) n * _ = 0
      rw [invSeries_succ_self k c' q hn, neg_mul, smul_mul_assoc, ← Algebra.commutes,
        ← Algebra.smul_def, smul_smul, mul_comm c' c, hcc', one_smul]
      exact add_neg_cancel _
  let u : Bˣ := ⟨algebraMap k B c, algebraMap k B c', hc, hc'⟩
  have hT : PowerSeries.constantCoeff T = (u : B) := rfl
  have hS : S = PowerSeries.invOfUnit T u :=
    left_inv_eq_right_inv hST (PowerSeries.mul_invOfUnit T u hT)
  have hTS : T * S = 1 := by
    rw [hS]
    exact PowerSeries.mul_invOfUnit T u hT
  have h1 := congrArg (PowerSeries.coeff j) hTS
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg hj,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h1
  simp only [S, T, PowerSeries.coeff_mk, if_true, Nat.sub_zero, Nat.succ_ne_zero, if_false] at h1
  have h2 : ∑ a ∈ Finset.range j, q (a + 1) * p (j - (a + 1)) =
      ∑ a ∈ Finset.range j, q (j - a) * p a := by
    rw [← Finset.sum_range_reflect (fun a => q (j - a) * p a) j]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < j := Finset.mem_range.1 ha
    rw [show j - (j - 1 - a) = a + 1 by omega, show j - (a + 1) = j - 1 - a by omega]
  rw [h2, ← Algebra.smul_def] at h1
  have h3 : c • p j = -∑ a ∈ Finset.range j, q (j - a) * p a := eq_neg_of_add_eq_zero_right h1
  have h4 : p j = c' • (c • p j) := by
    rw [smul_smul, mul_comm, hcc', one_smul]
  show p j = _
  rw [h4, h3, smul_neg]

/-- Orthogonality of the inverse power series, products on the right: let `β m = 0` for
`m < d - 1` and `β (d - 1) = c e`, where `β m e = β m` for all `m`, and let `c c' = 1`. Then
the coefficients `p_f` of the power series with constant term `c'` inverse to
`∑_b β (d - 1 + b) t^b` satisfy `∑_{f < d - t} p_f β (d - 1 - t - f + s) = δ_{ts} e` for
`t, s < d`. -/
theorem sum_invSeries_mul_eq_ite (β : ℕ → B) (e : B) (d : ℕ) (c c' : k) (hcc' : c * c' = 1)
    (hβ0 : ∀ m, m + 1 < d → β m = 0) (hβ1 : 0 < d → β (d - 1) = c • e)
    (hβe : ∀ m, β m * e = β m) {t s : ℕ} (ht : t < d) (hs : s < d) :
    ∑ f ∈ Finset.range (d - t),
        invSeries k c' (fun b => β (d - 1 + b)) (f + 1) f * β (d - 1 - t - f + s) =
      if t = s then e else 0 := by
  rcases Nat.lt_trichotomy s t with hst | rfl | hst
  · rw [if_neg (Nat.ne_of_gt hst)]
    refine Finset.sum_eq_zero fun f hf => ?_
    have hf' : f < d - t := Finset.mem_range.1 hf
    rw [hβ0 _ (by omega), mul_zero]
  · rw [if_pos rfl, Finset.sum_eq_single 0]
    · have h1 : d - 1 - s - 0 + s = d - 1 := by omega
      rw [h1, invSeries_one_zero, hβ1 (by omega), ← Algebra.smul_def, smul_smul, mul_comm, hcc',
        one_smul]
    · intro f hf hf0
      have hf' : f < d - s := Finset.mem_range.1 hf
      rw [hβ0 _ (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [if_neg (Nat.ne_of_lt hst)]
    have hsub : Finset.range (s - t + 1) ⊆ Finset.range (d - t) :=
      Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset hsub (fun f hf hf' => by
      have h1 : f < d - t := Finset.mem_range.1 hf
      have h2 : ¬ f < s - t + 1 := fun h => hf' (Finset.mem_range.2 h)
      rw [hβ0 _ (by omega), mul_zero]), Finset.sum_range_succ]
    have h3 : d - 1 - t - (s - t) + s = d - 1 := by omega
    have h4 : ∑ f ∈ Finset.range (s - t),
        invSeries k c' (fun b => β (d - 1 + b)) (f + 1) f * β (d - 1 - t - f + s) =
        ∑ a ∈ Finset.range (s - t),
          invSeries k c' (fun b => β (d - 1 + b)) (a + 1) a * β (d - 1 + (s - t - a)) :=
      Finset.sum_congr rfl fun f hf => by
        have h1 : f < s - t := Finset.mem_range.1 hf
        have h5 : d - 1 - t - f + s = d - 1 + (s - t - f) := by omega
        rw [h5]
    have h6 : invSeries k c' (fun b => β (d - 1 + b)) (s - t + 1) (s - t) * e =
        invSeries k c' (fun b => β (d - 1 + b)) (s - t + 1) (s - t) := by
      rw [invSeries_succ_self k c' _ (by omega : s - t ≠ 0), neg_mul, smul_mul_assoc,
        Finset.sum_mul]
      simp only [mul_assoc, hβe]
    rw [h3, h4, hβ1 (by omega), mul_smul_comm, h6]
    conv_lhs =>
      rw [invSeries_succ_self k c' _ (by omega : s - t ≠ 0)]
    rw [smul_neg, smul_smul, hcc', one_smul, add_neg_cancel]

/-- Orthogonality of the inverse power series, products on the left: let `β m = 0` for
`m < d - 1` and `β (d - 1) = c e`, where `e β m = β m` for all `m`, and let `c c' = 1`. Then
the coefficients `p_f` of the power series with constant term `c'` inverse to
`∑_b β (d - 1 + b) t^b` satisfy `∑_{f < d - t} β (d - 1 - t - f + s) p_f = δ_{ts} e` for
`t, s < d`. -/
theorem sum_mul_invSeries_eq_ite (β : ℕ → B) (e : B) (d : ℕ) (c c' : k) (hcc' : c * c' = 1)
    (hβ0 : ∀ m, m + 1 < d → β m = 0) (hβ1 : 0 < d → β (d - 1) = c • e)
    (heβ : ∀ m, e * β m = β m) {t s : ℕ} (ht : t < d) (hs : s < d) :
    ∑ f ∈ Finset.range (d - t),
        β (d - 1 - t - f + s) * invSeries k c' (fun b => β (d - 1 + b)) (f + 1) f =
      if t = s then e else 0 := by
  rcases Nat.lt_trichotomy s t with hst | rfl | hst
  · rw [if_neg (Nat.ne_of_gt hst)]
    refine Finset.sum_eq_zero fun f hf => ?_
    have hf' : f < d - t := Finset.mem_range.1 hf
    rw [hβ0 _ (by omega), zero_mul]
  · rw [if_pos rfl, Finset.sum_eq_single 0]
    · have h1 : d - 1 - s - 0 + s = d - 1 := by omega
      rw [h1, invSeries_one_zero, hβ1 (by omega), ← Algebra.commutes, ← Algebra.smul_def,
        smul_smul, mul_comm, hcc', one_smul]
    · intro f hf hf0
      have hf' : f < d - s := Finset.mem_range.1 hf
      rw [hβ0 _ (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [if_neg (Nat.ne_of_lt hst)]
    have hsub : Finset.range (s - t + 1) ⊆ Finset.range (d - t) :=
      Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset hsub (fun f hf hf' => by
      have h1 : f < d - t := Finset.mem_range.1 hf
      have h2 : ¬ f < s - t + 1 := fun h => hf' (Finset.mem_range.2 h)
      rw [hβ0 _ (by omega), zero_mul]), Finset.sum_range_succ]
    have h3 : d - 1 - t - (s - t) + s = d - 1 := by omega
    have h4 : ∑ f ∈ Finset.range (s - t),
        β (d - 1 - t - f + s) * invSeries k c' (fun b => β (d - 1 + b)) (f + 1) f =
        ∑ a ∈ Finset.range (s - t),
          β (d - 1 + (s - t - a)) * invSeries k c' (fun b => β (d - 1 + b)) (a + 1) a :=
      Finset.sum_congr rfl fun f hf => by
        have h1 : f < s - t := Finset.mem_range.1 hf
        have h5 : d - 1 - t - f + s = d - 1 + (s - t - f) := by omega
        rw [h5]
    have h6 : e * invSeries k c' (fun b => β (d - 1 + b)) (s - t + 1) (s - t) =
        invSeries k c' (fun b => β (d - 1 + b)) (s - t + 1) (s - t) := by
      rw [invSeries_succ_self_right c c' hcc' _ (by omega : s - t ≠ 0), mul_neg, mul_smul_comm,
        Finset.mul_sum]
      simp only [← mul_assoc, heβ]
    rw [h3, h4, hβ1 (by omega), smul_mul_assoc, h6]
    conv_lhs =>
      rw [invSeries_succ_self_right c c' hcc' _ (by omega : s - t ≠ 0)]
    rw [smul_neg, smul_smul, hcc', one_smul, add_neg_cancel]

end KacMoody

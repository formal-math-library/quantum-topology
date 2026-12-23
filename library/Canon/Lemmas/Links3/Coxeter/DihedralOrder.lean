import Canon.GroupTheory.Coxeter.Exchange
import Canon.Lemmas.Coxeter.GeometricLiftable

/-!
# The order of a product of two simple reflections

In a Coxeter group with matrix `M` the product of the simple reflections `s_i` and `s_j` has order
exactly `M i j`, by the geometric representation. So an alternating word in `i` and `j` is reduced
as long as it has at most `M i j` letters.

* `Published3.Coxeter.simple_injective`: distinct indices have distinct simple reflections.
* `Published3.Coxeter.simple_mul_simple_pow_eq_one_iff`: the order of `s_i s_j`.
* `Published3.Coxeter.isReduced_of_nodup_rightInvSeq`: a word without a repeated right inversion is
  reduced.
* `Published3.Coxeter.isReduced_alternatingWord`: short alternating words are reduced.
-/

namespace Published3.Coxeter

open CoxeterSystem CoxeterSimple Real

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Distinct indices have distinct simple reflections. -/
theorem simple_injective : Function.Injective cs.simple := fun i j h =>
  refl_injective M (by rw [← geomRep_simple M cs i, ← geomRep_simple M cs j, h])

/-- The reflection `σ_i` in the plane of `e_i` and `e_j`. -/
theorem refl_apply_fst {i j : B} (x y : ℝ) :
    refl M i (x • Finsupp.single i 1 + y • Finsupp.single j 1) =
      (-x - 2 * coeff M i j * y) • Finsupp.single i 1 + y • Finsupp.single j 1 := by
  simp only [CoxeterSimple.refl, Module.reflection_apply, map_add, map_smul, form_single_self, form_single]
  module

/-- The reflection `σ_j` in the plane of `e_i` and `e_j`. -/
theorem refl_apply_snd {i j : B} (x y : ℝ) :
    refl M j (x • Finsupp.single i 1 + y • Finsupp.single j 1) =
      x • Finsupp.single i 1 + (-y - 2 * coeff M i j * x) • Finsupp.single j 1 := by
  simp only [CoxeterSimple.refl, Module.reflection_apply, map_add, map_smul, form_single_self, form_single,
    coeff_symm M j i]
  module

/-- The powers of the rotation `σ_i σ_j` by the angle `2θ`, where `θ = π / M i j`. -/
theorem sin_smul_refl_mul_refl_pow (i j : B) (k : ℕ) :
    sin (π / M i j) • ((refl M i * refl M j) ^ k) (Finsupp.single i 1) =
      sin ((2 * k + 1) * (π / M i j)) • Finsupp.single i 1 +
        sin (2 * k * (π / M i j)) • Finsupp.single j 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set θ := π / M i j with hθ
    have hc : coeff M i j = -cos θ := by rw [coeff]
    rw [pow_succ', LinearEquiv.mul_apply, ← map_smul, ih, LinearEquiv.mul_apply, refl_apply_snd,
      refl_apply_fst, hc]
    have h1 : -sin (2 * k * θ) - 2 * -cos θ * sin ((2 * k + 1) * θ) =
        sin (2 * (k + 1 : ℕ) * θ) := by
      have e1 : (2 * (k + 1 : ℕ) : ℝ) * θ = (2 * k + 1) * θ + θ := by push_cast; ring
      have e2 : 2 * (k : ℝ) * θ = (2 * k + 1) * θ - θ := by ring
      rw [e1, e2, sin_add, sin_sub]
      ring
    have h2 : -sin ((2 * k + 1) * θ) - 2 * -cos θ * sin (2 * (k + 1 : ℕ) * θ) =
        sin ((2 * (k + 1 : ℕ) + 1) * θ) := by
      have e1 : (2 * (k + 1 : ℕ) + 1 : ℝ) * θ = (2 * (k + 1 : ℕ)) * θ + θ := by ring
      have e2 : (2 * (k : ℝ) + 1) * θ = (2 * (k + 1 : ℕ)) * θ - θ := by push_cast; ring
      rw [e1, e2, sin_add, sin_sub]
      ring
    rw [h1, h2]

/-- The powers of the unipotent `σ_i σ_j`, for an infinite bond. -/
theorem refl_mul_refl_pow_of_eq_zero {i j : B} (h : M i j = 0) (k : ℕ) :
    ((refl M i * refl M j) ^ k) (Finsupp.single i 1) =
      (2 * k + 1 : ℝ) • Finsupp.single i 1 + (2 * k : ℝ) • Finsupp.single j 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : coeff M i j = -1 := by simp [coeff, h]
    rw [pow_succ', LinearEquiv.mul_apply, ih, LinearEquiv.mul_apply, refl_apply_snd,
      refl_apply_fst, hc]
    push_cast
    module

/-- The product of the simple reflections `s_i` and `s_j` has order exactly `M i j`. -/
theorem simple_mul_simple_pow_eq_one_iff (i j : B) (k : ℕ) :
    (cs.simple i * cs.simple j) ^ k = 1 ↔ M i j ∣ k := by
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => by rw [hn, pow_mul, cs.simple_mul_simple_pow, one_pow]⟩
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hr : (refl M i * refl M j) ^ k = 1 := by
    rw [← geomRep_simple M cs i, ← geomRep_simple M cs j, ← map_mul, ← map_pow, h, map_one]
  by_cases h0 : M i j = 0
  · have h1 := congrArg (fun v => v j) (refl_mul_refl_pow_of_eq_zero h0 k)
    rw [hr] at h1
    simp [hij.symm] at h1
    rw [h0, h1]
  have hm : (2 : ℝ) ≤ M i j := by
    have := M.off_diagonal i j hij
    exact_mod_cast (by omega : 2 ≤ M i j)
  set θ := π / M i j with hθ
  have hs : 0 < sin θ := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [hθ, div_lt_iff₀ (by linarith)]
    nlinarith [pi_pos]
  have h1 := sin_smul_refl_mul_refl_pow (M := M) i j k
  rw [hr, ← hθ] at h1
  have h2 := congrArg (fun v => v j) h1
  have h3 := congrArg (fun v => v i) h1
  simp [hij, hij.symm] at h2 h3
  have h4 : cos (2 * k * θ) = 1 := by
    have e : (2 * (k : ℝ) + 1) * θ = 2 * k * θ + θ := by ring
    rw [e, sin_add, ← h2, zero_mul, zero_add] at h3
    exact mul_right_cancel₀ hs.ne' (by rw [one_mul]; exact h3.symm)
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h4
  have h5 : (k : ℝ) = M i j * n := by
    rw [hθ] at hn
    field_simp at hn
    linarith
  have h6 : (k : ℤ) = M i j * n := by exact_mod_cast h5
  exact Int.natCast_dvd_natCast.1 ⟨n, h6⟩

/-- A word whose right inversions are pairwise distinct is reduced. -/
theorem isReduced_of_nodup_rightInvSeq {ω : List B} (h : (cs.rightInvSeq ω).Nodup) :
    cs.IsReduced ω := by
  induction ω with
  | nil => simp [CoxeterSystem.IsReduced]
  | cons i ω ih =>
    rw [rightInvSeq, List.nodup_cons] at h
    have hω := ih h.2
    have hd : ¬cs.IsLeftDescent (cs.wordProd ω) i := fun hd => h.1 <| by
      refine cs.mem_rightInvSeq_of_isRightInversion ⟨⟨(cs.wordProd ω)⁻¹, i, by simp⟩, ?_⟩
      simpa [mul_assoc, CoxeterSystem.IsLeftDescent] using hd
    rw [cs.not_isLeftDescent_iff] at hd
    rw [CoxeterSystem.IsReduced, wordProd_cons, hd, hω.eq, List.length_cons]

/-- The right inversions of an alternating word ending with `j`. -/
theorem rightInvSeq_alternatingWord (i j : B) (k : ℕ) :
    cs.rightInvSeq (alternatingWord i j k) =
      ((List.range k).map fun l => (cs.simple j * cs.simple i) ^ l * cs.simple j).reverse := by
  induction k with
  | zero => simp [alternatingWord]
  | succ k ih =>
    rw [alternatingWord_succ', rightInvSeq, ih, List.range_succ, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    congr 1
    have hji : (cs.simple i * cs.simple j)⁻¹ = cs.simple j * cs.simple i := by simp
    have hcomm : ∀ n : ℕ, cs.simple j * (cs.simple i * cs.simple j) ^ n =
        (cs.simple j * cs.simple i) ^ n * cs.simple j := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, pow_succ, mul_assoc, mul_assoc, mul_assoc]
    rw [prod_alternatingWord_eq_mul_pow]
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [if_pos (even_two_mul n), if_pos (even_two_mul n), one_mul,
        Nat.mul_div_cancel_left n two_pos, ← inv_pow, hji, mul_assoc, hcomm, ← mul_assoc, ← pow_add,
        two_mul]
    · have hodd : ¬Even (2 * n + 1) := by simp
      rw [if_neg hodd, if_neg hodd, show (2 * n + 1) / 2 = n by omega, mul_inv_rev, ← inv_pow, hji,
        cs.inv_simple, mul_assoc _ (cs.simple j) (cs.simple i), mul_assoc _ _ (_ * _), hcomm,
        ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_add]
      congr 2
      omega

/-- An alternating word in `i` and `j` with at most `M i j` letters is reduced; every alternating
word is, when `M i j` is infinite. -/
theorem isReduced_alternatingWord {i j : B} {k : ℕ} (h : M i j = 0 ∨ k ≤ M i j) :
    cs.IsReduced (alternatingWord i j k) := by
  refine isReduced_of_nodup_rightInvSeq cs ?_
  rw [rightInvSeq_alternatingWord, List.nodup_reverse]
  have key : ∀ a b : ℕ, a ≤ b → b < k → (cs.simple j * cs.simple i) ^ a * cs.simple j =
      (cs.simple j * cs.simple i) ^ b * cs.simple j → a = b := fun a b hab hb he => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 := mul_right_cancel he
    rw [pow_add, left_eq_mul, simple_mul_simple_pow_eq_one_iff, M.symmetric j i] at h1
    rcases h with h | h
    · rw [h, zero_dvd_iff] at h1
      omega
    · have := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      omega
  refine List.Nodup.map_on (fun a ha b hb he => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  rcases le_total a b with hab | hab
  · exact key a b hab hb he
  · exact (key b a hab ha he.symm).symm

end Published3.Coxeter

import Canon.Published3.Cluster.TropicalValue
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Group.MinMax

/-!
# The rules of tropical values

A positive rational function has at most one tropical value at a point, and the values of products,
sums and inverses are the sums, the minima and the negatives of the values.
-/

namespace Published3.Cluster

open Finset MvPolynomial

variable {ι k : Type*} {n : ι → ℤ}

/-- The least weight of a monomial of a product of polynomials with non-negative coefficients is the
sum of the least weights. -/
theorem isLeast_weight_mul {P Q : MvPolynomial ι ℕ} {p q : ℤ}
    (hp : IsLeast {w | ∃ a ∈ P.support, w = Finsupp.weight n a} p)
    (hq : IsLeast {w | ∃ a ∈ Q.support, w = Finsupp.weight n a} q) :
    IsLeast {w | ∃ a ∈ (P * Q).support, w = Finsupp.weight n a} (p + q) := by
  classical
  obtain ⟨⟨a, ha, rfl⟩, hp⟩ := hp
  obtain ⟨⟨b, hb, rfl⟩, hq⟩ := hq
  refine ⟨⟨a + b, ?_, (map_add _ _ _).symm⟩, ?_⟩
  · rw [mem_support_iff] at ha hb ⊢
    rw [coeff_mul]
    refine (sum_pos' (fun _ _ => Nat.zero_le _) ⟨(a, b), mem_antidiagonal.2 rfl, ?_⟩).ne'
    exact Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 (support_mul P Q hc)
    rw [map_add]
    exact add_le_add (hp ⟨x, hx, rfl⟩) (hq ⟨y, hy, rfl⟩)

/-- The least weight of a monomial of a sum of polynomials with non-negative coefficients is the
smaller of the least weights. -/
theorem isLeast_weight_add {P Q : MvPolynomial ι ℕ} {p q : ℤ}
    (hp : IsLeast {w | ∃ a ∈ P.support, w = Finsupp.weight n a} p)
    (hq : IsLeast {w | ∃ a ∈ Q.support, w = Finsupp.weight n a} q) :
    IsLeast {w | ∃ a ∈ (P + Q).support, w = Finsupp.weight n a} (min p q) := by
  have h : ∀ a, a ∈ (P + Q).support ↔ a ∈ P.support ∨ a ∈ Q.support := fun a => by
    simp only [mem_support_iff, coeff_add, ne_eq, Nat.add_eq_zero_iff, not_and_or]
  have e : {w | ∃ a ∈ (P + Q).support, w = Finsupp.weight n a} =
      {w | ∃ a ∈ P.support, w = Finsupp.weight n a} ∪
        {w | ∃ a ∈ Q.support, w = Finsupp.weight n a} := by
    ext w
    simp only [h, Set.mem_ofPred_eq, Set.mem_union, or_and_right, exists_or]
  exact e ▸ hp.union hq

/-- A non-zero polynomial has a monomial of least weight. -/
theorem exists_isLeast_weight {P : MvPolynomial ι ℕ} (hP : P ≠ 0) (n : ι → ℤ) :
    ∃ p, IsLeast {w | ∃ a ∈ P.support, w = Finsupp.weight n a} p := by
  obtain ⟨a, ha, h⟩ := P.support.exists_min_image (Finsupp.weight n) (support_nonempty.2 hP)
  exact ⟨_, ⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact h b hb⟩

variable [Field k] [CharZero k]

/-- The polynomials with non-negative integer coefficients as rational functions. -/
noncomputable def positivePolynomial (k : Type*) [Field k] :
    MvPolynomial ι ℕ →+* FractionRing (MvPolynomial ι k) :=
  (algebraMap _ _).comp (MvPolynomial.map (Nat.castRingHom k))

/-- Different polynomials give different rational functions. -/
theorem positivePolynomial_injective :
    Function.Injective (positivePolynomial k (ι := ι)) :=
  (IsFractionRing.injective (MvPolynomial ι k) (FractionRing (MvPolynomial ι k))).comp
    (map_injective (Nat.castRingHom k) Nat.cast_injective)

/-- A polynomial with a monomial gives a non-zero rational function. -/
theorem positivePolynomial_ne_zero {P : MvPolynomial ι ℕ} {p : ℤ}
    (hp : IsLeast {w | ∃ a ∈ P.support, w = Finsupp.weight n a} p) : positivePolynomial k P ≠ 0 := by
  obtain ⟨⟨a, ha, -⟩, -⟩ := hp
  intro h
  have h0 : P = 0 := positivePolynomial_injective (k := k) (h.trans (map_zero _).symm)
  simp [h0] at ha

namespace HasTropicalValue

variable {f g : FractionRing (MvPolynomial ι k)} {s t : ℤ}

/-- The value is unique. -/
theorem unique (h : HasTropicalValue n f t) (h' : HasTropicalValue n f s) : t = s := by
  obtain ⟨P, Q, p, q, hp, hq, rfl, rfl⟩ := h
  obtain ⟨P', Q', p', q', hp', hq', hf, rfl⟩ := h'
  have h1 : P * Q' = P' * Q := positivePolynomial_injective (k := k) (by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (positivePolynomial_ne_zero hq) (positivePolynomial_ne_zero hq')).1 hf)
  have h2 := (isLeast_weight_mul hp hq').unique (h1 ▸ isLeast_weight_mul hp' hq)
  omega

/-- The value of a product is the sum of the values. -/
theorem mul (h : HasTropicalValue n f t) (h' : HasTropicalValue n g s) :
    HasTropicalValue n (f * g) (t + s) := by
  obtain ⟨P, Q, p, q, hp, hq, rfl, rfl⟩ := h
  obtain ⟨P', Q', p', q', hp', hq', rfl, rfl⟩ := h'
  exact ⟨P * P', Q * Q', _, _, isLeast_weight_mul hp hp', isLeast_weight_mul hq hq',
    by simp [div_mul_div_comm], by ring⟩

/-- The value of the inverse is the negative of the value. -/
theorem inv (h : HasTropicalValue n f t) : HasTropicalValue n f⁻¹ (-t) := by
  obtain ⟨P, Q, p, q, hp, hq, rfl, rfl⟩ := h
  exact ⟨Q, P, _, _, hq, hp, inv_div _ _, by ring⟩

/-- The value of a sum is the smaller of the two values. -/
theorem add (h : HasTropicalValue n f t) (h' : HasTropicalValue n g s) :
    HasTropicalValue n (f + g) (min t s) := by
  obtain ⟨P, Q, p, q, hp, hq, rfl, rfl⟩ := h
  obtain ⟨P', Q', p', q', hp', hq', rfl, rfl⟩ := h'
  refine ⟨P * Q' + Q * P', Q * Q', _, _,
    isLeast_weight_add (isLeast_weight_mul hp hq') (isLeast_weight_mul hq hp'),
    isLeast_weight_mul hq hq', ?_, ?_⟩
  · refine (div_add_div _ _ (positivePolynomial_ne_zero hq) (positivePolynomial_ne_zero hq')).trans ?_
    simp
  · rw [← min_sub_sub_right]
    congr 1 <;> ring

/-- A positive rational function is not zero. -/
theorem ne_zero (h : HasTropicalValue n f t) : f ≠ 0 := by
  obtain ⟨P, Q, p, q, hp, hq, rfl, -⟩ := h
  exact div_ne_zero (positivePolynomial_ne_zero hp) (positivePolynomial_ne_zero hq)

end HasTropicalValue

/-- The value of a polynomial with non-negative integer coefficients is its least weight. -/
theorem hasTropicalValue_positivePolynomial {P : MvPolynomial ι ℕ} {p : ℤ}
    (hp : IsLeast {w | ∃ a ∈ P.support, w = Finsupp.weight n a} p) :
    HasTropicalValue n (positivePolynomial k P) p :=
  ⟨P, 1, p, 0, hp, ⟨⟨0, by simp, by simp⟩, by rintro _ ⟨a, ha, rfl⟩; simp_all⟩,
    by simp [positivePolynomial], by simp⟩

/-- The value of a monomial `c X ^ a` is its weight. -/
theorem hasTropicalValue_monomial (n : ι → ℤ) (a : ι →₀ ℕ) {c : ℕ} (hc : c ≠ 0) :
    HasTropicalValue n (positivePolynomial k (monomial a c)) (Finsupp.weight n a) := by
  classical
  refine hasTropicalValue_positivePolynomial
    ⟨⟨a, by rwa [mem_support_iff, coeff_monomial, if_pos rfl], rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  rw [support_monomial, if_neg hc, mem_singleton] at hb
  rw [hb]

/-- The value of the variable `X i` is the coordinate `n i` of the tropical point. -/
theorem hasTropicalValue_X (n : ι → ℤ) (i : ι) :
    HasTropicalValue n (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (X i))
      (n i) := by
  have h := hasTropicalValue_monomial (k := k) n (Finsupp.single i 1) one_ne_zero
  rw [Finsupp.weight_single, one_smul] at h
  simpa [positivePolynomial, X] using h

end Published3.Cluster

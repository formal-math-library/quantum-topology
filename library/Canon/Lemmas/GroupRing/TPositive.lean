import Canon.GroupRing.TPositive

/-!
# Lemmas on `t`-positive elements

Elementary properties of `GroupRing.IsTPositive`, `GroupRing.IsTNegative` and of the relation
`GroupRing.IsTLE t`, which is a partial order compatible with the multiplication.
-/

namespace GroupRing

variable {H : Type*} [CommGroup H] {t a b c g g' : H}

/-- A computation in a commutative group: the quotient of `g / t ^ K` by `h / t ^ L`. -/
theorem div_zpow_mul_inv_div_zpow (g h t : H) (K L : ℤ) :
    g / t ^ K * (h / t ^ L)⁻¹ = g / h / t ^ (K - L) := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, zpow_sub, mul_comm, mul_left_comm, mul_assoc]

/-- For `t` of infinite order, `t ^ K` has finite order only for `K = 0`. -/
theorem eq_zero_of_isOfFinOrder_zpow (ht : ¬ IsOfFinOrder t) {K : ℤ}
    (h : IsOfFinOrder (t ^ K)) : K = 0 := by
  by_contra hK
  rw [isOfFinOrder_iff_zpow_eq_one] at h
  obtain ⟨n, hn, h⟩ := h
  rw [← zpow_mul] at h
  exact ht (isOfFinOrder_iff_zpow_eq_one.mpr ⟨K * n, mul_ne_zero hK hn, h⟩)

/-- For `t` of infinite order, an element lies in at most one coset `t ^ K * Tors H`. -/
theorem eq_of_isOfFinOrder_div_zpow (ht : ¬ IsOfFinOrder t) {K L : ℤ}
    (hK : IsOfFinOrder (g / t ^ K)) (hL : IsOfFinOrder (g / t ^ L)) : K = L := by
  have h : IsOfFinOrder (t ^ (K - L)) := by
    have := hL.mul hK.inv
    rw [inv_div, mul_comm, div_mul_div_cancel] at this
    rwa [zpow_sub, ← div_eq_mul_inv]
  have := eq_zero_of_isOfFinOrder_zpow ht h
  omega

/-- `g` is `t`-negative if and only if `g⁻¹` is `t`-positive. -/
theorem isTNegative_iff_isTPositive_inv : IsTNegative t g ↔ IsTPositive t g⁻¹ := by
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨-K, by omega, ?_⟩
    rw [show g⁻¹ / t ^ (-K) = (g / t ^ K)⁻¹ by
      rw [zpow_neg, inv_div, div_inv_eq_mul, div_eq_mul_inv, mul_comm]]
    exact h.inv
  · rintro ⟨K, hK, h⟩
    refine ⟨-K, by omega, ?_⟩
    rw [show g / t ^ (-K) = (g⁻¹ / t ^ K)⁻¹ by
      rw [zpow_neg, inv_div, div_inv_eq_mul, div_inv_eq_mul, mul_comm]]
    exact h.inv

/-- The product of two `t`-positive elements is `t`-positive. -/
theorem IsTPositive.mul (h : IsTPositive t g) (h' : IsTPositive t g') :
    IsTPositive t (g * g') := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K + K', by omega, ?_⟩
  rw [zpow_add, ← div_mul_div_comm]
  exact h.mul h'

/-- A positive power of a `t`-positive element is `t`-positive. -/
theorem IsTPositive.pow (h : IsTPositive t g) {n : ℕ} (hn : n ≠ 0) : IsTPositive t (g ^ n) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using h
    · rw [pow_succ]
      exact (ih hpos.ne').mul h

/-- For `t` of infinite order, no element is both `t`-positive and `t`-negative. -/
theorem not_isTNegative_of_isTPositive (ht : ¬ IsOfFinOrder t) (h : IsTPositive t g) :
    ¬ IsTNegative t g := by
  rintro ⟨L, hL, h'⟩
  obtain ⟨K, hK, h⟩ := h
  have := eq_of_isOfFinOrder_div_zpow ht h h'
  omega

/-- For `t` of infinite order, a `t`-positive element has infinite order. -/
theorem IsTPositive.not_isOfFinOrder (ht : ¬ IsOfFinOrder t) (h : IsTPositive t g) :
    ¬ IsOfFinOrder g := by
  intro hg
  obtain ⟨K, hK, h⟩ := h
  have : IsOfFinOrder (g / t ^ (0 : ℤ)) := by simpa using hg
  have := eq_of_isOfFinOrder_div_zpow ht h this
  omega

/-- Every `t` is `t`-positive. -/
theorem isTPositive_self : IsTPositive t t :=
  ⟨1, one_pos, by simp⟩

/-- The relation `IsTLE t` is reflexive. -/
theorem isTLE_refl (t a : H) : IsTLE t a a :=
  Or.inl rfl

/-- The relation `IsTLE t` is transitive. -/
theorem IsTLE.trans (hab : IsTLE t a b) (hbc : IsTLE t b c) : IsTLE t a c := by
  rcases hab with rfl | ⟨ht, hab⟩
  · exact hbc
  rcases hbc with rfl | ⟨-, hbc⟩
  · exact Or.inr ⟨ht, hab⟩
  refine Or.inr ⟨ht, ?_⟩
  have := hbc.mul hab
  rwa [div_mul_div_cancel] at this

/-- The relation `IsTLE t` is antisymmetric. -/
theorem IsTLE.antisymm (hab : IsTLE t a b) (hba : IsTLE t b a) : a = b := by
  rcases hab with rfl | ⟨ht, hab⟩
  · rfl
  rcases hba with rfl | ⟨-, hba⟩
  · rfl
  exfalso
  refine not_isTNegative_of_isTPositive ht hab ?_
  rw [isTNegative_iff_isTPositive_inv, inv_div]
  exact hba

/-- The relation `IsTLE t` is invariant under multiplication. -/
theorem isTLE_mul_right_iff : IsTLE t (a * c) (b * c) ↔ IsTLE t a b := by
  unfold IsTLE
  rw [mul_div_mul_right_eq_div, mul_left_inj]

/-- The relation `IsTLE t` is invariant under multiplication. -/
theorem isTLE_mul_left_iff : IsTLE t (c * a) (c * b) ↔ IsTLE t a b := by
  rw [mul_comm c a, mul_comm c b, isTLE_mul_right_iff]

end GroupRing

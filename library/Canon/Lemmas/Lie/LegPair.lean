import Canon.Lie.LegPair
import Canon.Lemmas.Lie.TensorPower

/-!
# Invariance of `t_{ij}` and of `exp(ℏ t / 2)`, and the exponential law

For a tensor `t` in `g ⊗ g` and `x` in `g`, the commutator of the diagonal image of `x` in
`U(g)^{⊗ n}` with `t_{ij}` is `(x · t)_{ij}`.  Hence `t_{ij}` and the coefficients of
`exp(ℏ t / 2)` are invariant when `t` is.

The series `exp(ℏ a / 2)` of an element `a` of an algebra is multiplicative on commuting
elements and is carried to itself by algebra homomorphisms.  This gives the images of
`exp(ℏ t / 2)` under leg notation and, when the legs of `t` commute, under the coproduct in one
factor: `(Δ ⊗ id)(R) = R₁₃ R₂₃` and `(id ⊗ Δ)(R) = R₁₂ R₁₃`.

## Main definitions

* `PowerSeries.halfExp k a`: the series `exp(ℏ a / 2)`.
-/

open scoped TensorProduct

namespace PowerSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B]

/-- The series `exp(ℏ a / 2) = ∑ₙ ℏⁿ aⁿ / (2ⁿ n!)` of an element `a` of an algebra. -/
noncomputable def halfExp (a : A) : PowerSeries A :=
  PowerSeries.mk fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • a ^ n

theorem coeff_halfExp (a : A) (n : ℕ) :
    coeff n (halfExp k a) = algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • a ^ n :=
  coeff_mk _ _

/-- An algebra homomorphism carries `exp(ℏ a / 2)` to `exp(ℏ φ(a) / 2)`. -/
theorem map_halfExp (φ : A →ₐ[k] B) (a : A) :
    map φ.toRingHom (halfExp k a) = halfExp k (φ a) := by
  ext n
  rw [coeff_map, coeff_halfExp, coeff_halfExp]
  change φ (_ • a ^ n) = _
  rw [map_smul, map_pow]

theorem halfExp_zero : halfExp k (0 : A) = 1 := by
  ext n
  rw [coeff_halfExp, coeff_one]
  rcases n with _ | n
  · simp
  · simp

/-- The exponential law: `exp(ℏ (a + b) / 2) = exp(ℏ a / 2) exp(ℏ b / 2)` for commuting `a`
and `b`. -/
theorem halfExp_add {a b : A} (h : Commute a b) :
    halfExp k (a + b) = halfExp k a * halfExp k b := by
  ext n
  rw [coeff_mul, coeff_halfExp, h.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_halfExp, coeff_halfExp, smul_mul_smul_comm, ← map_mul,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul]
  congr 2
  have h1 : ((Nat.factorial p.1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((Nat.factorial p.2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h4 : ((n.choose p.1 : ℕ) : ℚ) * (Nat.factorial p.1 : ℚ) * (Nat.factorial p.2 : ℚ) =
      (Nat.factorial n : ℚ) := by
    rw [← hp, Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [← hp, pow_add]
  rw [← hp] at h3 h4
  field_simp
  rw [← h4]

/-- The series `exp(ℏ a / 2)` is invertible, with inverse `exp(-ℏ a / 2)`. -/
theorem halfExp_mul_neg (a : A) : halfExp k a * halfExp k (-a) = 1 := by
  rw [← halfExp_add k (Commute.refl a).neg_right, add_neg_cancel, halfExp_zero]

theorem halfExp_neg_mul (a : A) : halfExp k (-a) * halfExp k a = 1 := by
  rw [← halfExp_add k (Commute.refl a).neg_left, neg_add_cancel, halfExp_zero]

end PowerSeries

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The value of `t_{ij}` on a pure tensor: `(a ⊗ b)_{ij}` is `a` in the factor `i` times `b` in
the factor `j`. -/
theorem legPair_tmul (n : ℕ) (i j : Fin n) (a b : g) :
    legPair k g n i j (a ⊗ₜ[k] b) = legι k g n i a * legι k g n j b := by
  simp [legPair]

/-- The commutator of `x` placed in the factor `l` with `a` placed in the factor `i`. -/
theorem legι_mul_sub (n : ℕ) (l i : Fin n) (x a : g) :
    legι k g n l x * legι k g n i a - legι k g n i a * legι k g n l x =
      if l = i then legι k g n i ⁅x, a⁆ else 0 := by
  split_ifs with h
  · subst h
    rw [legι_lie]
  · rw [(legι_commute k g n h x a).eq, sub_self]

/-- The commutator of the diagonal image of `x` with `t_{ij}` is `(x · t)_{ij}`. -/
theorem diag_mul_legPair_sub (n : ℕ) (i j : Fin n) (x : g) (t : g ⊗[k] g) :
    diag k g n x * legPair k g n i j t - legPair k g n i j t * diag k g n x =
      legPair k g n i j ⁅x, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, legPair_tmul, legPair_tmul,
      legPair_tmul, diag, legSum_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have key : ∀ l : Fin n, legι k g n l x * (legι k g n i a * legι k g n j b) -
        legι k g n i a * legι k g n j b * legι k g n l x =
        (if l = i then legι k g n i ⁅x, a⁆ * legι k g n j b else 0) +
          (if l = j then legι k g n i a * legι k g n j ⁅x, b⁆ else 0) := by
      intro l
      have h1 := legι_mul_sub k g n l i x a
      have h2 := legι_mul_sub k g n l j x b
      calc legι k g n l x * (legι k g n i a * legι k g n j b) -
            legι k g n i a * legι k g n j b * legι k g n l x
          = (legι k g n l x * legι k g n i a - legι k g n i a * legι k g n l x) *
              legι k g n j b + legι k g n i a *
              (legι k g n l x * legι k g n j b - legι k g n j b * legι k g n l x) := by
            simp only [sub_mul, mul_sub, mul_assoc]
            abel
        _ = _ := by
            rw [h1, h2]
            split_ifs <;> simp
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | add t₁ t₂ h₁ h₂ =>
    rw [lie_add, map_add, map_add, mul_add, add_mul, ← h₁, ← h₂]
    abel

/-- For a `g`-invariant tensor `t`, the element `t_{ij}` is invariant. -/
theorem legPair_mem_invariants (n : ℕ) (i j : Fin n) {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    legPair k g n i j t ∈ invariants k g n := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  have h := diag_mul_legPair_sub k g n i j x t
  rw [ht x, map_zero, sub_eq_zero] at h
  exact h

/-- For a `g`-invariant tensor `t`, the coefficients of `exp(ℏ t / 2)` are invariant. -/
theorem coeff_expHalf_mem_invariants [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (n : ℕ) : PowerSeries.coeff n (expHalf k g t) ∈ invariants k g 2 := by
  rw [expHalf, PowerSeries.coeff_mk]
  exact Subalgebra.smul_mem _ (pow_mem (legPair_mem_invariants k g 2 0 1 ht) n) _

theorem coeff_expHalf [Algebra ℚ k] (t : g ⊗[k] g) (n : ℕ) :
    PowerSeries.coeff n (expHalf k g t) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • legPair k g 2 0 1 t ^ n := by
  rw [expHalf, PowerSeries.coeff_mk]

/-- The constant term of `exp(ℏ t / 2)` is `1`. -/
theorem coeff_zero_expHalf [Algebra ℚ k] (t : g ⊗[k] g) :
    PowerSeries.coeff 0 (expHalf k g t) = 1 := by
  rw [coeff_expHalf]
  simp

/-- The coefficient of `ℏ` in `exp(ℏ t / 2)` is `t / 2`. -/
theorem coeff_one_expHalf [Algebra ℚ k] (t : g ⊗[k] g) :
    PowerSeries.coeff 1 (expHalf k g t) = algebraMap ℚ k (1 / 2) • legPair k g 2 0 1 t := by
  rw [coeff_expHalf]
  simp

/-- For `t = 0` the series `exp(ℏ t / 2)` is `1`. -/
theorem expHalf_zero [Algebra ℚ k] : expHalf k g (0 : g ⊗[k] g) = 1 := by
  ext1 n
  rw [coeff_expHalf, map_zero, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp
  · simp

/-- The series `exp(ℏ t / 2)` is the exponential series of `t₁₂`. -/
theorem expHalf_eq_halfExp [Algebra ℚ k] (t : g ⊗[k] g) :
    expHalf k g t = PowerSeries.halfExp k (legPair k g 2 0 1 t) :=
  rfl

/-- The series `exp(ℏ t / 2)` is invertible, with inverse `exp(-ℏ t / 2)`. -/
theorem expHalf_mul_neg [Algebra ℚ k] (t : g ⊗[k] g) : expHalf k g t * expHalf k g (-t) = 1 := by
  rw [expHalf_eq_halfExp, expHalf_eq_halfExp, map_neg, PowerSeries.halfExp_mul_neg]

theorem expHalf_neg_mul [Algebra ℚ k] (t : g ⊗[k] g) : expHalf k g (-t) * expHalf k g t = 1 := by
  rw [expHalf_eq_halfExp, expHalf_eq_halfExp, map_neg, PowerSeries.halfExp_neg_mul]

/-- Leg notation is compatible with moving the tensor factors along an injection of indices:
`(t_{ij})_e = t_{e i, e j}`. -/
theorem legs_apply_legPair {m n : ℕ} (e : Fin m ↪ Fin n) (i j : Fin m) (t : g ⊗[k] g) :
    legs k g e (legPair k g m i j t) = legPair k g n (e i) (e j) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [legPair_tmul, legPair_tmul, map_mul, legs_apply_legι, legs_apply_legι]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- The coproduct in the first factor: `(Δ ⊗ id)(t) = t₁₃ + t₂₃`. -/
theorem comulAt_zero_apply_legPair (t : g ⊗[k] g) :
    comulAt k g 0 (legPair k g 2 0 1 t) = legPair k g 3 0 2 t + legPair k g 3 1 2 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [legPair_tmul, map_mul, comulAt_zero_legι_zero, comulAt_zero_legι_one, add_mul]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    abel

/-- The coproduct in the second factor: `(id ⊗ Δ)(t) = t₁₂ + t₁₃`. -/
theorem comulAt_one_apply_legPair (t : g ⊗[k] g) :
    comulAt k g 1 (legPair k g 2 0 1 t) = legPair k g 3 0 1 t + legPair k g 3 0 2 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [legPair_tmul, map_mul, comulAt_one_legι_zero, comulAt_one_legι_one, mul_add]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    abel

/-- Leg notation for the series: `exp(ℏ t / 2)` placed in the factors `e 0` and `e 1` is the
exponential series of `t_{e 0, e 1}`. -/
theorem map_legs_expHalf [Algebra ℚ k] {n : ℕ} (e : Fin 2 ↪ Fin n) (t : g ⊗[k] g) :
    PowerSeries.map (legs k g e).toRingHom (expHalf k g t) =
      PowerSeries.halfExp k (legPair k g n (e 0) (e 1) t) := by
  rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, legs_apply_legPair]

/-- When `t₁₃` and `t₂₃` commute, `(Δ ⊗ id)(R) = R₁₃ R₂₃` for `R = exp(ℏ t / 2)`. -/
theorem map_comulAt_zero_expHalf [Algebra ℚ k] {t : g ⊗[k] g}
    (h : Commute (legPair k g 3 0 2 t) (legPair k g 3 1 2 t)) :
    PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) =
      PowerSeries.halfExp k (legPair k g 3 0 2 t) *
        PowerSeries.halfExp k (legPair k g 3 1 2 t) := by
  rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, comulAt_zero_apply_legPair,
    PowerSeries.halfExp_add k h]

/-- When `t₁₂` and `t₁₃` commute, `(id ⊗ Δ)(R) = R₁₃ R₁₂` for `R = exp(ℏ t / 2)`. -/
theorem map_comulAt_one_expHalf [Algebra ℚ k] {t : g ⊗[k] g}
    (h : Commute (legPair k g 3 0 1 t) (legPair k g 3 0 2 t)) :
    PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) =
      PowerSeries.halfExp k (legPair k g 3 0 2 t) *
        PowerSeries.halfExp k (legPair k g 3 0 1 t) := by
  rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, comulAt_one_apply_legPair,
    add_comm (legPair k g 3 0 1 t), PowerSeries.halfExp_add k h.symm]

end UniversalEnvelopingAlgebra

/-- An abelian Lie algebra acts by zero on its tensor square. -/
theorem TensorProduct.lie_eq_zero_of_isLieAbelian {k : Type*} [CommRing k] {g : Type*} [LieRing g]
    [LieAlgebra k g] [IsLieAbelian g] (x : g) (t : g ⊗[k] g) : ⁅x, t⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact lie_zero x
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero, trivial_lie_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add s t hs ht => rw [lie_add, hs, ht, add_zero]

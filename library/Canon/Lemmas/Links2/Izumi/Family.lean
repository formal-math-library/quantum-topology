import Canon.Published2.CuntzAlgebra
import Canon.Published2.Izumi.Family

/-!
# Izumi's equations

Structure constants that solve Izumi's equations turn a Cuntz family `s`, `t g` into another Cuntz
family by the formulas for the endomorphism `ρ`, and `ρ ρ` is then the direct sum of the identity
and of the endomorphisms `α g ρ`.
-/

noncomputable section

open Finset

namespace Published2.Izumi

/-! ### The dimension -/

section Dim

variable (G : Type*) [Fintype G]

theorem dim_sq : dim G ^ 2 = Fintype.card G * dim G + 1 := by
  have h : √((Fintype.card G : ℝ) ^ 2 + 4) ^ 2 = (Fintype.card G : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  rw [dim]
  linear_combination h / 4

theorem dim_pos : 0 < dim G := by
  have h : 0 < √((Fintype.card G : ℝ) ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have h1 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  rw [dim]
  linarith

theorem coe_dim_ne_zero : (dim G : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (dim_pos G).ne'

theorem coe_sqrt_dim_ne_zero : (√(dim G) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (dim_pos G)).ne'

theorem coe_sqrt_dim_mul_self : (√(dim G) : ℂ) * √(dim G) = dim G := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dim_pos G).le]

end Dim

/-! ### The images of the generators -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Izumi's equations** for the structure constants. -/
structure IsSolution [DecidableEq G] (A : G → G → ℂ) : Prop where
  star_apply : ∀ h k, star (A h k) = A k h
  rotate : ∀ h k, A (-k) (h - k) = A h k
  sum_zero : ∑ h, A h 0 = -(dim G : ℂ)⁻¹
  sum_mul : ∀ h k m, ∑ g, A (h + g) m * A m (k + g) =
    (if h = k then 1 else 0) - if m = 0 then (dim G : ℂ)⁻¹ else 0
  quartic : ∀ h x z, (if x = 0 then (dim G : ℂ)⁻¹ * A z (-h) else 0) +
    (if z = 0 then (dim G : ℂ)⁻¹ * A (-h) x else 0) +
    ∑ a, ∑ b, A (a + h) (b + h) * A a x * A z b * A (x + b + h) (z + a + h) = A (x + h) (z + h)

section Relations

variable {ι 𝔄 : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra 𝔄] {v : ι → 𝔄}

/-- The relations of a Cuntz family, with a further factor. -/
theorem star_mul_mul (hv : IsCuntzFamily v) (i j : ι) (x : 𝔄) :
    star (v i) * (v j * x) = if i = j then x else 0 := by
  rw [← mul_assoc]
  split_ifs with h
  · rw [h, hv.star_mul_self, one_mul]
  · rw [hv.star_mul_of_ne h, zero_mul]

theorem star_mul_eq (hv : IsCuntzFamily v) (i j : ι) :
    star (v i) * v j = if i = j then 1 else 0 := by
  simpa using star_mul_mul hv i j 1

omit [DecidableEq ι] in
/-- A product, summed over the ranges of the family. -/
theorem mul_eq_sum (hv : IsCuntzFamily v) (x y : 𝔄) :
    x * y = ∑ i, x * v i * (star (v i) * y) := by
  calc x * y = x * (∑ i, v i * star (v i)) * y := by rw [hv.sum_mul_star, mul_one]
    _ = _ := by simp only [mul_sum, sum_mul, mul_assoc]

end Relations

section Values

variable [DecidableEq G] {𝔄 : Type*} [CStarAlgebra 𝔄] {v : Option G → 𝔄} {A : G → G → ℂ}

theorem star_rho_s_mul_s (hv : IsCuntzFamily v) :
    star (rhoFamily A v none) * v none = (dim G : ℂ)⁻¹ • 1 := by
  simp [rhoFamily, add_mul, Finset.sum_mul, mul_assoc, star_mul_eq hv]

theorem star_rho_s_mul_t (hv : IsCuntzFamily v) (b : G) :
    star (rhoFamily A v none) * v (some b) = (√(dim G) : ℂ)⁻¹ • star (v (some b)) := by
  simp [rhoFamily, add_mul, Finset.sum_mul, mul_assoc, star_mul_eq hv]

theorem rho_t_mul_s (hv : IsCuntzFamily v) (g : G) :
    rhoFamily A v (some g) * v none = v (some (-g)) * v none := by
  simp [rhoFamily, add_mul, Finset.sum_mul, mul_assoc, star_mul_eq hv]

theorem rho_t_mul_t (hv : IsCuntzFamily v) (g b : G) :
    rhoFamily A v (some g) * v (some b) =
      (if -g = b then (√(dim G) : ℂ)⁻¹ • v none else 0) +
        ∑ h, A (h + g) (b + g) • (v (some h) * v (some (g + h + b))) := by
  simp [rhoFamily, add_mul, Finset.sum_mul, mul_assoc, star_mul_eq hv]

theorem star_rho_t_mul_s (hv : IsCuntzFamily v) (g : G) :
    star (rhoFamily A v (some g)) * v none = (√(dim G) : ℂ)⁻¹ • v (some (-g)) := by
  simp [rhoFamily, add_mul, Finset.sum_mul, mul_assoc, star_mul_eq hv]

theorem star_rho_t_mul_t (hv : IsCuntzFamily v) (hA : IsSolution A) (g b : G) :
    star (rhoFamily A v (some g)) * v (some b) =
      (if -g = b then v none * star (v none) else 0) +
        ∑ m, A (m + g) (b + g) • (v (some m) * star (v (some (g + b + m)))) := by
  have hA' : ∀ h k, (starRingEnd ℂ) (A h k) = A k h := hA.star_apply
  simp [rhoFamily, add_mul, Finset.sum_mul, mul_assoc, star_mul_eq hv, hA']

end Values

section Isometry

variable [DecidableEq G] {𝔄 : Type*} [CStarAlgebra 𝔄] {v : Option G → 𝔄} {A : G → G → ℂ}

variable (G) in
omit [AddCommGroup G] [DecidableEq G] in
/-- The equation for the dimension. -/
theorem dim_inv_eq : (dim G : ℂ)⁻¹ * (dim G : ℂ)⁻¹ + Fintype.card G * (dim G : ℂ)⁻¹ = 1 := by
  have h : (dim G : ℂ) ^ 2 = Fintype.card G * dim G + 1 := by exact_mod_cast dim_sq G
  have h0 := coe_dim_ne_zero G
  field_simp
  linear_combination -h

variable (G) in
omit [AddCommGroup G] [DecidableEq G] in
theorem sqrt_dim_inv_mul_self : (√(dim G) : ℂ)⁻¹ * (√(dim G) : ℂ)⁻¹ = (dim G : ℂ)⁻¹ := by
  rw [← mul_inv, coe_sqrt_dim_mul_self]

/-- An element is an isometry when the products of its adjoint with the members of a Cuntz family
have squares that add up to one. -/
theorem star_mul_self_eq_sum {ι : Type*} [Fintype ι] {v : ι → 𝔄} (hv : IsCuntzFamily v) (x : 𝔄) :
    star x * x = ∑ i, star x * v i * star (star x * v i) := by
  simp only [star_mul, star_star]
  exact mul_eq_sum hv _ _

theorem star_rho_s_mul_self (hv : IsCuntzFamily v) :
    star (rhoFamily A v none) * rhoFamily A v none = 1 := by
  rw [star_mul_self_eq_sum hv, Fintype.sum_option, star_rho_s_mul_s hv]
  simp only [star_rho_s_mul_t hv, star_smul, star_star, smul_mul_smul_comm, hv.star_mul_self,
    sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul, star_one, mul_one]
  have h1 : star (dim G : ℂ)⁻¹ = (dim G : ℂ)⁻¹ := by simp
  have h2 : star (√(dim G) : ℂ)⁻¹ = (√(dim G) : ℂ)⁻¹ := by simp
  rw [h1, h2, sqrt_dim_inv_mul_self, dim_inv_eq, one_smul]

theorem star_rho_t_mul_self (hv : IsCuntzFamily v) (hA : IsSolution A) (g : G) :
    star (rhoFamily A v (some g)) * rhoFamily A v (some g) = 1 := by
  have hA' : ∀ h k, (starRingEnd ℂ) (A h k) = A k h := hA.star_apply
  rw [star_mul_self_eq_sum hv, Fintype.sum_option, star_rho_t_mul_s hv]
  simp only [star_rho_t_mul_t hv hA]
  have key : ∀ b, ((if -g = b then v none * star (v none) else 0) +
      ∑ m, A (m + g) (b + g) • (v (some m) * star (v (some (g + b + m))))) *
      star ((if -g = b then v none * star (v none) else 0) +
      ∑ m, A (m + g) (b + g) • (v (some m) * star (v (some (g + b + m))))) =
      (if -g = b then v none * star (v none) else 0) +
        ∑ m, (A (b + g) (m + g) * A (m + g) (b + g)) • (v (some m) * star (v (some m))) := by
    intro b
    simp [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, mul_assoc, hA', apply_ite star,
      star_mul_mul hv, smul_smul]
    exact fun h h' => absurd h' h
  have h1 : star (√(dim G) : ℂ)⁻¹ = (√(dim G) : ℂ)⁻¹ := by simp
  have h2 : ∀ m, ∑ b, A (b + g) (m + g) * A (m + g) (b + g) =
      1 - if m = -g then (dim G : ℂ)⁻¹ else 0 := fun m => by
    have h3 := hA.sum_mul 0 0 (m + g)
    simp only [zero_add, if_true, ← eq_neg_iff_add_eq_zero] at h3
    rw [← h3]
    exact Equiv.sum_comp (Equiv.addRight g) fun b => A b (m + g) * A (m + g) b
  simp only [key, sum_add_distrib, star_smul, smul_mul_smul_comm, h1, sqrt_dim_inv_mul_self]
  rw [sum_comm]
  simp only [← sum_smul, h2, sub_smul, one_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq,
    sum_ite_eq', mem_univ, if_true]
  rw [← hv.sum_mul_star, Fintype.sum_option]
  abel

/-- The ranges of the images add up to one, tested at `s`. -/
theorem sum_rho_mul_s (hv : IsCuntzFamily v) (hA : IsSolution A) :
    ∑ i, rhoFamily A v i * (star (rhoFamily A v i) * v none) = v none := by
  rw [Fintype.sum_option, star_rho_s_mul_s hv]
  have h1 : ∀ h, ∑ g, A (h + g) 0 = -(dim G : ℂ)⁻¹ := fun h => by
    rw [← hA.sum_zero]
    exact Equiv.sum_comp (Equiv.addLeft h) fun b => A b 0
  have h2 : ∑ g, rhoFamily A v (some g) * v (some (-g)) =
      (Fintype.card G * (√(dim G) : ℂ)⁻¹) • v none -
        (dim G : ℂ)⁻¹ • ∑ h, v (some h) * v (some h) := by
    simp only [rho_t_mul_t hv, if_true, sum_add_distrib, neg_add_cancel, sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [sum_comm, sub_eq_add_neg, ← neg_smul, smul_sum]
    refine congrArg _ (sum_congr rfl fun h _ => ?_)
    rw [← h1 h, sum_smul]
    refine sum_congr rfl fun g _ => ?_
    rw [show g + h + -g = h by abel]
  simp only [star_rho_t_mul_s hv, mul_smul_comm, ← smul_sum, h2, mul_one]
  have h3 := sqrt_dim_inv_mul_self G
  have h4 := dim_inv_eq G
  rw [rhoFamily, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm (_)⁻¹ (√_ : ℂ)⁻¹]
  have h5 : (√(dim G) : ℂ)⁻¹ * (Fintype.card G * (√(dim G) : ℂ)⁻¹) = Fintype.card G * (dim G : ℂ)⁻¹ := by
    linear_combination Fintype.card G * h3
  rw [h5, add_add_sub_cancel, ← add_smul, h4, one_smul]

/-- The ranges of the images add up to one, tested at `t b`. -/
theorem sum_rho_mul_t (hv : IsCuntzFamily v) (hA : IsSolution A) (b : G) :
    ∑ i, rhoFamily A v i * (star (rhoFamily A v i) * v (some b)) = v (some b) := by
  rw [Fintype.sum_option, star_rho_s_mul_t hv]
  have h1 : ∑ g, A 0 (b + g) = -(dim G : ℂ)⁻¹ := by
    have h2 := congrArg star hA.sum_zero
    simp only [star_sum, hA.star_apply] at h2
    refine (Equiv.sum_comp (Equiv.addLeft b) fun g => A 0 g).trans (h2.trans ?_)
    simp
  have h2 : ∑ g, ∑ m, A (m + g) (b + g) • (rhoFamily A v (some g) * v (some m) *
      star (v (some (g + b + m)))) = -((√(dim G) : ℂ)⁻¹ * (dim G : ℂ)⁻¹) • (v none * star (v (some b))) +
        ((∑ p, v (some b) * (v (some (b + p)) * star (v (some (b + p))))) -
          (dim G : ℂ)⁻¹ • ∑ h, v (some h) * (v (some h) * star (v (some b)))) := by
    have h3 : ∀ g m, A (m + g) (b + g) • (rhoFamily A v (some g) * v (some m) *
        star (v (some (g + b + m)))) =
        (if -g = m then ((√(dim G) : ℂ)⁻¹ * A 0 (b + g)) • (v none * star (v (some b))) else 0) +
          ∑ h, (A (h + g) (m + g) * A (m + g) (b + g)) •
            (v (some h) * (v (some (h + (m + g))) * star (v (some (b + (m + g)))))) := fun g m => by
      rw [rho_t_mul_t hv, add_mul, smul_add]
      congr 1
      · split_ifs with h
        · rw [← h, neg_add_cancel, show g + b + -g = b by abel, smul_mul_assoc, smul_smul, mul_comm]
        · simp
      · rw [sum_mul, smul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [smul_mul_assoc, smul_smul, mul_comm, mul_assoc, show g + h + m = h + (m + g) by abel,
          show g + b + m = b + (m + g) by abel]
    simp only [h3, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    congr 1
    · rw [← sum_smul, ← mul_sum, h1, mul_neg]
    · -- the sum over `m` becomes a sum over `p = m + g`
      have h4 : ∀ g, ∑ m, ∑ h, (A (h + g) (m + g) * A (m + g) (b + g)) •
          (v (some h) * (v (some (h + (m + g))) * star (v (some (b + (m + g)))))) =
          ∑ p, ∑ h, (A (h + g) p * A p (b + g)) •
            (v (some h) * (v (some (h + p)) * star (v (some (b + p))))) := fun g =>
        Equiv.sum_comp (Equiv.addRight g) fun p => ∑ h, (A (h + g) p * A p (b + g)) •
          (v (some h) * (v (some (h + p)) * star (v (some (b + p)))))
      simp only [h4]
      rw [sum_comm]
      have h5 : ∀ p, ∑ g, ∑ h, (A (h + g) p * A p (b + g)) •
          (v (some h) * (v (some (h + p)) * star (v (some (b + p))))) =
          v (some b) * (v (some (b + p)) * star (v (some (b + p)))) -
            if p = 0 then (dim G : ℂ)⁻¹ • ∑ h, v (some h) * (v (some h) * star (v (some b))) else 0 := by
        intro p
        rw [sum_comm]
        simp only [← sum_smul, hA.sum_mul, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul,
          sum_ite_eq', mem_univ, if_true]
        congr 1
        split_ifs with hp
        · simp only [hp, add_zero, smul_sum]
        · simp
      simp only [h5, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  have h6 : ∑ g, rhoFamily A v (some g) * (star (rhoFamily A v (some g)) * v (some b)) =
      v (some b) * (v none * star (v none)) + ∑ g, ∑ m, A (m + g) (b + g) •
        (rhoFamily A v (some g) * v (some m) * star (v (some (g + b + m)))) := by
    simp only [star_rho_t_mul_t hv hA, mul_add, sum_add_distrib, mul_sum, mul_smul_comm, mul_assoc]
    congr 1
    rw [sum_eq_single (-b) (fun g _ hg => ?_) (by simp)]
    · rw [neg_neg, if_pos rfl, ← mul_assoc, rho_t_mul_s hv, neg_neg, mul_assoc]
    · rw [if_neg fun h => hg (by rw [← h, neg_neg]), mul_zero]
  have h7 : ∑ p, v (some b) * (v (some (b + p)) * star (v (some (b + p)))) =
      v (some b) - v (some b) * (v none * star (v none)) := by
    rw [← mul_sum, eq_sub_iff_add_eq', ← mul_add]
    have h8 := hv.sum_mul_star
    rw [Fintype.sum_option] at h8
    have h9 : ∑ p, v (some (b + p)) * star (v (some (b + p))) = ∑ p, v (some p) * star (v (some p)) :=
      Equiv.sum_comp (Equiv.addLeft b) fun p => v (some p) * star (v (some p))
    rw [h9, h8, mul_one]
  rw [h6, h2, h7, rhoFamily, mul_smul_comm, add_mul, smul_mul_assoc, smul_mul_assoc, smul_add, smul_smul,
    smul_smul, sqrt_dim_inv_mul_self, sum_mul]
  simp only [mul_assoc, neg_smul]
  abel

/-- **Izumi's equations**: for structure constants that solve them, the images of a Cuntz family are
a Cuntz family. -/
theorem isCuntzFamily_rhoFamily (hv : IsCuntzFamily v) (hA : IsSolution A) :
    IsCuntzFamily (rhoFamily A v) := by
  refine .of_isometry (fun i => ?_) ?_
  · cases i
    exacts [star_rho_s_mul_self hv, star_rho_t_mul_self hv hA _]
  · have key : ∀ j, (∑ i, rhoFamily A v i * star (rhoFamily A v i)) * v j = v j := fun j => by
      simp only [sum_mul, mul_assoc]
      cases j
      exacts [sum_rho_mul_s hv hA, sum_rho_mul_t hv hA _]
    rw [← mul_one (∑ i, rhoFamily A v i * star (rhoFamily A v i)), ← hv.sum_mul_star, mul_sum]
    simp only [← mul_assoc, key]

end Isometry

/-! ### The square of the endomorphism -/

section Square

variable [DecidableEq G] {𝔄 : Type*} [CStarAlgebra 𝔄] {v : Option G → 𝔄} {A : G → G → ℂ}

omit [DecidableEq G] in
theorem rhoFamily_none (A : G → G → ℂ) (w : Option G → 𝔄) : rhoFamily A w none =
    (dim G : ℂ)⁻¹ • w none + (√(dim G) : ℂ)⁻¹ • ∑ g, w (some g) * w (some g) := rfl

omit [DecidableEq G] in
theorem rhoFamily_some (A : G → G → ℂ) (w : Option G → 𝔄) (g : G) : rhoFamily A w (some g) =
    (√(dim G) : ℂ)⁻¹ • (w none * star (w (some (-g)))) + w (some (-g)) * w none * star (w none) +
      ∑ h, ∑ k, A (h + g) (k + g) • (w (some h) * w (some (g + h + k)) * star (w (some k))) := rfl

/-- If an isometry `q` has an isometry `x` as its compression to the range of the isometry `u`, then
`q` maps this range into itself. -/
theorem mul_eq_mul_of_compression {u q x : 𝔄} (hu : star u * u = 1) (hq : star q * q = 1)
    (hx : star x * x = 1) (h : star u * q * u = x) : q * u = u * x := by
  have h' : star u * star q * u = star x := by
    rw [← h]
    simp [mul_assoc]
  have key : star (q * u - u * x) * (q * u - u * x) = 0 := by
    have e1 : star (q * u) * (q * u) = 1 := by
      rw [star_mul, mul_assoc, ← mul_assoc (star q), hq, one_mul, hu]
    have e2 : star (q * u) * (u * x) = 1 := by
      rw [star_mul, ← mul_assoc, h', hx]
    have e3 : star (u * x) * (q * u) = 1 := by
      rw [star_mul, mul_assoc, ← mul_assoc (star u), h, hx]
    have e4 : star (u * x) * (u * x) = 1 := by
      rw [star_mul, mul_assoc, ← mul_assoc (star u), hu, one_mul, hx]
    rw [star_sub, sub_mul, mul_sub, mul_sub, e1, e2, e3, e4, sub_self]
  exact sub_eq_zero.1 ((CStarRing.star_mul_self_eq_zero_iff _).1 key)

theorem s_mul_rho_s (hv : IsCuntzFamily v) :
    star (v none) * rhoFamily A v none = (dim G : ℂ)⁻¹ • 1 := by
  simp [rhoFamily, mul_add, Finset.mul_sum, star_mul_eq hv, star_mul_mul hv]

theorem t_mul_rho_s (hv : IsCuntzFamily v) (b : G) :
    star (v (some b)) * rhoFamily A v none = (√(dim G) : ℂ)⁻¹ • v (some b) := by
  simp [rhoFamily, mul_add, Finset.mul_sum, star_mul_eq hv, star_mul_mul hv]

theorem s_mul_rho_t (hv : IsCuntzFamily v) (g : G) :
    star (v none) * rhoFamily A v (some g) = (√(dim G) : ℂ)⁻¹ • star (v (some (-g))) := by
  simp [rhoFamily, mul_add, Finset.mul_sum, mul_assoc, star_mul_mul hv]

theorem t_mul_rho_t (hv : IsCuntzFamily v) (g b : G) :
    star (v (some b)) * rhoFamily A v (some g) =
      (if b = -g then v none * star (v none) else 0) +
        ∑ k, A (b + g) (k + g) • (v (some (g + b + k)) * star (v (some k))) := by
  simp [rhoFamily, mul_add, Finset.mul_sum, mul_assoc, star_mul_mul hv]

theorem t_mul_rho_t_mul_t (hv : IsCuntzFamily v) (c m n : G) :
    star (v (some m)) * (rhoFamily A v (some c) * v (some n)) =
      A (m + c) (n + c) • v (some (c + m + n)) := by
  simp [rho_t_mul_t hv, mul_add, mul_sum, star_mul_mul hv, star_mul_eq hv, apply_ite (star (v (some m)) * ·)]

theorem t_mul_rho_t_mul_s (hv : IsCuntzFamily v) (c m : G) :
    star (v (some m)) * (rhoFamily A v (some c) * v none) = if m = -c then v none else 0 := by
  rw [rho_t_mul_s hv, star_mul_mul hv]
  simp

theorem s_mul_rho_t_mul_t (hv : IsCuntzFamily v) (c n : G) :
    star (v none) * (rhoFamily A v (some c) * v (some n)) =
      if -c = n then (√(dim G) : ℂ)⁻¹ • 1 else 0 := by
  simp [rho_t_mul_t hv, mul_add, mul_sum, star_mul_mul hv, star_mul_eq hv, apply_ite (star (v none) * ·)]

theorem s_mul_rho_t_mul_s (hv : IsCuntzFamily v) (c : G) :
    star (v none) * (rhoFamily A v (some c) * v none) = 0 := by
  rw [rho_t_mul_s hv, star_mul_mul hv]
  simp

/-- The compression of `ρ (ρ s)` to the range of `s`. -/
theorem s_mul_rho_rho_s_mul_s (hv : IsCuntzFamily v) :
    star (v none) * rhoFamily A (rhoFamily A v) none * v none = v none := by
  have h1 : ∀ g, star (v none) * (rhoFamily A v (some g) * rhoFamily A v (some g)) * v none =
      (√(dim G) : ℂ)⁻¹ • v none := fun g => by
    rw [← mul_assoc, s_mul_rho_t hv, mul_assoc, rho_t_mul_s hv, smul_mul_assoc, star_mul_mul hv, if_pos rfl]
  rw [rhoFamily, mul_add, add_mul, mul_smul_comm, s_mul_rho_s hv, mul_smul_comm, mul_sum, smul_mul_assoc,
    smul_mul_assoc, smul_mul_assoc, sum_mul, sum_congr rfl fun g _ => h1 g, sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, one_mul, smul_smul, smul_smul, smul_smul, ← add_smul]
  have h3 := sqrt_dim_inv_mul_self G
  have h4 := dim_inv_eq G
  have h5 : (dim G : ℂ)⁻¹ * (dim G : ℂ)⁻¹ + (√(dim G) : ℂ)⁻¹ * Fintype.card G * (√(dim G) : ℂ)⁻¹ = 1 := by
    linear_combination h4 + Fintype.card G * h3
  rw [h5, one_smul]

/-- The compression of `ρ (ρ (t g))` to the range of `s`. -/
theorem s_mul_rho_rho_t_mul_s (hv : IsCuntzFamily v) (hA : IsSolution A) (g : G) :
    star (v none) * rhoFamily A (rhoFamily A v) (some g) * v none = v (some g) := by
  have h1 : star (v none) * (rhoFamily A v none * star (rhoFamily A v (some (-g)))) * v none =
      ((dim G : ℂ)⁻¹ * (√(dim G) : ℂ)⁻¹) • v (some g) := by
    rw [← mul_assoc, s_mul_rho_s hv, mul_assoc, star_rho_t_mul_s hv, smul_one_mul, smul_smul, neg_neg]
  have h2 : star (v none) * (rhoFamily A v (some (-g)) * rhoFamily A v none *
      star (rhoFamily A v none)) * v none = ((dim G : ℂ)⁻¹ * (dim G : ℂ)⁻¹) • v (some g) := by
    rw [mul_assoc, mul_assoc (_ * _), star_rho_s_mul_s hv, ← mul_assoc, ← mul_assoc, s_mul_rho_t hv, neg_neg,
      smul_mul_assoc, t_mul_rho_s hv, smul_smul, sqrt_dim_inv_mul_self, mul_smul_comm, mul_one, smul_smul]
  have h3 : ∀ h k, star (v none) * (rhoFamily A v (some h) * rhoFamily A v (some (g + h + k)) *
      star (rhoFamily A v (some k))) * v none =
      ((dim G : ℂ)⁻¹ * A (k + g) (h + g)) • v (some g) := fun h k => by
    rw [mul_assoc, mul_assoc (_ * _), star_rho_t_mul_s hv, ← mul_assoc, ← mul_assoc, s_mul_rho_t hv,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, sqrt_dim_inv_mul_self, mul_assoc,
      t_mul_rho_t_mul_t hv, smul_smul, show -h + (g + h + k) = k + g by abel,
      show -k + (g + h + k) = h + g by abel, show g + h + k + -h + -k = g by abel]
  have h4 : ∑ h, ∑ k, A (h + g) (k + g) * A (k + g) (h + g) = Fintype.card G - (dim G : ℂ)⁻¹ := by
    have h5 : ∀ k, ∑ h, A (h + g) k * A k (h + g) = 1 - if k = 0 then (dim G : ℂ)⁻¹ else 0 := fun k => by
      have := hA.sum_mul g g k
      rw [if_pos rfl] at this
      rw [← this]
      exact sum_congr rfl fun h _ => by rw [add_comm g]
    rw [sum_comm]
    refine (Equiv.sum_comp (Equiv.addRight g) fun k => ∑ h, A (h + g) k * A k (h + g)).trans ?_
    simp [h5, sum_sub_distrib]
  have h6 : star (v none) * rhoFamily A (rhoFamily A v) (some g) * v none =
      (√(dim G) : ℂ)⁻¹ • (star (v none) * (rhoFamily A v none * star (rhoFamily A v (some (-g)))) * v none) +
      star (v none) * (rhoFamily A v (some (-g)) * rhoFamily A v none * star (rhoFamily A v none)) * v none +
      ∑ h, ∑ k, A (h + g) (k + g) • (star (v none) * (rhoFamily A v (some h) *
        rhoFamily A v (some (g + h + k)) * star (rhoFamily A v (some k))) * v none) := by
    rw [rhoFamily_some A (rhoFamily A v) g]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
  have h7 : ∑ h, ∑ k, A (h + g) (k + g) * ((dim G : ℂ)⁻¹ * A (k + g) (h + g)) =
      (dim G : ℂ)⁻¹ * (Fintype.card G - (dim G : ℂ)⁻¹) := by
    rw [← h4, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [h6, h1, h2, h3, smul_smul, ← sum_smul, ← add_smul, h7]
  have h8 := sqrt_dim_inv_mul_self G
  have h9 := dim_inv_eq G
  have h10 : (√(dim G) : ℂ)⁻¹ * ((dim G : ℂ)⁻¹ * (√(dim G) : ℂ)⁻¹) + (dim G : ℂ)⁻¹ * (dim G : ℂ)⁻¹ +
      (dim G : ℂ)⁻¹ * (Fintype.card G - (dim G : ℂ)⁻¹) = 1 := by
    linear_combination h9 + (dim G : ℂ)⁻¹ * h8
  rw [h10, one_smul]

/-- The sums of the squares of the moduli of the structure constants. -/
theorem IsSolution.sum_mul_self (hA : IsSolution A) (m : G) :
    ∑ g, A g m * A m g = 1 - if m = 0 then (dim G : ℂ)⁻¹ else 0 := by
  simpa using hA.sum_mul 0 0 m

/-- The compression of `ρ (ρ s)` to the range of `t 0`. -/
theorem t_mul_rho_rho_s_mul_t (hv : IsCuntzFamily v) (hA : IsSolution A) :
    star (v (some 0)) * rhoFamily A (rhoFamily A v) none * v (some 0) = rhoFamily A v none := by
  have h1 : ∀ g, star (v (some 0)) * (rhoFamily A v (some g) * rhoFamily A v (some g)) * v (some 0) =
      (if g = 0 then (√(dim G) : ℂ)⁻¹ • v none else 0) +
        ∑ k, (A g (k + g) * A (k + g) g) • (v (some (k + g)) * v (some (k + g))) := fun g => by
    rw [← mul_assoc, mul_assoc, t_mul_rho_t hv, rho_t_mul_t hv]
    simp [add_mul, mul_add, sum_mul, mul_sum, mul_assoc, star_mul_mul hv, star_mul_eq hv]
    congr 1
    · split_ifs <;> rfl
    · exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm, add_comm g]
  have h2 : ∑ g, ∑ k, (A g (k + g) * A (k + g) g) • (v (some (k + g)) * v (some (k + g))) =
      ∑ y, v (some y) * v (some y) - (dim G : ℂ)⁻¹ • (v (some 0) * v (some 0)) := by
    have h3 : ∀ g, ∑ k, (A g (k + g) * A (k + g) g) • (v (some (k + g)) * v (some (k + g))) =
        ∑ y, (A g y * A y g) • (v (some y) * v (some y)) := fun g =>
      Equiv.sum_comp (Equiv.addRight g) fun y => (A g y * A y g) • (v (some y) * v (some y))
    simp only [h3]
    rw [sum_comm]
    simp [← sum_smul, hA.sum_mul_self, sub_smul]
  rw [rhoFamily_none A (rhoFamily A v)]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul, h1, sum_add_distrib, h2,
    t_mul_rho_s hv, sum_ite_eq', mem_univ, if_true]
  rw [rhoFamily_none, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, sqrt_dim_inv_mul_self,
    mul_comm (_)⁻¹ (√_ : ℂ)⁻¹]
  abel

/-- The compression of the product of three images to the range of `t 0`. -/
theorem t_mul_rho_mul_rho_mul_star_rho_mul_t (hv : IsCuntzFamily v) (hA : IsSolution A) (h a b : G) :
    star (v (some 0)) * (rhoFamily A v (some a) * rhoFamily A v (some (h + a + b)) *
      star (rhoFamily A v (some b))) * v (some 0) =
    (if a = 0 then (A (-h) b * (√(dim G) : ℂ)⁻¹) • (v none * star (v (some (-h)))) else 0) +
    (if b = 0 then A a (-h) • (v (some (-h)) * v none * star (v none)) else 0) +
    ∑ x, ∑ z, (A a x * A z b * A (x + b + h) (z + a + h)) •
      (v (some x) * v (some (h + x + z)) * star (v (some z))) := by
  have e1 : ∀ c n (x : 𝔄), star (v none) * (rhoFamily A v (some c) * (v (some n) * x)) =
      if -c = n then (√(dim G) : ℂ)⁻¹ • x else 0 := fun c n x => by
    rw [← mul_assoc (rhoFamily A v (some c)), ← mul_assoc, s_mul_rho_t_mul_t hv]
    split_ifs <;> simp
  have e2 : ∀ c (x : 𝔄), star (v none) * (rhoFamily A v (some c) * (v none * x)) = 0 := fun c x => by
    rw [← mul_assoc (rhoFamily A v (some c)), ← mul_assoc, s_mul_rho_t_mul_s hv, zero_mul]
  have e3 : ∀ c m (x : 𝔄), star (v (some m)) * (rhoFamily A v (some c) * (v none * x)) =
      if m = -c then v none * x else 0 := fun c m x => by
    rw [← mul_assoc (rhoFamily A v (some c)), ← mul_assoc, t_mul_rho_t_mul_s hv]
    split_ifs <;> simp
  have e4 : ∀ c m n (x : 𝔄), star (v (some m)) * (rhoFamily A v (some c) * (v (some n) * x)) =
      A (m + c) (n + c) • (v (some (c + m + n)) * x) := fun c m n x => by
    rw [← mul_assoc (rhoFamily A v (some c)), ← mul_assoc, t_mul_rho_t_mul_t hv, smul_mul_assoc]
  have e5 : star (v (some 0)) * (rhoFamily A v (some a) * rhoFamily A v (some (h + a + b)) *
      star (rhoFamily A v (some b))) * v (some 0) = star (v (some 0)) * rhoFamily A v (some a) *
        (rhoFamily A v (some (h + a + b)) * (star (rhoFamily A v (some b)) * v (some 0))) := by
    simp only [mul_assoc]
  rw [e5, t_mul_rho_t hv, star_rho_t_mul_t hv hA]
  simp [add_mul, mul_add, sum_mul, mul_sum, mul_assoc, e1, e2, e3, e4, sum_add_distrib]
  rw [← add_assoc, add_comm (ite _ _ _)]
  congr 1
  · congr 1
    · split_ifs with ha
      · rw [smul_smul, ha, neg_zero, zero_add]
      · rfl
    · split_ifs with hb
      · rw [hb, show -0 + (-a + -h) + a = -h by abel, show a + (-0 + (-a + -h)) = -h by abel]
      · rfl
  · -- the indices `x` and `z` are `a + m` and `b + n`
    rw [sum_comm (f := fun x z => _ • (v (some x) * _))]
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun n => ?_
    rw [smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun m => ?_
    rw [Equiv.coe_addLeft, Equiv.coe_addLeft, smul_smul, smul_smul, add_comm n b, add_comm m a,
      show m + (h + a + b) = a + m + b + h by abel, show n + (h + a + b) = b + n + a + h by abel,
      show h + a + b + m + n = h + (a + m) + (b + n) by abel]
    congr 1
    ring

/-- Two sums of products of structure constants. -/
theorem IsSolution.sum_rotate (hA : IsSolution A) (h : G) :
    (∑ b, A h (b + h) * A (-h) b = 1 - if h = 0 then (dim G : ℂ)⁻¹ else 0) ∧
      ∑ a, A (a + h) h * A a (-h) = 1 - if h = 0 then (dim G : ℂ)⁻¹ else 0 := by
  have h1 := hA.sum_mul_self (-h)
  simp only [neg_eq_zero] at h1
  rw [← h1]
  constructor
  · refine sum_congr rfl fun b _ => ?_
    have h2 := hA.rotate h (b + h)
    have h3 := hA.rotate (-(b + h)) (-b)
    rw [show h - (b + h) = -b by abel] at h2
    rw [neg_neg, show -(b + h) - -b = -h by abel] at h3
    rw [← h2, ← h3]
  · refine sum_congr rfl fun a _ => ?_
    rw [← hA.rotate (a + h) h, add_sub_cancel_right, mul_comm]

/-- The compression of `ρ (ρ (t h))` to the range of `t 0`. -/
theorem t_mul_rho_rho_t_mul_t (hv : IsCuntzFamily v) (hA : IsSolution A) (h : G) :
    star (v (some 0)) * rhoFamily A (rhoFamily A v) (some h) * v (some 0) = rhoFamily A v (some h) := by
  have h1 : star (v (some 0)) * (rhoFamily A v none * star (rhoFamily A v (some (-h)))) * v (some 0) =
      (√(dim G) : ℂ)⁻¹ • ((if h = 0 then v (some (-h)) * v none * star (v none) else 0) +
        ∑ z, A z (-h) • (v (some 0) * v (some (h + 0 + z)) * star (v (some z)))) := by
    rw [← mul_assoc, t_mul_rho_s hv, mul_assoc, star_rho_t_mul_t hv hA, smul_mul_assoc, mul_add, mul_sum]
    congr 2
    · by_cases h0 : h = 0 <;> simp [h0, mul_assoc]
    · refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun m => ?_
      rw [Equiv.subRight_apply, mul_smul_comm, mul_assoc, ← sub_eq_add_neg, zero_add, add_zero, add_zero,
        add_sub_cancel, neg_add_eq_sub]
  have h2 : star (v (some 0)) * (rhoFamily A v (some (-h)) * rhoFamily A v none *
      star (rhoFamily A v none)) * v (some 0) =
      (if h = 0 then ((dim G : ℂ)⁻¹ * (√(dim G) : ℂ)⁻¹) • (v none * star (v (some (-h)))) else 0) +
        (dim G : ℂ)⁻¹ • ∑ x, A (-h) x • (v (some x) * v (some (h + x + 0)) * star (v (some 0))) := by
    rw [mul_assoc, mul_assoc (_ * _), star_rho_s_mul_t hv, ← mul_assoc, ← mul_assoc, t_mul_rho_t hv,
      add_mul, add_mul, sum_mul, sum_mul, smul_sum]
    congr 1
    · by_cases h0 : h = 0
      · simp [h0, mul_assoc, s_mul_rho_s hv, smul_smul, mul_comm]
      · simp [h0, Ne.symm h0]
    · refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun m => ?_
      rw [Equiv.subRight_apply, smul_mul_assoc, mul_assoc, t_mul_rho_s hv, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, smul_comm (A _ _), smul_smul, sqrt_dim_inv_mul_self, ← sub_eq_add_neg,
        ← sub_eq_add_neg, add_zero, add_zero, add_sub_cancel, neg_add_eq_sub, zero_sub]
  have h6 : star (v (some 0)) * rhoFamily A (rhoFamily A v) (some h) * v (some 0) =
      (√(dim G) : ℂ)⁻¹ • (star (v (some 0)) * (rhoFamily A v none * star (rhoFamily A v (some (-h)))) *
        v (some 0)) +
      star (v (some 0)) * (rhoFamily A v (some (-h)) * rhoFamily A v none * star (rhoFamily A v none)) *
        v (some 0) +
      ∑ a, ∑ b, A (a + h) (b + h) • (star (v (some 0)) * (rhoFamily A v (some a) *
        rhoFamily A v (some (h + a + b)) * star (rhoFamily A v (some b))) * v (some 0)) := by
    rw [rhoFamily_some A (rhoFamily A v) h]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
  have h3 : ∑ a, ∑ b, A (a + h) (b + h) • (star (v (some 0)) * (rhoFamily A v (some a) *
      rhoFamily A v (some (h + a + b)) * star (rhoFamily A v (some b))) * v (some 0)) =
      ((1 - if h = 0 then (dim G : ℂ)⁻¹ else 0) * (√(dim G) : ℂ)⁻¹) • (v none * star (v (some (-h)))) +
      (1 - if h = 0 then (dim G : ℂ)⁻¹ else 0) • (v (some (-h)) * v none * star (v none)) +
      ∑ x, ∑ z, (∑ a, ∑ b, A (a + h) (b + h) * A a x * A z b * A (x + b + h) (z + a + h)) •
        (v (some x) * v (some (h + x + z)) * star (v (some z))) := by
    simp only [t_mul_rho_mul_rho_mul_star_rho_mul_t hv hA, smul_add, sum_add_distrib]
    obtain ⟨q1, q2⟩ := hA.sum_rotate h
    congr 1
    · congr 1
      · simp only [smul_ite, smul_zero]
        rw [sum_comm]
        simp only [sum_ite_eq', mem_univ, if_true, smul_smul, zero_add, ← sum_smul, ← q1, sum_mul, mul_assoc]
      · simp only [smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true, smul_smul, zero_add, ← sum_smul, q2]
    · simp only [smul_sum, smul_smul, sum_smul]
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      simp only [mul_assoc]
  have h4 : ∑ x, ∑ z, A (x + h) (z + h) • (v (some x) * v (some (h + x + z)) * star (v (some z))) =
      (dim G : ℂ)⁻¹ • ∑ z, A z (-h) • (v (some 0) * v (some (h + 0 + z)) * star (v (some z))) +
      (dim G : ℂ)⁻¹ • ∑ x, A (-h) x • (v (some x) * v (some (h + x + 0)) * star (v (some 0))) +
      ∑ x, ∑ z, (∑ a, ∑ b, A (a + h) (b + h) * A a x * A z b * A (x + b + h) (z + a + h)) •
        (v (some x) * v (some (h + x + z)) * star (v (some z))) := by
    have h5 : ∀ x z, A (x + h) (z + h) • (v (some x) * v (some (h + x + z)) * star (v (some z))) =
        (if x = 0 then ((dim G : ℂ)⁻¹ * A z (-h)) • (v (some x) * v (some (h + x + z)) *
          star (v (some z))) else 0) +
        (if z = 0 then ((dim G : ℂ)⁻¹ * A (-h) x) • (v (some x) * v (some (h + x + z)) *
          star (v (some z))) else 0) +
        (∑ a, ∑ b, A (a + h) (b + h) * A a x * A z b * A (x + b + h) (z + a + h)) •
          (v (some x) * v (some (h + x + z)) * star (v (some z))) := fun x z => by
      rw [← hA.quartic h x z, add_smul, add_smul, ite_smul, ite_smul, zero_smul]
    simp only [h5, sum_add_distrib]
    congr 2
    · rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, if_true, smul_sum, smul_smul]
    · simp only [sum_ite_eq', mem_univ, if_true, smul_sum, smul_smul]
  rw [h6, h1, h2, h3, rhoFamily_some, h4, smul_smul, sqrt_dim_inv_mul_self]
  split_ifs <;> module

/-- The element `s` intertwines the identity and `ρ ρ`. -/
theorem rho_rho_mul_s (hv : IsCuntzFamily v) (hA : IsSolution A) (i : Option G) :
    rhoFamily A (rhoFamily A v) i * v none = v none * v i := by
  have hr := isCuntzFamily_rhoFamily hv hA
  refine mul_eq_mul_of_compression (hv.star_mul_self _) ((isCuntzFamily_rhoFamily hr hA).star_mul_self i)
    (hv.star_mul_self i) ?_
  cases i
  exacts [s_mul_rho_rho_s_mul_s hv, s_mul_rho_rho_t_mul_s hv hA _]

/-- The element `t 0` intertwines `ρ` and `ρ ρ`. -/
theorem rho_rho_mul_t_zero (hv : IsCuntzFamily v) (hA : IsSolution A) (i : Option G) :
    rhoFamily A (rhoFamily A v) i * v (some 0) = v (some 0) * rhoFamily A v i := by
  have hr := isCuntzFamily_rhoFamily hv hA
  refine mul_eq_mul_of_compression (hv.star_mul_self _) ((isCuntzFamily_rhoFamily hr hA).star_mul_self i)
    (hr.star_mul_self i) ?_
  cases i
  exacts [t_mul_rho_rho_s_mul_t hv hA, t_mul_rho_rho_t_mul_t hv hA _]

end Square

/-! ### The action of the group -/

section Action

variable {𝔄 : Type*}

omit [Fintype G] in
theorem alphaFamily_zero (v : Option G → 𝔄) : alphaFamily 0 v = v := by
  funext i
  cases i <;> simp [alphaFamily]

omit [Fintype G] in
theorem alphaFamily_add (g h : G) (v : Option G → 𝔄) :
    alphaFamily (g + h) v = alphaFamily g (alphaFamily h v) := by
  funext i
  cases i
  · rfl
  · simp only [alphaFamily, Option.map_some]
    congr 2
    abel

/-- The images of a Cuntz family under an automorphism are a Cuntz family. -/
theorem isCuntzFamily_alphaFamily [Ring 𝔄] [StarRing 𝔄] {v : Option G → 𝔄} (hv : IsCuntzFamily v)
    (g : G) : IsCuntzFamily (alphaFamily g v) where
  star_mul_self i := hv.star_mul_self _
  star_mul_of_ne {i j} hij := by
    refine hv.star_mul_of_ne fun h => hij ?_
    exact Option.map_injective (add_left_injective (g + g)) h
  sum_mul_star := by
    rw [← hv.sum_mul_star]
    exact Equiv.sum_comp (Equiv.optionCongr (Equiv.addRight (g + g))) fun i => v i * star (v i)

/-- The formulas for `α g ρ` and `ρ α (-g)` agree. -/
theorem rhoFamily_alphaFamily [Ring 𝔄] [StarRing 𝔄] [Module ℂ 𝔄] (A : G → G → ℂ) (g : G)
    (v : Option G → 𝔄) : rhoFamily A (alphaFamily g v) = alphaFamily (-g) (rhoFamily A v) := by
  funext i
  cases i with
  | none =>
    simp only [rhoFamily, alphaFamily, Option.map_none, Option.map_some]
    congr 2
    exact Equiv.sum_comp (Equiv.addRight (g + g)) fun h => v (some h) * v (some h)
  | some h =>
    simp only [rhoFamily, alphaFamily, Option.map_none, Option.map_some]
    rw [show -(h + (-g + -g)) = -h + (g + g) by abel]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (g + g)) _ _ fun x => ?_
    refine Fintype.sum_equiv (Equiv.addRight (g + g)) _ _ fun z => ?_
    rw [Equiv.coe_addRight]
    rw [show x + (g + g) + (h + (-g + -g)) = x + h by abel,
      show z + (g + g) + (h + (-g + -g)) = z + h by abel,
      show h + (-g + -g) + (x + (g + g)) + (z + (g + g)) = h + x + z + (g + g) by abel]

/-- When the order of the group is odd, the element `t g` intertwines `α g ρ` and `ρ ρ`. -/
theorem rho_rho_mul_t [DecidableEq G] [CStarAlgebra 𝔄] {v : Option G → 𝔄} {A : G → G → ℂ}
    (hv : IsCuntzFamily v) (hA : IsSolution A) {g : G} (hg : ∃ k, k + k = g) (i : Option G) :
    rhoFamily A (rhoFamily A v) i * v (some g) = v (some g) * alphaFamily (-g) (rhoFamily A v) i := by
  obtain ⟨k, rfl⟩ := hg
  have h := rho_rho_mul_t_zero (isCuntzFamily_alphaFamily hv k) hA (i.map (· + (-k + -k)))
  rw [rhoFamily_alphaFamily, rhoFamily_alphaFamily, neg_neg] at h
  have h1 : alphaFamily k v (some 0) = v (some (k + k)) := by simp [alphaFamily]
  have h2 : alphaFamily k (rhoFamily A (rhoFamily A v)) (i.map (· + (-k + -k))) =
      rhoFamily A (rhoFamily A v) i := by
    cases i
    · rfl
    · simp only [alphaFamily, Option.map_some]
      congr 2
      abel
  have h3 : alphaFamily (-k) (rhoFamily A v) (i.map (· + (-k + -k))) =
      alphaFamily (-(k + k)) (rhoFamily A v) i := by
    cases i
    · rfl
    · simp only [alphaFamily, Option.map_some]
      congr 2
      abel
  rwa [h1, h2, h3] at h

end Action

end Published2.Izumi

import Canon.Lemmas.Cuntz.Grading
import Canon.Lemmas.Links2.Izumi.OrderThree
import Canon.Lemmas.Links2.Proofs.Cuntz.Lift
import Canon.Published2.Izumi.System

/-!
# Intertwiners of an Izumi system

Let the isometries `s` and `t g` of an Izumi system for the group of order three generate the
algebra. Then the endomorphisms `α k` and `α k ρ` have no intertwiners but scalars, and those from
them to `ρ ρ` are the multiples of `s` and of `t k`. This determines the image of `t 0` under `ρ` up
to finitely many scalars.

## Main results

* `exists_eq_smul_one`, `exists_eq_smul_one_of_rho`: the scalars.
* `exists_eq_smul_s`, `exists_eq_smul_t`: the intertwiners to `ρ ρ`.
-/

noncomputable section

namespace Published2.Links.IzumiSystem

open Cuntz

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (S : IzumiSystem (ZMod 3) A)

/-! ### The Cuntz family -/

/-- The isometries of an official Izumi system as one family. -/
def family (i : Option (ZMod 3)) : A := i.elim S.s S.t

/-- The isometries are a Cuntz family in the sense of the proofs. -/
theorem isCuntzFamily : Cuntz.IsCuntzFamily (family S) :=
  CuntzAlgebra.isCuntzFamily_iff.2 S.isCuntzFamily

theorem star_s_mul_s : star S.s * S.s = 1 := S.isCuntzFamily.star_mul_self none

theorem star_s_mul_t (g : ZMod 3) : star S.s * S.t g = 0 :=
  S.isCuntzFamily.star_mul_of_ne (i := none) (j := some g) (by simp)

theorem star_t_mul_s (g : ZMod 3) : star (S.t g) * S.s = 0 :=
  S.isCuntzFamily.star_mul_of_ne (i := some g) (j := none) (by simp)

theorem star_t_mul_t (g h : ZMod 3) : star (S.t g) * S.t h = if g = h then 1 else 0 := by
  split_ifs with hgh
  · exact hgh ▸ S.isCuntzFamily.star_mul_self (some g)
  · exact S.isCuntzFamily.star_mul_of_ne (i := some g) (j := some h) (by simpa using hgh)

theorem sum_mul_star : S.s * star S.s + ∑ g, S.t g * star (S.t g) = 1 := by
  have := S.isCuntzFamily.sum_mul_star
  rwa [Fintype.sum_option] at this

/-- An element is the sum of its parts in the ranges of the isometries. -/
theorem eq_sum (y : A) : y = S.s * (star S.s * y) + ∑ g, S.t g * (star (S.t g) * y) := by
  conv_lhs => rw [← one_mul y, ← sum_mul_star S]
  simp only [add_mul, Finset.sum_mul, mul_assoc]

/-! ### Compressions -/

/-- The adjoint of a power of `s`, times a shorter word. -/
theorem star_s_pow_mul_wordProd {μ : List (Option (ZMod 3))} {n : ℕ} (h : μ.length ≤ n) :
    star S.s ^ n * wordProd (family S) μ =
      if ∀ i ∈ μ, i = none then star S.s ^ (n - μ.length) else 0 := by
  induction μ generalizing n with
  | nil => simp
  | cons i μ ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by simp at h; omega)
    rw [wordProd_cons, pow_succ, mul_assoc, ← mul_assoc (star S.s)]
    rcases i with _ | g
    · rw [show family S none = S.s from rfl, star_s_mul_s, one_mul, ih (by simpa using h)]
      simp
    · rw [show family S (some g) = S.t g from rfl, star_s_mul_t, zero_mul, mul_zero]
      simp

/-- Powers of `s` and of its adjoint between two isometries `t g` and `t h`. -/
theorem star_t_mul_pow_mul_pow_mul_t (g h : ZMod 3) (p q : ℕ) :
    star (S.t g) * (star S.s ^ p * S.s ^ q) * S.t h = if p = q ∧ g = h then 1 else 0 := by
  induction p generalizing q with
  | zero =>
    rcases q with _ | q
    · simp [star_t_mul_t]
    · simp [pow_succ', ← mul_assoc, star_t_mul_s]
  | succ p ih =>
    rcases q with _ | q
    · simp [pow_succ, mul_assoc, star_s_mul_t]
    · rw [pow_succ, pow_succ', mul_assoc (star S.s ^ p), ← mul_assoc (star S.s), star_s_mul_s,
        one_mul, ih]
      simp

/-- The compressions of an element by high powers of `s` do not depend on the power, and their
compressions by the isometries `t g` are scalars. -/
theorem exists_compress (hS : Submodule.span ℂ (Set.range (wordUnit (family S))) = ⊤) (x : A) :
    ∃ n₀, ∀ n ≥ n₀, star S.s ^ (n + 1) * x * S.s ^ (n + 1) = star S.s ^ n * x * S.s ^ n ∧
      ∃ c : ℂ, ∀ g h, star (S.t g) * (star S.s ^ n * x * S.s ^ n) * S.t h =
        if g = h then c • 1 else 0 := by
  have hx : x ∈ Submodule.span ℂ (Set.range (wordUnit (family S))) := hS ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨μ, ν⟩, rfl⟩ := hx
    refine ⟨max μ.length ν.length, fun n hn => ?_⟩
    have h1 (n) (hn : max μ.length ν.length ≤ n) :
        star S.s ^ n * wordUnit (family S) (μ, ν) * S.s ^ n =
          if (∀ i ∈ μ, i = none) ∧ ∀ i ∈ ν, i = none then
            star S.s ^ (n - μ.length) * S.s ^ (n - ν.length) else 0 := by
      have h2 := star_s_pow_mul_wordProd S (μ := μ) (n := n) (le_trans (le_max_left _ _) hn)
      have h3 := congrArg star
        (star_s_pow_mul_wordProd S (μ := ν) (n := n) (le_trans (le_max_right _ _) hn))
      rw [star_mul, star_pow, star_star] at h3
      rw [wordUnit, ← mul_assoc, h2, mul_assoc, h3, apply_ite star, star_pow, star_star, star_zero,
        ite_and, ite_mul, mul_ite, mul_zero, zero_mul]
    rw [h1 n hn, h1 (n + 1) (hn.trans (Nat.le_succ n))]
    by_cases h : (∀ i ∈ μ, i = none) ∧ ∀ i ∈ ν, i = none
    · rw [if_pos h, if_pos h]
      refine ⟨?_, if n - μ.length = n - ν.length then 1 else 0, fun g h => ?_⟩
      · rw [Nat.succ_sub (le_trans (le_max_left _ _) hn),
          Nat.succ_sub (le_trans (le_max_right _ _) hn), pow_succ, pow_succ', mul_assoc,
          ← mul_assoc (star S.s), star_s_mul_s, one_mul]
      · rw [star_t_mul_pow_mul_pow_mul_t]
        split_ifs <;> simp_all
    · rw [if_neg h, if_neg h]
      exact ⟨rfl, 0, fun g h => by simp⟩
  | zero => exact ⟨0, fun n _ => ⟨by simp, 0, fun g h => by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, h₁⟩ := hx
    obtain ⟨n₂, h₂⟩ := hy
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    obtain ⟨h3, c₁, h4⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨h5, c₂, h6⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    refine ⟨by simp only [mul_add, add_mul, h3, h5], c₁ + c₂, fun g h => ?_⟩
    simp only [mul_add, add_mul, h4, h6]
    split_ifs <;> simp [add_smul]
  | smul a x _ hx =>
    obtain ⟨n₁, h₁⟩ := hx
    refine ⟨n₁, fun n hn => ?_⟩
    obtain ⟨h3, c₁, h4⟩ := h₁ n hn
    refine ⟨by simp only [mul_smul_comm, smul_mul_assoc, h3], a * c₁, fun g h => ?_⟩
    simp only [mul_smul_comm, smul_mul_assoc, h4]
    split_ifs <;> simp [mul_smul]

/-! ### Intertwiners -/

/-- The isometry `s` is an intertwiner from the identity to `ρ ρ`. -/
theorem star_s_mul_rho_rho (x : A) : star S.s * S.rho (S.rho x) = x * star S.s := by
  simp [S.rho_rho, mul_add, Finset.mul_sum, ← mul_assoc, star_s_mul_s, star_s_mul_t]

/-- The isometry `t g` is an intertwiner from `α g ρ` to `ρ ρ`. -/
theorem star_t_mul_rho_rho (g : ZMod 3) (x : A) :
    star (S.t g) * S.rho (S.rho x) = S.alpha g (S.rho x) * star (S.t g) := by
  simp [S.rho_rho, mul_add, Finset.mul_sum, ← mul_assoc, star_t_mul_s, star_t_mul_t]

theorem rho_rho_mul_s (x : A) : S.rho (S.rho x) * S.s = S.s * x := by
  simpa [← map_star] using congrArg star (star_s_mul_rho_rho S (star x))

theorem rho_rho_mul_t (g : ZMod 3) (x : A) :
    S.rho (S.rho x) * S.t g = S.t g * S.alpha g (S.rho x) := by
  simpa [← map_star] using congrArg star (star_t_mul_rho_rho S g (star x))

theorem rho_alpha (g : ZMod 3) (x : A) : S.rho (S.alpha g x) = S.alpha (-g) (S.rho x) := by
  rw [S.alpha_rho, neg_neg]

theorem alpha_neg_alpha (g : ZMod 3) (x : A) : S.alpha (-g) (S.alpha g x) = x := by
  rw [← S.alpha_add, neg_add_cancel, S.alpha_zero]

theorem alpha_alpha_neg (g : ZMod 3) (x : A) : S.alpha g (S.alpha (-g) x) = x := by
  rw [← S.alpha_add, add_neg_cancel, S.alpha_zero]

theorem star_s_mul_rho_s : star S.s * S.rho S.s = (Izumi.dim (ZMod 3) : ℂ)⁻¹ • 1 := by
  simp [S.rho_s, mul_add, Finset.mul_sum, ← mul_assoc, star_s_mul_s, star_s_mul_t]

theorem star_t_mul_rho_s (g : ZMod 3) :
    star (S.t g) * S.rho S.s = (√(Izumi.dim (ZMod 3)) : ℂ)⁻¹ • S.t g := by
  simp [S.rho_s, mul_add, Finset.mul_sum, ← mul_assoc, star_t_mul_s, star_t_mul_t]

variable (hS : Submodule.span ℂ (Set.range (wordUnit (family S))) = ⊤)

include hS in
/-- The center and the intertwiners from the action to the identity. -/
theorem exists_eq_smul_one {k : ZMod 3} {y : A} (h : ∀ x, x * y = y * S.alpha k x) :
    ∃ c : ℂ, y = c • 1 ∧ (k ≠ 0 → c = 0) := by
  have h1 : star S.s * y * S.s = y := by
    have := h S.s
    rw [S.alpha_s] at this
    rw [mul_assoc, ← this, ← mul_assoc, star_s_mul_s, one_mul]
  have h2 (n : ℕ) : star S.s ^ n * y * S.s ^ n = y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ']
      calc _ = star S.s ^ n * (star S.s * y * S.s) * S.s ^ n := by simp only [mul_assoc]
        _ = y := by rw [h1, ih]
  obtain ⟨n, hn⟩ := exists_compress S hS y
  obtain ⟨-, c, hc⟩ := hn n le_rfl
  rw [h2] at hc
  have h3 := hc 0 (k + k)
  rw [mul_assoc, ← zero_add (k + k), ← S.alpha_t, ← h, ← mul_assoc, star_t_mul_t, if_pos rfl,
    one_mul, zero_add] at h3
  by_cases hk : k = 0
  · exact ⟨c, by simpa [hk] using h3, fun h => absurd hk h⟩
  · refine ⟨0, ?_, fun _ => rfl⟩
    have h4 : ∀ k : ZMod 3, k ≠ 0 → ¬ (0 : ZMod 3) = k + k := by decide
    rw [h3, if_neg (h4 k hk), zero_smul]

include hS in
/-- The endomorphisms `α k ρ` do not contain the identity. -/
theorem eq_zero_of_rho_mul {k : ZMod 3} {y : A}
    (h : ∀ x, S.alpha k (S.rho x) * y = y * x) : y = 0 := by
  have hd : (Izumi.dim (ZMod 3) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Izumi.coe_dim_ne_zero _)
  have h1 : star S.s * y * S.s = (Izumi.dim (ZMod 3) : ℂ)⁻¹ • y := by
    have := h S.s
    rw [S.alpha_rho, S.alpha_s] at this
    rw [mul_assoc, ← this, ← mul_assoc, star_s_mul_rho_s, smul_mul_assoc, one_mul]
  have h2 (n : ℕ) : star S.s ^ n * y * S.s ^ n = ((Izumi.dim (ZMod 3) : ℂ)⁻¹) ^ n • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ']
      calc _ = star S.s ^ n * (star S.s * y * S.s) * S.s ^ n := by simp only [mul_assoc]
        _ = _ := by rw [h1, mul_smul_comm, smul_mul_assoc, ih, smul_smul, pow_succ']
  obtain ⟨n, hn⟩ := exists_compress S hS y
  have h3 := (hn n le_rfl).1
  rw [h2, h2, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, pow_succ,
    mul_eq_left₀ (pow_ne_zero n hd), inv_eq_one] at h3
  refine h3.resolve_left fun h4 => ?_
  have h5 := Izumi.dim_sq (ZMod 3)
  have h6 : Izumi.dim (ZMod 3) = 1 := by exact_mod_cast h4
  norm_num [h6, ZMod.card] at h5

include hS in
/-- The endomorphisms `α k ρ` are not contained in the identity. -/
theorem eq_zero_of_mul_rho {k : ZMod 3} {y : A}
    (h : ∀ x, x * y = y * S.alpha k (S.rho x)) : y = 0 := by
  refine star_eq_zero.1 (eq_zero_of_rho_mul S hS (k := k) fun x => ?_)
  simpa [← map_star] using (congrArg star (h (star x))).symm

include hS in
/-- The intertwiners from the action to `ρ ρ`. -/
theorem exists_eq_smul_s {k : ZMod 3} {y : A} (h : ∀ x, S.rho (S.rho x) * y = y * S.alpha k x) :
    ∃ c : ℂ, y = c • S.s ∧ (k ≠ 0 → c = 0) := by
  obtain ⟨c, hc, hk⟩ := exists_eq_smul_one S hS (k := k) (y := star S.s * y) fun x => by
    rw [← mul_assoc, ← star_s_mul_rho_rho, mul_assoc, h, mul_assoc]
  refine ⟨c, ?_, hk⟩
  have ht (g : ZMod 3) : star (S.t g) * y = 0 :=
    eq_zero_of_rho_mul S hS (k := g + k) fun x => by
      have h1 := h (S.alpha (-k) x)
      rw [alpha_alpha_neg] at h1
      rw [mul_assoc, ← h1, ← mul_assoc, ← mul_assoc, star_t_mul_rho_rho, S.alpha_add, S.alpha_rho k]
  rw [eq_sum S y, hc]
  simp [ht]

include hS in
/-- The intertwiners between the endomorphisms `α k ρ`. -/
theorem exists_eq_smul_one_of_rho {k : ZMod 3} {y : A}
    (h : ∀ x, S.rho x * y = y * S.alpha k (S.rho x)) : ∃ c : ℂ, y = c • 1 ∧ (k ≠ 0 → c = 0) := by
  obtain ⟨c, hc, hk⟩ := exists_eq_smul_s S hS (k := -k) (y := S.rho y * S.s) fun x => by
    have h1 : S.alpha (-k) (S.rho (S.rho x)) * S.s = S.s * S.alpha (-k) x := by
      rw [← S.alpha_s (-k), ← map_mul, rho_rho_mul_s, map_mul, S.alpha_s]
    rw [← mul_assoc, ← map_mul, h, map_mul, rho_alpha, mul_assoc, h1, mul_assoc]
  refine ⟨c, ?_, fun h => hk (neg_ne_zero.2 h)⟩
  have h2 := congrArg (star S.s * ·) (congrArg S.rho hc)
  simp only [map_mul, map_smul, mul_smul_comm, star_s_mul_rho_s] at h2
  rw [← mul_assoc, star_s_mul_rho_rho, mul_assoc, star_s_mul_rho_s, mul_smul_comm, mul_one,
    smul_comm] at h2
  exact smul_right_injective A (inv_ne_zero (Izumi.coe_dim_ne_zero (ZMod 3))) h2

include hS in
/-- The intertwiners from the endomorphisms `α k ρ` to `ρ ρ`. -/
theorem exists_eq_smul_t {k : ZMod 3} {y : A}
    (h : ∀ x, S.rho (S.rho x) * y = y * S.alpha k (S.rho x)) : ∃ c : ℂ, y = c • S.t k := by
  have hs : star S.s * y = 0 := eq_zero_of_mul_rho S hS (k := k) fun x => by
    rw [← mul_assoc, ← star_s_mul_rho_rho, mul_assoc, h, mul_assoc]
  have ht (g : ZMod 3) : ∃ c : ℂ, star (S.t g) * y = c • 1 ∧ (-g + k ≠ 0 → c = 0) := by
    have h1 (x : A) : S.alpha g (S.rho x) * (star (S.t g) * y) =
        star (S.t g) * y * S.alpha k (S.rho x) := by
      rw [← mul_assoc, ← star_t_mul_rho_rho, mul_assoc, h, mul_assoc]
    generalize star (S.t g) * y = z at h1 ⊢
    obtain ⟨c, hc, hk⟩ := exists_eq_smul_one_of_rho S hS (k := -g + k) (y := S.alpha (-g) z)
      fun x => by rw [S.alpha_add, ← map_mul, ← h1, map_mul, alpha_neg_alpha]
    exact ⟨c, by rw [← alpha_alpha_neg S g z, hc, map_smul, map_one], hk⟩
  choose c hc hk using ht
  refine ⟨c k, ?_⟩
  rw [eq_sum S y, hs, mul_zero, zero_add, Finset.sum_eq_single k]
  · rw [hc, mul_smul_comm, mul_one]
  · intro g _ hg
    rw [hc, hk g fun h => hg (neg_add_eq_zero.1 h), zero_smul, mul_zero]
  · simp

/-! ### The image of `t 0` -/

/-- The image of `t 0` is an intertwiner from `ρ ρ` to `ρ ρ ρ`. -/
theorem rho_rho_rho_mul (x : A) :
    S.rho (S.rho (S.rho x)) * S.rho (S.t 0) = S.rho (S.t 0) * S.rho (S.rho x) := by
  rw [← map_mul, rho_rho_mul_t, S.alpha_zero, map_mul]

include hS in
/-- The image of `t 0` has no part from the range of `s` to that of `s`. -/
theorem star_s_mul_rho_t_mul_s : star S.s * (S.rho (S.t 0) * S.s) = 0 :=
  eq_zero_of_rho_mul S hS (k := 0) fun x => by
    rw [S.alpha_zero, ← mul_assoc, ← star_s_mul_rho_rho, mul_assoc, ← mul_assoc _ (S.rho (S.t 0)),
      rho_rho_rho_mul, mul_assoc, rho_rho_mul_s, mul_assoc, mul_assoc]

include hS in
/-- The part of the image of `t 0` from the range of `t k` to that of `s`. -/
theorem star_s_mul_rho_t_mul_t (k : ZMod 3) :
    ∃ c : ℂ, star S.s * (S.rho (S.t 0) * S.t k) = c • 1 := by
  obtain ⟨c, hc, -⟩ := exists_eq_smul_one_of_rho S hS (k := k)
    (y := star S.s * (S.rho (S.t 0) * S.t k)) fun x => by
      rw [← mul_assoc, ← star_s_mul_rho_rho, mul_assoc, ← mul_assoc _ (S.rho (S.t 0)),
        rho_rho_rho_mul, mul_assoc, rho_rho_mul_t, mul_assoc, mul_assoc]
  exact ⟨c, hc⟩

include hS in
/-- The part of the image of `t 0` from the range of `s` to that of `t h`. -/
theorem star_t_mul_rho_t_mul_s (h : ZMod 3) :
    ∃ c : ℂ, star (S.t h) * (S.rho (S.t 0) * S.s) = c • S.s ∧ (h ≠ 0 → c = 0) := by
  have h1 (x : A) : S.alpha h (S.rho (S.rho x)) * (star (S.t h) * (S.rho (S.t 0) * S.s)) =
      star (S.t h) * (S.rho (S.t 0) * S.s) * x := by
    rw [← mul_assoc, ← star_t_mul_rho_rho, mul_assoc, ← mul_assoc _ (S.rho (S.t 0)),
      rho_rho_rho_mul, mul_assoc, rho_rho_mul_s, mul_assoc, mul_assoc]
  generalize star (S.t h) * (S.rho (S.t 0) * S.s) = z at h1 ⊢
  obtain ⟨c, hc, hk⟩ := exists_eq_smul_s S hS (k := -h) (y := S.alpha (-h) z) fun x => by
    rw [← map_mul, ← h1, map_mul, alpha_neg_alpha]
  exact ⟨c, by rw [← alpha_alpha_neg S h z, hc, map_smul, S.alpha_s], fun h => hk (neg_ne_zero.2 h)⟩

include hS in
/-- The part of the image of `t 0` from the range of `t k` to that of `t h`. -/
theorem star_t_mul_rho_t_mul_t (h k : ZMod 3) :
    ∃ c : ℂ, ∃ m, star (S.t h) * (S.rho (S.t 0) * S.t k) = c • S.t m := by
  have h1 (x : A) : S.alpha h (S.rho (S.rho x)) * (star (S.t h) * (S.rho (S.t 0) * S.t k)) =
      star (S.t h) * (S.rho (S.t 0) * S.t k) * S.alpha k (S.rho x) := by
    rw [← mul_assoc, ← star_t_mul_rho_rho, mul_assoc, ← mul_assoc _ (S.rho (S.t 0)),
      rho_rho_rho_mul, mul_assoc, rho_rho_mul_t, mul_assoc, mul_assoc]
  generalize star (S.t h) * (S.rho (S.t 0) * S.t k) = z at h1 ⊢
  obtain ⟨c, hc⟩ := exists_eq_smul_t S hS (k := -h + k) (y := S.alpha (-h) z) fun x => by
    rw [S.alpha_add, ← map_mul, ← h1, map_mul, alpha_neg_alpha]
  exact ⟨c, _, by rw [← alpha_alpha_neg S h z, hc, map_smul, S.alpha_t]⟩

end Published2.Links.IzumiSystem

/-
The operators of the trivial connection over the round cylinder and the derivatives along its frame
bound each other.
-/
import Canon.Lemmas.InstantonFloer.TrivialConnection.FrameAlgebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Elliptic estimates from the commutators of a frame

The left-invariant frame of the 3-sphere acts on functions by three antisymmetric operators with the
commutators `[e₀, e₁] = 2 e₂`, `[e₁, e₂] = 2 e₀`, `[e₂, e₀] = 2 e₁`.  For the symbol `K₀` of the
Hessian of the Chern-Simons functional and an antisymmetric operator `τ` that commutes with the
frame, the square of the norm of `(τ + K₀) u` is the sum of those of the derivatives of the
components of `u`, up to products of `u` with one derivative.  So the operator and the derivatives
bound each other, up to `u` itself, and terms of order zero do not change this.

## Main definitions

* `SingularInstanton.TrivialConnection.frameGradient`: the derivatives, with terms of order zero.

## Main results

* `SingularInstanton.TrivialConnection.IsFrameAction.exists_inner_le`: the estimates.
-/

open scoped RealInnerProductSpace

namespace SingularInstanton.TrivialConnection

variable {E : Type*} [SeminormedAddCommGroup E]

private theorem norm_add_sq_le (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans add_sq_le

variable [InnerProductSpace ℝ E]

private theorem norm_sum_smul_sq_le {ι : Type*} [Fintype ι] (k : ι → ℝ) (Q : ι → E) :
    ‖∑ i, k i • Q i‖ ^ 2 ≤ (∑ i, k i ^ 2) * ∑ i, ‖Q i‖ ^ 2 := by
  have h1 : ‖∑ i, k i • Q i‖ ≤ ∑ i, |k i| * ‖Q i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_smul _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |k i|) fun i => ‖Q i‖
  simp only [sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

section Estimates

variable {e : Fin 3 → E → E} {τ : E → E}
  (hc : ∀ a f g, ⟪e a f, e (a + 1) g⟫ - ⟪e (a + 1) f, e a g⟫ = -(2 * ⟪f, e (a + 2) g⟫))
  (h2 : ∀ a f g, ⟪τ f, e a g⟫ = ⟪e a f, τ g⟫)
include hc h2

/-- The square of the norm of the image, through those of the derivatives. -/
private theorem norm_sq_frame_eq (g : E) (b : Fin 3 → E) :
    ‖τ g + ∑ a, e a (b a)‖ ^ 2 +
        ∑ a, ‖τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g)‖ ^ 2 =
      ‖τ g‖ ^ 2 + ∑ a, ‖τ (b a)‖ ^ 2 + ∑ a, (‖e a g‖ ^ 2 + ∑ c, ‖e a (b c)‖ ^ 2) -
        4 * ∑ a, (⟪b a, e a g⟫ + ⟪b (a + 1), e a (b (a + 2))⟫) := by
  have s1 : ∀ x y z w : E, ‖x + (y + z + w)‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * ⟪x, y⟫ + 2 * ⟪x, z⟫ + 2 * ⟪x, w⟫ + 2 * ⟪y, z⟫ +
        2 * ⟪y, w⟫ + 2 * ⟪z, w⟫ := fun x y z w => by
    simp only [norm_add_sq_real, inner_add_left, inner_add_right]
    ring
  have s2 : ∀ x y z w : E, ‖x + (y - z - w)‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * ⟪x, y⟫ - 2 * ⟪x, z⟫ - 2 * ⟪x, w⟫ - 2 * ⟪y, z⟫ -
        2 * ⟪y, w⟫ + 2 * ⟪z, w⟫ := fun x y z w => by
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, inner_sub_right]
    ring
  have f1 : (1 : Fin 3) + 1 = 2 := rfl
  have f2 : (1 : Fin 3) + 2 = 0 := rfl
  have f3 : (2 : Fin 3) + 1 = 0 := rfl
  have f4 : (2 : Fin 3) + 2 = 1 := rfl
  have c0 := fun f g => hc 0 f g
  have c1 := fun f g => hc 1 f g
  have c2 := fun f g => hc 2 f g
  simp only [zero_add, f1, f2, f3, f4] at c0 c1 c2
  have h3 : ∀ a f g, ⟪τ f, e a g⟫ = ⟪τ g, e a f⟫ := fun a f g =>
    (h2 a f g).trans (real_inner_comm _ _)
  simp only [Fin.sum_univ_three, s1, s2, zero_add, f1, f2, f3, f4]
  linarith [c0 (b 0) (b 1), c1 (b 1) (b 2), c2 (b 2) (b 0), c0 (b 2) g, c1 (b 0) g, c2 (b 1) g,
    real_inner_comm (e 1 (b 0)) (e 0 (b 1)), real_inner_comm (e 2 (b 1)) (e 1 (b 2)),
    real_inner_comm (e 0 (b 2)) (e 2 (b 0)), real_inner_comm (e 2 (b 2)) (e 0 (b 0)),
    h3 0 g (b 0), h3 1 g (b 1), h3 2 g (b 2), h3 1 (b 0) (b 2), h3 2 (b 0) (b 1),
    h3 0 (b 1) (b 2)]

/-- **The elliptic estimates**: the image and the derivatives bound each other. -/
private theorem frame_estimates (g : E) (b : Fin 3 → E) :
    let D := ‖τ g + ∑ a, e a (b a)‖ ^ 2 +
      ∑ a, ‖τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g)‖ ^ 2
    let N := ‖g‖ ^ 2 + ∑ a, ‖b a‖ ^ 2
    let T := ‖τ g‖ ^ 2 + ∑ a, ‖τ (b a)‖ ^ 2 + ∑ a, (‖e a g‖ ^ 2 + ∑ c, ‖e a (b c)‖ ^ 2)
    D ≤ 2 * T + 16 * N ∧ T ≤ 2 * D + 32 * N := by
  intro D N T
  have h1 : D = T - 4 * ∑ a, (⟪b a, e a g⟫ + ⟪b (a + 1), e a (b (a + 2))⟫) :=
    norm_sq_frame_eq hc h2 g b
  have h3 (x y : E) : |4 * ⟪x, y⟫| ≤ 8 * ‖x‖ ^ 2 + ‖y‖ ^ 2 / 2 := by
    have h := abs_real_inner_le_norm x y
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (4 * ‖x‖ - ‖y‖)]
  have h4 : |4 * ∑ a, (⟪b a, e a g⟫ + ⟪b (a + 1), e a (b (a + 2))⟫)| ≤ T / 2 + 16 * N := by
    have f1 : (1 : Fin 3) + 1 = 2 := rfl
    have f2 : (1 : Fin 3) + 2 = 0 := rfl
    have f3 : (2 : Fin 3) + 1 = 0 := rfl
    have f4 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [T, N, Fin.sum_univ_three, zero_add, f1, f2, f3, f4]
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (h3 (b 0) (e 0 g)) |>.1, abs_le.1 (h3 (b 0) (e 0 g)) |>.2,
      abs_le.1 (h3 (b 1) (e 1 g)) |>.1, abs_le.1 (h3 (b 1) (e 1 g)) |>.2,
      abs_le.1 (h3 (b 2) (e 2 g)) |>.1, abs_le.1 (h3 (b 2) (e 2 g)) |>.2,
      abs_le.1 (h3 (b 1) (e 0 (b 2))) |>.1, abs_le.1 (h3 (b 1) (e 0 (b 2))) |>.2,
      abs_le.1 (h3 (b 2) (e 1 (b 0))) |>.1, abs_le.1 (h3 (b 2) (e 1 (b 0))) |>.2,
      abs_le.1 (h3 (b 0) (e 2 (b 1))) |>.1, abs_le.1 (h3 (b 0) (e 2 (b 1))) |>.2,
      sq_nonneg ‖τ g‖, sq_nonneg ‖τ (b 0)‖, sq_nonneg ‖τ (b 1)‖, sq_nonneg ‖τ (b 2)‖,
      sq_nonneg ‖e 0 (b 0)‖, sq_nonneg ‖e 0 (b 1)‖, sq_nonneg ‖e 1 (b 1)‖, sq_nonneg ‖e 1 (b 2)‖,
      sq_nonneg ‖e 2 (b 2)‖, sq_nonneg ‖e 2 (b 0)‖, sq_nonneg ‖g‖, sq_nonneg ‖b 0‖,
      sq_nonneg ‖b 1‖, sq_nonneg ‖b 2‖]
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  constructor <;> linarith

/-- The estimates for an operator with terms of order zero, and for derivatives with such terms. -/
private theorem exists_frame_le (z₀ : ℝ) (z : Fin 3 → ℝ) (k : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E) (b : Fin 3 → E),
      let Q : Fin 4 → E := Fin.cons g b
      let T : Fin 4 → E → E := Fin.cons τ e
      let N := ‖g‖ ^ 2 + ∑ a, ‖b a‖ ^ 2
      let D := ‖τ g + (∑ a, e a (b a) + z₀ • g)‖ ^ 2 +
        ∑ a, ‖τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g + z a • b a)‖ ^ 2
      let X := ∑ μ, ∑ ν, ‖T μ (Q ν) - ∑ ρ, k μ ν ρ • Q ρ‖ ^ 2
      D ≤ C * (N + X) ∧ X ≤ C * (N + D) := by
  set ζ := z₀ ^ 2 + ∑ a, z a ^ 2 with hζ
  set κ := ∑ μ, ∑ ν, ∑ ρ, k μ ν ρ ^ 2 with hκ
  have hζ0 : 0 ≤ ζ := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨64 + 8 * ζ + 8 * κ, by positivity, fun g b => ?_⟩
  intro Q T N D X
  obtain ⟨h3, h4⟩ := frame_estimates hc h2 g b
  set D₀ := ‖τ g + ∑ a, e a (b a)‖ ^ 2 +
    ∑ a, ‖τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g)‖ ^ 2 with hD₀
  set T₀ := ‖τ g‖ ^ 2 + ∑ a, ‖τ (b a)‖ ^ 2 + ∑ a, (‖e a g‖ ^ 2 + ∑ c, ‖e a (b c)‖ ^ 2) with hT₀
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have e1 : N = ∑ ν, ‖Q ν‖ ^ 2 := by simp [N, Q, Fin.sum_univ_succ (n := 3)]
  have e2 : T₀ = ∑ μ, ∑ ν, ‖T μ (Q ν)‖ ^ 2 := by simp [T₀, Q, T, Fin.sum_univ_succ (n := 3)]
  have h5 (μ ν : Fin 4) : ‖∑ ρ, k μ ν ρ • Q ρ‖ ^ 2 ≤ (∑ ρ, k μ ν ρ ^ 2) * N :=
    e1 ▸ norm_sum_smul_sq_le (k μ ν) Q
  have h6 : ∑ μ, ∑ ν, ‖∑ ρ, k μ ν ρ • Q ρ‖ ^ 2 ≤ κ * N := by
    rw [hκ, Finset.sum_mul]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ν _ => h5 μ ν
  have h7 : X ≤ 2 * (T₀ + κ * N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add e2.ge h6) zero_le_two)
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
    simpa [sub_eq_add_neg] using norm_add_sq_le (T μ (Q ν)) (-∑ ρ, k μ ν ρ • Q ρ)
  have h8 : T₀ ≤ 2 * (X + κ * N) := by
    refine e2.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl h6) zero_le_two))
    simp only [X, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
    simpa using norm_add_sq_le (T μ (Q ν) - ∑ ρ, k μ ν ρ • Q ρ) (∑ ρ, k μ ν ρ • Q ρ)
  have h0 (y : ℝ) (x : E) : ‖y • x‖ ^ 2 = y ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h' : ‖z₀ • g‖ ^ 2 + ∑ a, ‖z a • b a‖ ^ 2 ≤ ζ * N := by
    have hz : ∑ a, z a ^ 2 * ‖b a‖ ^ 2 ≤ (∑ a, z a ^ 2) * ∑ a, ‖b a‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun a => ‖b a‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ a)) (sq_nonneg _)
    simp only [h0]
    have p1 : 0 ≤ z₀ ^ 2 * ∑ a, ‖b a‖ ^ 2 := by positivity
    have p2 : 0 ≤ (∑ a, z a ^ 2) * ‖g‖ ^ 2 := by positivity
    simp only [hζ, N]
    linarith
  have h9 : D ≤ 2 * (D₀ + ζ * N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl h') zero_le_two)
    have p1 := norm_add_sq_le (τ g + ∑ a, e a (b a)) (z₀ • g)
    have p2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => norm_add_sq_le
      (τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g)) (z a • b a)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, add_assoc] at p1 p2
    simp only [D, hD₀]
    linarith
  have h10 : D₀ ≤ 2 * (D + ζ * N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl h') zero_le_two)
    have p1 := norm_add_sq_le (τ g + (∑ a, e a (b a) + z₀ • g)) (-(z₀ • g))
    have p2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => norm_add_sq_le
      (τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g + z a • b a))
        (-(z a • b a))
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, norm_neg, ← add_assoc,
      add_neg_cancel_right] at p1 p2
    simp only [D, hD₀, ← add_assoc]
    linarith
  have h11 : 0 ≤ ζ * N := mul_nonneg hζ0 hN
  have h12 : 0 ≤ κ * N := mul_nonneg hκ0 hN
  have h13 := mul_nonneg hζ0 hX
  have h14 := mul_nonneg hκ0 hX
  have h15 := mul_nonneg hζ0 hD
  have h16 := mul_nonneg hκ0 hD
  constructor <;> nlinarith

end Estimates

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {c : PreInnerProductSpace.Core ℝ M}
  {e : Fin 3 → M →ₗ[ℝ] M}

/-- The derivatives of the components of a pair, with terms of order zero. -/
def frameGradient (τ : M →ₗ[ℝ] M) (e : Fin 3 → M →ₗ[ℝ] M) (k : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (p : M × (Fin 3 → M)) (μ ν : Fin 4) : M :=
  (Fin.cons τ e : Fin 4 → M →ₗ[ℝ] M) μ ((Fin.cons p.1 p.2 : Fin 4 → M) ν) -
    ∑ ρ, k μ ν ρ • (Fin.cons p.1 p.2 : Fin 4 → M) ρ

/-- **The elliptic estimates** for `τ + K₀ + Z` if `τ` is antisymmetric and commutes with the
operators. -/
theorem IsFrameAction.exists_inner_le (h : IsFrameAction c e) {τ : M →ₗ[ℝ] M}
    (h1 : ∀ f g, c.inner (τ f) g = -c.inner f (τ g)) (h2 : ∀ a f, τ (e a f) = e a (τ f)) (z₀ : ℝ)
    (z : Fin 3 → ℝ) (k : Fin 4 → Fin 4 → Fin 4 → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : M × (Fin 3 → M),
      let q := onPairs τ p + frameSymbol e z₀ z p
      let X := ∑ μ, ∑ ν, c.inner (frameGradient τ e k p μ ν) (frameGradient τ e k p μ ν)
      (pairCore c).inner q q ≤ C * ((pairCore c).inner p p + X) ∧
        X ≤ C * ((pairCore c).inner p p + (pairCore c).inner q q) := by
  let i1 : SeminormedAddCommGroup M := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ M _ _ _ c
  let i2 : InnerProductSpace ℝ M := InnerProductSpace.ofCore c
  have he : ∀ a (f g : M), ⟪e a f, g⟫ = -⟪f, e a g⟫ := h.antisymm
  have hτ : ∀ f g : M, ⟪τ f, g⟫ = -⟪f, τ g⟫ := h1
  have hc : ∀ a (f g : M), ⟪e a f, e (a + 1) g⟫ - ⟪e (a + 1) f, e a g⟫ =
      -(2 * ⟪f, e (a + 2) g⟫) := fun a f g => by
    have e1 : a + 2 + 1 = a := by revert a; decide
    have e2 : a + 2 + 2 = a + 1 := by revert a; decide
    have h4 := h.comm (a + 2) g
    rw [e1, e2] at h4
    have h5 : ⟪f, e a (e (a + 1) g) - e (a + 1) (e a g)⟫ = 2 * ⟪f, e (a + 2) g⟫ := by
      rw [h4, inner_smul_right]
    rw [inner_sub_right] at h5
    rw [he, he]
    linarith
  have hn : ∀ f : M, c.inner f f = ‖f‖ ^ 2 := fun f => real_inner_self_eq_norm_sq f
  obtain ⟨C, hC, h3⟩ := exists_frame_le (e := fun a => e a) (τ := τ) hc
    (fun a f g => by rw [hτ, h2, he]) z₀ z k
  refine ⟨C, hC, fun p => ?_⟩
  intro q X
  have h4 := h3 p.1 p.2
  have e1 : (pairCore c).inner p p = ‖p.1‖ ^ 2 + ∑ a, ‖p.2 a‖ ^ 2 := by
    change c.inner _ _ + ∑ a, c.inner _ _ = _
    simp only [hn]
  have e2 : (pairCore c).inner q q = ‖τ p.1 + (∑ a, e a (p.2 a) + z₀ • p.1)‖ ^ 2 +
      ∑ a, ‖τ (p.2 a) + (e (a + 1) (p.2 (a + 2)) - e (a + 2) (p.2 (a + 1)) - e a p.1 +
        z a • p.2 a)‖ ^ 2 := by
    change c.inner _ _ + ∑ a, c.inner _ _ = _
    simp only [hn]
    rfl
  have e3 : X = ∑ μ, ∑ ν, ‖(Fin.cons τ (fun a => e a) : Fin 4 → M → M) μ
      ((Fin.cons p.1 p.2 : Fin 4 → M) ν) -
        ∑ ρ, k μ ν ρ • (Fin.cons p.1 p.2 : Fin 4 → M) ρ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => (hn _).trans ?_
    exact congrArg (fun f => ‖f - _‖ ^ 2) (Fin.cases rfl (fun a => rfl) μ)
  rw [e1, e2, e3]
  exact h4

end SingularInstanton.TrivialConnection

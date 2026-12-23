/-
The Stokes matrices of integral Stokes constants.
-/
import Canon.KnotResurgence.Stokes

/-!
# The Stokes matrices of integral Stokes constants

The singular points along a chain add up to the singular point of its two ends and its degree.  So
a half-plane bounds the degrees of its chains from one side, and the Stokes matrices are Laurent
series in `q̃` or in `q̃⁻¹` whatever the constants are; their coefficients are integers if the
constants are.

* `FurtherProofs.StokesIntegrality.finite_setOf_neg_im_singularPoint_pos`: **only finitely many
  `k < 0`** have their singular point in the upper half-plane.
* `FurtherProofs.StokesIntegrality.exists_forall_lt_upperStokesMatrix_eq_zero`,
  `exists_forall_gt_lowerStokesMatrix_eq_zero`: the entries are **Laurent series**.
* `FurtherProofs.StokesIntegrality.exists_int_upperStokesMatrix`, `exists_int_lowerStokesMatrix`:
  their **coefficients are integers** if the constants are.
* `FurtherProofs.StokesIntegrality.claims_of_integral_of_jumps`: so of the claims of the
  conjecture on the integrality of Stokes constants, **only the first and the two connection
  formulas** have content.
-/

namespace FurtherProofs.StokesIntegrality

open Complex Resurgence ExponentialFamily

open scoped Real

variable {J : Type*} (F : ExponentialFamily J)

theorem im_singularPoint (a b : J) (k : ℤ) :
    (F.singularPoint a b k).im = (F.singularPoint a b 0).im + 2 * π * k := by
  simp [singularPoint]

/-- The singular points along a chain add up to the point of its ends and its degree. -/
theorem sum_points (c : List (J × ℤ)) (a : J) :
    (List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c).sum =
      F.singularPoint a ((a :: c.map Prod.fst).getLast (List.cons_ne_nil _ _))
        (c.map Prod.snd).sum := by
  induction c generalizing a with
  | nil => simp [singularPoint]
  | cons p c ih =>
    have h := ih p.1
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons] at h ⊢
    rw [h, List.getLast_cons (List.cons_ne_nil _ _)]
    simp only [singularPoint]
    push_cast
    ring

theorem im_sum_nonneg {l : List ℂ} (h : ∀ z ∈ l, 0 ≤ z.im) : 0 ≤ l.sum.im := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.sum_cons, add_im]
    exact add_nonneg (h z List.mem_cons_self) (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem im_sum_nonpos {l : List ℂ} (h : ∀ z ∈ l, z.im ≤ 0) : l.sum.im ≤ 0 := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.sum_cons, add_im]
    exact add_nonpos (h z List.mem_cons_self) (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- A chain in the upper half-plane ends at a point of non-negative imaginary part. -/
theorem im_nonneg_of_isChain {a b : J} {n : ℤ} {c : List (J × ℤ)}
    (h : F.IsChain upperHalf a b n c) : 0 ≤ (F.singularPoint a b n).im := by
  obtain ⟨hb, hn, hH, -⟩ := h
  have hs := sum_points F c a
  rw [hb, hn] at hs
  rw [← hs]
  exact im_sum_nonneg fun z hz => (hH z hz).elim le_of_lt fun h => h.1.ge

/-- A chain in the lower half-plane ends at a point of non-positive imaginary part. -/
theorem im_nonpos_of_isChain {a b : J} {n : ℤ} {c : List (J × ℤ)}
    (h : F.IsChain lowerHalf a b n c) : (F.singularPoint a b n).im ≤ 0 := by
  obtain ⟨hb, hn, hH, -⟩ := h
  have hs := sum_points F c a
  rw [hb, hn] at hs
  rw [← hs]
  exact im_sum_nonpos fun z hz => (hH z hz).elim le_of_lt fun h => h.1.le

theorem exists_forall_lt_im_singularPoint_neg (a b : J) :
    ∃ n₀ : ℤ, ∀ n < n₀, (F.singularPoint a b n).im < 0 := by
  refine ⟨⌊-(F.singularPoint a b 0).im / (2 * π)⌋, fun n hn => ?_⟩
  have h : (n : ℝ) < -(F.singularPoint a b 0).im / (2 * π) :=
    (Int.cast_lt.2 hn).trans_le (Int.floor_le _)
  rw [lt_div_iff₀ Real.two_pi_pos] at h
  rw [im_singularPoint]
  linarith

theorem exists_forall_gt_im_singularPoint_pos (a b : J) :
    ∃ n₀ : ℤ, ∀ n > n₀, 0 < (F.singularPoint a b n).im := by
  refine ⟨⌈-(F.singularPoint a b 0).im / (2 * π)⌉, fun n hn => ?_⟩
  have h : -(F.singularPoint a b 0).im / (2 * π) < n :=
    (Int.le_ceil _).trans_lt (Int.cast_lt.2 hn)
  rw [div_lt_iff₀ Real.two_pi_pos] at h
  rw [im_singularPoint]
  linarith

/-- Only finitely many negative `k` have their singular point in the upper half-plane. -/
theorem finite_setOf_neg_im_singularPoint_pos (a b : J) :
    {k : ℤ | k < 0 ∧ 0 < (F.singularPoint a b k).im}.Finite := by
  obtain ⟨n₀, h⟩ := exists_forall_lt_im_singularPoint_neg F a b
  refine (Set.finite_Ico n₀ 0).subset fun k hk => ⟨not_lt.1 fun hlt => ?_, hk.1⟩
  exact (h k hlt).not_gt hk.2

/-- The entries of the upper Stokes matrix are Laurent series in `q̃`. -/
theorem exists_forall_lt_upperStokesMatrix_eq_zero (S : J → J → ℤ → ℂ) (a b : J) :
    ∃ n₀ : ℤ, ∀ n < n₀, F.upperStokesMatrix S a b n = 0 := by
  obtain ⟨n₀, h⟩ := exists_forall_lt_im_singularPoint_neg F a b
  refine ⟨n₀, fun n hn => ?_⟩
  refine finsum_mem_eq_zero_of_forall_eq_zero fun c hc => ?_
  exact absurd (im_nonneg_of_isChain F hc) (h n hn).not_ge

/-- The entries of the lower Stokes matrix are Laurent series in `q̃⁻¹`. -/
theorem exists_forall_gt_lowerStokesMatrix_eq_zero (S : J → J → ℤ → ℂ) (a b : J) :
    ∃ n₀ : ℤ, ∀ n > n₀, F.lowerStokesMatrix S a b n = 0 := by
  obtain ⟨n₀, h⟩ := exists_forall_gt_im_singularPoint_pos F a b
  refine ⟨n₀, fun n hn => ?_⟩
  refine finsum_mem_eq_zero_of_forall_eq_zero fun c hc => ?_
  exact absurd (im_nonpos_of_isChain F hc) (h n hn).not_ge

theorem exists_int_chainProduct {S : J → J → ℤ → ℂ} (hS : ∀ a b k, ∃ z : ℤ, S a b k = z) (a : J)
    (c : List (J × ℤ)) : ∃ z : ℤ, chainProduct S a c = z := by
  induction c generalizing a with
  | nil => exact ⟨1, by simp [chainProduct]⟩
  | cons p c ih =>
    obtain ⟨x, hx⟩ := hS a p.1 p.2
    obtain ⟨y, hy⟩ := ih p.1
    exact ⟨x * y, by rw [chainProduct, hx, hy, Int.cast_mul]⟩

theorem exists_int_stokesMatrix {S : J → J → ℤ → ℂ} (hS : ∀ a b k, ∃ z : ℤ, S a b k = z)
    (H : Set ℂ) (a b : J) (n : ℤ) : ∃ z : ℤ, F.stokesMatrix S H a b n = z := by
  refine finsum_mem_induction (fun x : ℂ => ∃ z : ℤ, x = z) ⟨0, by simp⟩ ?_
    fun c _ => exists_int_chainProduct hS a c
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact ⟨x + y, by push_cast; rfl⟩

/-- The upper Stokes matrix of integral constants has integral coefficients. -/
theorem exists_int_upperStokesMatrix {S : J → J → ℤ → ℂ} (hS : ∀ a b k, ∃ z : ℤ, S a b k = z)
    (a b : J) (n : ℤ) : ∃ z : ℤ, F.upperStokesMatrix S a b n = z :=
  exists_int_stokesMatrix F hS upperHalf a b n

/-- The lower Stokes matrix of integral constants has integral coefficients. -/
theorem exists_int_lowerStokesMatrix {S : J → J → ℤ → ℂ} (hS : ∀ a b k, ∃ z : ℤ, S a b k = z)
    (a b : J) (n : ℤ) : ∃ z : ℤ, F.lowerStokesMatrix S a b n = z :=
  exists_int_stokesMatrix F hS lowerHalf a b n

/-- The claims of the conjecture of Garoufalidis, Gu and Mariño on the Stokes constants of a knot
follow from the integrality of the constants and the two connection formulas. -/
theorem claims_of_integral_of_jumps {S : J → J → ℤ → ℂ} (hS : ∀ a b k, ∃ z : ℤ, S a b k = z)
    (hupper : F.HasUpperHalfPlaneJump (F.upperStokesMatrix S))
    (hlower : F.HasLowerHalfPlaneJump (F.lowerStokesMatrix S)) :
    (∀ a b k, ∃ z : ℤ, S a b k = z) ∧
      (∀ a b, {k : ℤ | k < 0 ∧ 0 < (F.singularPoint a b k).im ∧ S a b k ≠ 0}.Finite) ∧
      ((∀ a b n, ∃ z : ℤ, F.upperStokesMatrix S a b n = z) ∧
        (∀ a b, ∃ n₀ : ℤ, ∀ n < n₀, F.upperStokesMatrix S a b n = 0) ∧
        F.HasUpperHalfPlaneJump (F.upperStokesMatrix S)) ∧
      (∀ a b n, ∃ z : ℤ, F.lowerStokesMatrix S a b n = z) ∧
        (∀ a b, ∃ n₀ : ℤ, ∀ n > n₀, F.lowerStokesMatrix S a b n = 0) ∧
        F.HasLowerHalfPlaneJump (F.lowerStokesMatrix S) :=
  ⟨hS, fun a b => (finite_setOf_neg_im_singularPoint_pos F a b).subset fun _ h => ⟨h.1, h.2.1⟩,
    ⟨exists_int_upperStokesMatrix F hS, exists_forall_lt_upperStokesMatrix_eq_zero F S, hupper⟩,
    exists_int_lowerStokesMatrix F hS, exists_forall_gt_lowerStokesMatrix_eq_zero F S, hlower⟩

end FurtherProofs.StokesIntegrality

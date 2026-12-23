import Canon.Lemmas.HenningsSmall.RootExponential

/-!
# Functions on weights with few frequencies

A function `f` on the weights `ZMod ℓ` lies in the window `n` when its Fourier coefficients vanish
outside the frequencies `n, n - 2, …, -n`. Windows grow by one under multiplication by
`q ^ (± h)`, are stable under shifts, and a function of the window `n < ℓ - 1` supported at one
point vanishes.
-/

noncomputable section

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

variable (q) in
/-- The Fourier coefficients of `f` outside the frequencies `n - 2 j`, `j ≤ n`, vanish. -/
def InWindow (n : ℕ) (f : ZMod ℓ → k) : Prop :=
  ∀ j : ℕ, n < j → j < ℓ → ∑ h, f h * rootExp q (-(((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * h)) = 0

/-- The zero function lies in every window. -/
theorem InWindow.zero (n : ℕ) : InWindow q n (0 : ZMod ℓ → k) := fun j _ _ => by simp

/-- Windows are closed under sums. -/
theorem InWindow.add {n : ℕ} {f g : ZMod ℓ → k} (hf : InWindow q n f) (hg : InWindow q n g) :
    InWindow q n (f + g) := fun j h1 h2 => by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hf j h1 h2, hg j h1 h2, add_zero]

/-- Windows are closed under scalars. -/
theorem InWindow.smul {n : ℕ} {f : ZMod ℓ → k} (c : k) (hf : InWindow q n f) :
    InWindow q n (c • f) := fun j h1 h2 => by
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hf j h1 h2, mul_zero]

/-- Windows are closed under sums of families. -/
theorem InWindow.sum {ι : Type*} (s : Finset ι) {n : ℕ} {f : ι → ZMod ℓ → k}
    (hf : ∀ i ∈ s, InWindow q n (f i)) : InWindow q n (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => InWindow.add) (InWindow.zero n) hf

/-- Windows are stable under shifts. -/
theorem InWindow.shift (hq : (q : k) ^ ℓ = 1) {n : ℕ} {f : ZMod ℓ → k} (c : ZMod ℓ)
    (hf : InWindow q n f) : InWindow q n fun h => f (h + c) := by
  intro j h1 h2
  have e : ∀ h : ZMod ℓ, f (h + c) * rootExp q (-(((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * h)) =
      rootExp q (((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * c) *
        (f (h + c) * rootExp q (-(((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * (h + c)))) := fun h => by
    rw [mul_left_comm, ← rootExp_add hq]
    congr 2; ring
  simp only [e, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.addRight c) (fun h => f (h + c) *
      rootExp q (-(((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * (h + c))))
      (fun h => f h * rootExp q (-(((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * h))) fun h => rfl,
        hf j h1 h2, mul_zero]

/-- The window `n` lies in the window `n + 2`. -/
theorem InWindow.add_two {n : ℕ} {f : ZMod ℓ → k} (hf : InWindow q n f) :
    InWindow q (n + 2) f := by
  intro j h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← hf i (by omega) (by omega)]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 2; push_cast; ring

/-- Multiplication by `q ^ (c + h)` moves a window up by one. -/
theorem InWindow.mul_rootExp (hq : (q : k) ^ ℓ = 1) {n : ℕ} {f : ZMod ℓ → k} (c : ZMod ℓ)
    (hf : InWindow q n f) : InWindow q (n + 1) fun h => rootExp q (c + h) * f h := by
  intro j h1 h2
  have e : ∀ h : ZMod ℓ, rootExp q (c + h) * f h *
      rootExp q (-((((n + 1 : ℕ) : ZMod ℓ) - 2 * (j : ZMod ℓ)) * h)) =
      rootExp q c * (f h * rootExp q (-(((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * h))) := fun h => by
    rw [rootExp_add hq, mul_comm (rootExp q c * rootExp q h), mul_assoc, mul_assoc,
      ← rootExp_add hq, mul_left_comm]
    congr 3; push_cast; ring
  simp only [e, ← Finset.mul_sum]
  rw [hf j (by omega) h2, mul_zero]

/-- Multiplication by `q ^ (c - h)` moves a window up by one. -/
theorem InWindow.mul_rootExp_neg (hq : (q : k) ^ ℓ = 1) {n : ℕ} {f : ZMod ℓ → k} (c : ZMod ℓ)
    (hf : InWindow q n f) : InWindow q (n + 1) fun h => rootExp q (c - h) * f h := by
  intro j h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e : ∀ h : ZMod ℓ, rootExp q (c - h) * f h *
      rootExp q (-((((n + 1 : ℕ) : ZMod ℓ) - 2 * ((i + 1 : ℕ) : ZMod ℓ)) * h)) =
      rootExp q c * (f h * rootExp q (-(((n : ZMod ℓ) - 2 * (i : ZMod ℓ)) * h))) := fun h => by
    rw [sub_eq_add_neg c h, rootExp_add hq, mul_comm (rootExp q c * rootExp q (-h)), mul_assoc,
      mul_assoc, ← rootExp_add hq, mul_left_comm]
    congr 3; push_cast; ring
  simp only [e, ← Finset.mul_sum]
  rw [hf i (by omega) (by omega), mul_zero]

/-- Multiplication by `[c + h]` moves a window up by one. -/
theorem InWindow.mul_quantumNumber (hq : (q : k) ^ ℓ = 1) {n : ℕ} {f : ZMod ℓ → k} (c : ZMod ℓ)
    (hf : InWindow q n f) : InWindow q (n + 1) fun h => quantumNumber q (c + h) * f h := by
  have e : (fun h => quantumNumber q (c + h) * f h) = ((q : k) - (q : k)⁻¹)⁻¹ •
      ((fun h => rootExp q (c + h) * f h) + (-1 : k) • fun h => rootExp q (-c - h) * f h) := by
    funext h
    simp only [quantumNumber, neg_add', Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  rw [e]
  exact ((hf.mul_rootExp hq c).add ((hf.mul_rootExp_neg hq _).smul _)).smul _

/-- The exponential `q ^ ((n - 2r) h)`, `r ≤ n`, lies in the window `n`. -/
theorem InWindow.rootExp_mul (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) {n r : ℕ}
    (hr : r ≤ n) : InWindow q n fun h => rootExp q (((n : ZMod ℓ) - 2 * (r : ZMod ℓ)) * h) := by
  intro j h1 h2
  simp only [← rootExp_add hζ.pow_eq_one]
  have e : ∀ h : ZMod ℓ, ((n : ZMod ℓ) - 2 * (r : ZMod ℓ)) * h +
    -(((n : ZMod ℓ) - 2 * (j : ZMod ℓ)) * h) =
      h * (2 * ((j : ZMod ℓ) - r)) := fun h => by ring
  simp only [e, sum_rootExp_mul hζ]
  rw [if_neg fun hz => ?_]
  have hjr := sub_eq_zero.1 ((isUnit_two hodd).mul_right_eq_zero.1 hz)
  have := congrArg ZMod.val hjr
  rw [ZMod.val_natCast_of_lt h2, ZMod.val_natCast_of_lt (by omega)] at this
  omega

/-- Constants lie in the window `0`. -/
theorem InWindow.const (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (c : k) :
    InWindow q 0 fun _ : ZMod ℓ => c := by
  have e : (fun _ : ZMod ℓ => c) = c • fun h : ZMod ℓ =>
      rootExp q ((((0 : ℕ) : ZMod ℓ) - 2 * ((0 : ℕ) : ZMod ℓ)) * h) := by
    funext h; simp
  rw [e]
  exact (InWindow.rootExp_mul hζ hodd le_rfl).smul c

/-- A function of a window below `ℓ - 1` supported at one point vanishes there. -/
theorem InWindow.eq_zero_of_support {n : ℕ} {f : ZMod ℓ → k} (hf : InWindow q n f)
    (hn : n + 1 < ℓ) (h₀ : ZMod ℓ) (hs : ∀ h, h ≠ h₀ → f h = 0) : f h₀ = 0 := by
  have e := hf (n + 1) (Nat.lt_succ_self n) hn
  rw [Fintype.sum_eq_single h₀ fun h hh => by rw [hs h hh, zero_mul]] at e
  exact (mul_eq_zero.1 e).resolve_right (rootExp_ne_zero _)

end HenningsSmall

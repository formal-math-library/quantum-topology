import Canon.Lemmas.HenningsSmall.RootExponential

/-!
# Gauss sums at a root of unity of odd order

For a primitive root `q` of odd order `ℓ` and a sign `s = ± 1` the sums
`∑_x q ^ (s (x²/2 + b x))` are multiples of one Gauss sum, and the two Gauss sums multiply to `ℓ`.
We also evaluate the sum `∑_x q ^ ((x² - 1)/2) [x] [N x]` that gives the quantum traces of the
inverse ribbon element in `ω`.
-/

noncomputable section

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

variable (q ℓ) in
/-- The Gauss sum `∑_x q ^ (s x² / 2)`. -/
def gaussHalf (s : ZMod ℓ) : k := ∑ x : ZMod ℓ, rootExp q (s * (2 : ZMod ℓ)⁻¹ * x * x)

omit [NeZero ℓ] in
/-- `2 · 2⁻¹ = 1` modulo an odd number. -/
theorem two_mul_inv (hodd : Odd ℓ) : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_two hodd)

/-- Completing the square. -/
theorem sum_rootExp_square (hq : (q : k) ^ ℓ = 1) (hodd : Odd ℓ) (s b e : ZMod ℓ)
    (hs : s * s = 1) :
    ∑ x : ZMod ℓ, rootExp q (s * (2 : ZMod ℓ)⁻¹ * x * x + b * x + e) =
      rootExp q (e - s * (2 : ZMod ℓ)⁻¹ * b * b) * gaussHalf q ℓ s := by
  have h2 := two_mul_inv (ℓ := ℓ) hodd
  rw [gaussHalf, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun x => ?_
  rw [Equiv.coe_addRight, ← rootExp_add hq]
  congr 1
  linear_combination (-(b * x) * s * s) * h2 + (-(b * x) - (2 : ZMod ℓ)⁻¹ * b * b * s) * hs

/-- The two Gauss sums multiply to `ℓ`. -/
theorem gaussHalf_mul_gaussHalf_neg (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) :
    gaussHalf q ℓ 1 * gaussHalf q ℓ (-1) = (ℓ : k) := by
  have hq := hζ.pow_eq_one
  have h2 := two_mul_inv (ℓ := ℓ) hodd
  rw [gaussHalf, gaussHalf, Finset.sum_mul_sum, Finset.sum_comm]
  calc ∑ y : ZMod ℓ, ∑ x : ZMod ℓ, rootExp q (1 * (2 : ZMod ℓ)⁻¹ * x * x) *
        rootExp q (-1 * (2 : ZMod ℓ)⁻¹ * y * y)
      = ∑ y : ZMod ℓ, ∑ t : ZMod ℓ, rootExp q ((2 : ZMod ℓ)⁻¹ * t * t) * rootExp q (y * t) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        refine (Fintype.sum_equiv (Equiv.addRight y) _ _ fun t => ?_).symm
        rw [Equiv.coe_addRight, ← rootExp_add hq, ← rootExp_add hq]
        congr 1
        linear_combination (-(y * t)) * h2
    _ = ∑ t : ZMod ℓ, rootExp q ((2 : ZMod ℓ)⁻¹ * t * t) *
        (if t = 0 then (ℓ : k) else 0) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, sum_rootExp_mul hζ]
    _ = _ := by simp

/-- The Gauss sums do not vanish. -/
theorem gaussHalf_ne_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) :
    gaussHalf q ℓ 1 ≠ 0 ∧ gaussHalf q ℓ (-1) ≠ 0 := by
  refine mul_ne_zero_iff.1 ?_
  rw [gaussHalf_mul_gaussHalf_neg hζ hodd]
  exact natCast_order_ne_zero hζ

/-- An even function on the residues sums over the odd numbers below `ℓ - 1` to half its sum
over the nonzero residues. -/
theorem two_mul_sum_odd (hodd : Odd ℓ) (f : ZMod ℓ → k) (hf : ∀ x, f (-x) = f x) :
    2 * ∑ i ∈ Finset.range ((ℓ - 1) / 2), f ((2 * i + 1 : ℕ) : ZMod ℓ) =
      (∑ x : ZMod ℓ, f x) - f 0 := by
  obtain ⟨m, hm⟩ := hodd
  have e1 : ∑ x : ZMod ℓ, f x = ∑ j ∈ Finset.range ℓ, f (j : ZMod ℓ) :=
    Finset.sum_bij' (fun x _ => x.val) (fun j _ => (j : ZMod ℓ))
      (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun _ _ => Finset.mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun j hj => ZMod.val_natCast_of_lt (Finset.mem_range.1 hj))
      (fun x _ => by rw [ZMod.natCast_zmod_val])
  have e2 : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n + 1), f (j : ZMod ℓ) = f 0 +
      ∑ i ∈ Finset.range n, (f ((2 * i + 1 : ℕ) : ZMod ℓ) + f ((2 * i + 2 : ℕ) : ZMod ℓ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]
      ring
  have e3 : ∑ i ∈ Finset.range m, f ((2 * i + 2 : ℕ) : ZMod ℓ) =
      ∑ i ∈ Finset.range m, f ((2 * i + 1 : ℕ) : ZMod ℓ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [← hf]
    congr 1
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add,
      show 2 * (m - 1 - i) + 2 + (2 * i + 1) = ℓ by omega, ZMod.natCast_self]
  rw [show (ℓ - 1) / 2 = m by omega, e1,
    show Finset.range ℓ = Finset.range (2 * m + 1) by rw [← hm], e2, Finset.sum_add_distrib, e3]
  ring

variable (q ℓ) in
/-- The summand `q ^ ((x² - 1)/2) [x] [N x]`. -/
def omegaSummand (N x : ZMod ℓ) : k :=
  rootExp q ((2 : ZMod ℓ)⁻¹ * x * x - (2 : ZMod ℓ)⁻¹) * quantumNumber q x * quantumNumber q (N * x)

/-- The Gauss sum with two quantum numbers. -/
theorem sum_omegaSummand (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (N : ZMod ℓ) :
    ((q : k) - (q : k)⁻¹) * ((q : k) - (q : k)⁻¹) * ∑ x : ZMod ℓ, omegaSummand q ℓ N x =
      2 * gaussHalf q ℓ 1 * rootExp q (-(2 : ZMod ℓ)⁻¹ * (N * N) - 2 * (2 : ZMod ℓ)⁻¹) *
        (rootExp q (-N) - rootExp q N) := by
  have hc := rootExp_sub_inv_ne_zero hζ hℓ
  have hq := hζ.pow_eq_one
  have h2 := two_mul_inv (ℓ := ℓ) hodd
  have key : ∀ b : ZMod ℓ, ∑ x : ZMod ℓ,
      rootExp q (1 * (2 : ZMod ℓ)⁻¹ * x * x + b * x + -(2 : ZMod ℓ)⁻¹) =
      rootExp q (-(2 : ZMod ℓ)⁻¹ - 1 * (2 : ZMod ℓ)⁻¹ * b * b) * gaussHalf q ℓ 1 := fun b =>
    sum_rootExp_square hq hodd 1 b _ (one_mul 1)
  have e : ∀ x : ZMod ℓ, ((q : k) - (q : k)⁻¹) * ((q : k) - (q : k)⁻¹) * omegaSummand q ℓ N x =
      rootExp q (1 * (2 : ZMod ℓ)⁻¹ * x * x + (N + 1) * x + -(2 : ZMod ℓ)⁻¹) +
      rootExp q (1 * (2 : ZMod ℓ)⁻¹ * x * x + (-(N + 1)) * x + -(2 : ZMod ℓ)⁻¹) -
      rootExp q (1 * (2 : ZMod ℓ)⁻¹ * x * x + (1 - N) * x + -(2 : ZMod ℓ)⁻¹) -
      rootExp q (1 * (2 : ZMod ℓ)⁻¹ * x * x + (N - 1) * x + -(2 : ZMod ℓ)⁻¹) := fun x => by
    rw [omegaSummand, quantumNumber, quantumNumber]
    generalize (q : k) - (q : k)⁻¹ = c at hc ⊢
    generalize hE : rootExp q ((2 : ZMod ℓ)⁻¹ * x * x - (2 : ZMod ℓ)⁻¹) = Ex
    generalize hA : rootExp q x - rootExp q (-x) = A
    generalize hB : rootExp q (N * x) - rootExp q (-(N * x)) = B
    rw [show c * c * (Ex * (A / c) * (B / c)) = Ex * A * B by field_simp, ← hE, ← hA, ← hB]
    simp only [mul_sub, sub_mul, ← rootExp_add hq]
    ring_nf
  rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, key, key, key, key,
    show -(2 : ZMod ℓ)⁻¹ - 1 * (2 : ZMod ℓ)⁻¹ * (N + 1) * (N + 1) =
      -(2 : ZMod ℓ)⁻¹ * (N * N) - 2 * (2 : ZMod ℓ)⁻¹ + -N by linear_combination (-N) * h2,
    show -(2 : ZMod ℓ)⁻¹ - 1 * (2 : ZMod ℓ)⁻¹ * -(N + 1) * -(N + 1) =
      -(2 : ZMod ℓ)⁻¹ * (N * N) - 2 * (2 : ZMod ℓ)⁻¹ + -N by linear_combination (-N) * h2,
    show -(2 : ZMod ℓ)⁻¹ - 1 * (2 : ZMod ℓ)⁻¹ * (1 - N) * (1 - N) =
      -(2 : ZMod ℓ)⁻¹ * (N * N) - 2 * (2 : ZMod ℓ)⁻¹ + N by linear_combination N * h2,
    show -(2 : ZMod ℓ)⁻¹ - 1 * (2 : ZMod ℓ)⁻¹ * (N - 1) * (N - 1) =
      -(2 : ZMod ℓ)⁻¹ * (N * N) - 2 * (2 : ZMod ℓ)⁻¹ + N by linear_combination N * h2,
    rootExp_add hq, rootExp_add hq]
  ring

end HenningsSmall

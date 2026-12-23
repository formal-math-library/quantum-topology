import Canon.Hecke.Star
import Canon.Lemmas.Hecke.Bead.Trace
import Canon.Lemmas.Hecke.LimitTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The trace on the union of the tower at a root of unity

The Markov parameter is written both with `η`, the value of the trace on an idempotent
generator, and as a quotient of sines. A functional on the union of the tower with these
properties restricts to the weighted trace of the path model, hence is positive, and its radical
on each level is the kernel of the path representation, compatibly with the tower.

## Main results

* `HeckeAlgebraB.Bead.markovParam_eq`, `HeckeAlgebraB.Bead.eta_eq_sin`: the forms of the
  parameter.
* `HeckeAlgebraB.Bead.trace_eq_of_markov`: the restriction to a level.
* `HeckeAlgebraB.Bead.eq_limitStarAnti`: uniqueness of the star operation.
* `HeckeAlgebraB.Bead.limit_trace_nonneg`: positivity on the union.
* `HeckeAlgebraB.Bead.rep_incl_eq_zero_iff`: the kernels are compatible with the tower.
-/

open scoped ComplexConjugate ComplexOrder

namespace HeckeAlgebraB

namespace Bead

variable {l k n : ℕ} [NeZero l]

/-- The parameter as the exponential in the usual spelling. -/
theorem exp_eq_root : Complex.exp (2 * Real.pi * Complex.I / l) = root l := root_eq_exp.symm

/-- A proper power of the parameter is not one. -/
theorem root_pow_ne_one {m : ℕ} (hm : 1 ≤ m) (hml : m < l) : root l ^ m ≠ 1 := by
  intro h
  have hv : (m : ZMod l).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hml]
  have h0 : phase (m : ZMod l) = phase (0 : ZMod l) := by
    rw [phase_eq_root_pow, hv, h, phase_zero]
  have := congrArg ZMod.val (phase_injective h0)
  rw [hv, ZMod.val_zero] at this
  omega

/-- The parameter `z` is `q - η (1 + q)` for `η = (q - q ^ k) / ((1 + q) (1 - q ^ k))`. -/
theorem markovParam_eq (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    markovParam l k = root l -
      (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) * (1 + root l) := by
  have h1 := one_add_root_ne_zero hl
  have h2 : 1 - root l ^ k ≠ 0 := sub_ne_zero.2 (root_pow_ne_one hk hkl).symm
  have h3 : root l ^ k - 1 ≠ 0 := sub_ne_zero.2 (root_pow_ne_one hk hkl)
  rw [markovParam]
  field_simp
  ring

/-- The parameter `η` as a quotient of sines. -/
theorem eta_eq_sin (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) =
      ((Real.sin (Real.pi * (k - 1 : ℕ) / l) /
        (2 * Real.cos (Real.pi / l) * Real.sin (Real.pi * k / l)) : ℝ) : ℂ) := by
  have h0 : half l ≠ 0 := half_ne_zero
  have hlr : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hs : (Real.sin (Real.pi * k / l) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have := Real.pi_pos
      positivity
    · rw [div_lt_iff₀ (by linarith)]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hkl) Real.pi_pos
  have hone : 1 + root l = half l * (2 * (Real.cos (Real.pi / l) : ℂ)) := by
    have e : ((Real.pi / l : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I / l := by
      push_cast
      ring
    rw [← half_mul_half, Complex.ofReal_cos, Complex.two_cos, half, neg_mul, e, Complex.exp_neg,
      mul_add, mul_inv_cancel₀ (Complex.exp_ne_zero _), add_comm]
  have hc : (Real.cos (Real.pi / l) : ℂ) ≠ 0 := fun h => one_add_root_ne_zero hl (by
    rw [hone, h, mul_zero, mul_zero])
  have hsub : root l - root l ^ k =
      -(root l * (half l ^ (k - 1) *
        (2 * Complex.I * (Real.sin (Real.pi * (k - 1 : ℕ) / l) : ℂ)))) := by
    rw [← root_pow_sub_one]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [hone, hsub, ← neg_sub (root l ^ k) 1, root_pow_sub_one, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← half_mul_half]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have := pow_ne_zero j h0
  field_simp

variable {z : ℂ} {Tr : Limit ℂ (root l - 1) (root l) →ₗ[ℂ] ℂ}

/-- A normalised tracial functional on the union with the Markov property for `η` restricts on
each level to the weighted trace of the path model. -/
theorem trace_eq_of_markov (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit ℂ (root l - 1) (root l), Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1)),
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem (root l) (Fin.last n))) =
        (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) * Tr (toLimit _ _ (n + 1) x))
    (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    Tr (toLimit _ _ n x) = pathTrace hl k n x := by
  refine congrArg (fun f : ∀ n : ℕ, HeckeAlgebraB ℂ (root l - 1) (root l) n →ₗ[ℂ] ℂ => f n x)
    ((isOcneanuTrace_of_limit_trace h1 h2 fun m y => ?_).eq (isOcneanuTrace_trace hl hk hkl))
  have h := h3 m y
  rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm, mul_one,
    map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at h
  have hq := one_add_root_ne_zero hl
  rw [inv_mul_eq_iff_eq_mul₀ hq] at h
  rw [markovParam_eq hl hk hkl]
  linear_combination -h

/-- A star operation on a level is the canonical one. -/
theorem eq_conjStar (hl : 3 ≤ l) {s : HeckeAlgebraB ℂ (root l - 1) (root l) n →
      HeckeAlgebraB ℂ (root l - 1) (root l) n}
    (hs : IsStarStructure (root l) s) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    s x = conjStar hl n x := by
  obtain ⟨hadd, hsmul, hmul, hinv, hidem⟩ := hs
  have h1 : s 1 = 1 := by
    have := hmul (s 1) 1
    rwa [mul_one, hinv, mul_one, eq_comm] at this
  have hT : ∀ i : Fin (n - 1), T (root l - 1) (root l) i =
      root l • (1 : HeckeAlgebraB ℂ (root l - 1) (root l) n) +
        (-(1 + root l)) • idem (root l) i := fun i => by
    rw [idem, smul_smul, neg_mul, mul_inv_cancel₀ (one_add_root_ne_zero hl)]
    module
  induction x using Induced.induction_left with
  | h1 => rw [h1, conjStar, starAnti_one]
  | hadd x y hx hy => simp only [conjStar, hadd, hx, hy, starAnti_add]
  | hsmul c x hx => simp only [conjStar, hsmul, hx, starAnti_smul]
  | hmul i x hx =>
    simp only [conjStar, hmul, hx, starAnti_mul]
    congr 1
    simp only [hT i, hadd, hsmul, h1, hidem, starAnti_add, starAnti_smul, starAnti_one,
      starAnti_idem]

/-- A unital conjugate-linear anti-multiplicative map of the union that fixes the idempotent
generators is the canonical star operation. -/
theorem eq_limitStarAnti (hl : 3 ≤ l)
    {s : Limit ℂ (root l - 1) (root l) → Limit ℂ (root l - 1) (root l)} (h1 : s 1 = 1)
    (hadd : ∀ x y, s (x + y) = s x + s y) (hsmul : ∀ (c : ℂ) x, s (c • x) = conj c • s x)
    (hmul : ∀ x y, s (x * y) = s y * s x)
    (hidem : ∀ (n : ℕ) (i : Fin (n - 1)),
      s (toLimit _ _ n (idem (root l) i)) = toLimit _ _ n (idem (root l) i))
    (y : Limit ℂ (root l - 1) (root l)) :
    s y = limitStarAnti (root l) (one_add_root_ne_zero hl) (Or.inr root_mul_conj) y := by
  obtain ⟨m, x, rfl⟩ := exists_toLimit_eq _ _ y
  rw [limitStarAnti_toLimit]
  induction x using Induced.induction_left with
  | h1 => rw [starAnti_one, map_one, h1]
  | hadd x y hx hy => rw [starAnti_add, map_add, map_add, hadd, hx, hy]
  | hsmul c x hx => rw [starAnti_smul, map_smul, map_smul, hsmul, hx]
  | hmul i x hx =>
    rw [starAnti_mul, map_mul, map_mul, hmul, hx]
    congr 1
    have hT : T (root l - 1) (root l) i =
        root l • (1 : HeckeAlgebraB ℂ (root l - 1) (root l) m) +
          (-(1 + root l)) • idem (root l) i := by
      rw [idem, smul_smul, neg_mul, mul_inv_cancel₀ (one_add_root_ne_zero hl)]
      module
    simp only [hT, map_add, map_smul, map_one, hadd, hsmul, h1, hidem, starAnti_add,
      starAnti_smul, starAnti_one, starAnti_idem]

/-- **Positivity** of such a functional on the union. -/
theorem limit_trace_nonneg (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit ℂ (root l - 1) (root l), Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1)),
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem (root l) (Fin.last n))) =
        (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) * Tr (toLimit _ _ (n + 1) x))
    (y : Limit ℂ (root l - 1) (root l)) :
    0 ≤ Tr (limitStarAnti (root l) (one_add_root_ne_zero hl) (Or.inr root_mul_conj) y * y) := by
  obtain ⟨m, x, rfl⟩ := exists_toLimit_eq _ _ y
  rw [limitStarAnti_toLimit, ← map_mul, trace_eq_of_markov hl hk hkl h1 h2 h3]
  exact trace_starAnti_mul_self_nonneg hl hk hkl x

/-- **The kernels of the path representations are compatible with the tower.** -/
theorem rep_incl_eq_zero_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) {m : ℕ} (hmn : m ≤ n)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) m) :
    rep hl k n (incl _ _ hmn x) = 0 ↔ rep hl k m x = 0 := by
  rw [← trace_starAnti_mul_self_eq_zero_iff hl hk hkl, conjStar, starAnti_incl, ← map_mul,
    (isOcneanuTrace_trace hl hk hkl).apply_incl, trace_starAnti_mul_self_eq_zero_iff hl hk hkl]

end Bead

end HeckeAlgebraB

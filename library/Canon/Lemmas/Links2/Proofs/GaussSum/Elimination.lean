import Canon.Lemmas.JonesCounting.GaussFour
import Canon.QuantumInvariant.MOO

/-!
# Gauss sums found by elimination

The proofs on the complexity of the Jones polynomial compute a Gauss sum of a quadratic form by
eliminating its variables. The value is the official Gauss sum `MurakamiOhtsukiOkada.gaussSum`.

## Main results

* `Published2.Links.GaussSum.gaussSum_two_eq`: the sums over the vectors modulo two of the powers of
  the imaginary unit.
-/

open JonesCounting

namespace Published2.Links.GaussSum

/-- Integers that agree modulo four give the same power of the imaginary unit. -/
theorem I_zpow_eq_pow {z : ℤ} {m : ℕ} (h : (z : ZMod 4) = m) : Complex.I ^ z = Complex.I ^ m := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  obtain rfl : z = m - 4 * k := by push_cast at hk; omega
  rw [zpow_sub₀ Complex.I_ne_zero, zpow_mul, zpow_natCast,
    show Complex.I ^ (4 : ℤ) = 1 from mod_cast Complex.I_pow_four, one_zpow, div_one]

/-- **The Gauss sum of a form modulo four.** For every symmetric integer matrix `A`, the elimination
`JonesCounting.gaussFour` on the rows of `A` modulo four finds the Gauss sum of `A` at `N = 2` and
the imaginary unit: zero, or a power of the imaginary unit times a power of `1 + i`. -/
theorem gaussSum_two_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) :
    MurakamiOhtsukiOkada.gaussSum 2 Complex.I A =
      let T : Bool × Fin 4 × List Unit :=
        gaussFour (List.ofFn fun i => List.ofFn fun j => (A i j : ZMod 4))
      if T.1 = true then Complex.I ^ (T.2.1 : ℕ) * (1 + Complex.I) ^ T.2.2.length else 0 := by
  refine Eq.trans ?_ (sum_pow_eq_gaussFour Complex.I_sq (fun i j => (A i j : ZMod 4))
    fun i j => congrArg (Int.cast : ℤ → ZMod 4) (hA.apply j i))
  have h (s t : ZMod 2) (a : ℤ) : (s.val * (a * t.val) : ZMod 4) =
      (if finTwoEquiv s = true ∧ finTwoEquiv t = true then (a : ZMod 4).val else 0 : ℕ) := by
    have hv : ∀ t : ZMod 2, (t.val : ZMod 4) = if finTwoEquiv t = true then 1 else 0 := by decide
    rw [hv, hv, Nat.cast_ite, ZMod.natCast_zmod_val]
    cases finTwoEquiv s <;> cases finTwoEquiv t <;> simp
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) (finTwoEquiv : ZMod 2 ≃ Bool)) _ _
    fun x => I_zpow_eq_pow ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h (x i) (x j) (A i j)

end Published2.Links.GaussSum

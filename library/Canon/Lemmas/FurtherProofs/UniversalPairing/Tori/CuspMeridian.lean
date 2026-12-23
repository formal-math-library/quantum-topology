/-
Cusp bases with prescribed meridians.
-/
import Canon.Lemmas.Hyperbolic.CuspSlope
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Cusp bases with prescribed meridians

Every element of a cusp group other than the identity is a power of the meridian of another basis of
the cusp.

## Main results

* `UniversalPairing.exists_cuspBasis_meridian_pow`
-/

open Hyperbolic Hyperbolic.CompleteStructure

namespace UniversalPairing

/-- A pair of integers is a natural multiple of the first row of a matrix of determinant one. -/
theorem exists_mul_sub_mul_eq_one {d : ℤ × ℤ} (hd : d ≠ 0) :
    ∃ (n : ℕ) (p q r s : ℤ), n ≠ 0 ∧ d = (n * p, n * q) ∧ p * s - q * r = 1 := by
  have hn : d.1.gcd d.2 ≠ 0 := fun h =>
    hd (Prod.ext (Int.gcd_eq_zero_iff.1 h).1 (Int.gcd_eq_zero_iff.1 h).2)
  obtain ⟨p, hp⟩ := Int.gcd_dvd_left d.1 d.2
  obtain ⟨q, hq⟩ := Int.gcd_dvd_right d.1 d.2
  refine ⟨_, p, q, -d.1.gcdB d.2, d.1.gcdA d.2, hn, Prod.ext hp hq, ?_⟩
  have h := Int.gcd_eq_gcd_ab d.1 d.2
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 hn) ?_
  linear_combination -h - d.1.gcdA d.2 * hp - d.1.gcdB d.2 * hq

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- Elements of the cusp groups other than the identity are powers of the meridians of another cusp
basis, with the same cusp groups. -/
theorem exists_cuspBasis_meridian_pow (B : S.CuspBasis k) {d : Fin k → ℤ × ℤ} (hd : ∀ i, d i ≠ 0) :
    ∃ B' : S.CuspBasis k, ∀ i, (∃ n : ℕ, n ≠ 0 ∧
      B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2 = B'.meridian i ^ n) ∧
        ∀ e : ℤ × ℤ, ∃ e' : ℤ × ℤ, B.meridian i ^ e.1 * B.longitude i ^ e.2 =
          B'.meridian i ^ e'.1 * B'.longitude i ^ e'.2 := by
  choose n p q r s hn hdn hdet using fun i => exists_mul_sub_mul_eq_one (hd i)
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := B.isCuspBasis
  have hcl := fun i => (B.closure_pair_zpow_mul_zpow_eq_iff i (p i, q i) (r i, s i)).2
    (.inl (hdet i))
  let B' : S.CuspBasis k :=
    ⟨fun i => B.meridian i ^ p i * B.longitude i ^ q i,
      fun i => B.meridian i ^ r i * B.longitude i ^ s i, g, fun i => p i * a i + q i * b i,
      fun i => r i * a i + s i * b i, fun i => LinearIndependent.pair_iff.2 fun u v huv => by
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hab i) (u * p i + v * r i)
          (u * q i + v * s i) (by
            simp only [Complex.real_smul] at huv ⊢
            push_cast
            linear_combination huv)
        have h : (p i : ℝ) * s i - q i * r i = 1 := by exact_mod_cast hdet i
        exact ⟨by linear_combination (s i : ℝ) * h1 - (r i : ℝ) * h2 - u * h,
          by linear_combination (p i : ℝ) * h2 - (q i : ℝ) * h1 - v * h⟩,
      fun i => B.zpow_mul_zpow_apply_smul i (hm i) (hl i) (p i, q i),
      fun i => B.zpow_mul_zpow_apply_smul i (hm i) (hl i) (r i, s i), fun i j γ hγ h =>
        (hsep i j γ hγ h).imp_right fun h => (hcl i).ge h, K, hK, hcov⟩
  refine ⟨B', fun i => ⟨⟨n i, hn i, ?_⟩, fun e => ?_⟩⟩
  · rw [hdn i, ← zpow_natCast]
    exact B.zpow_mul_zpow_zsmul i (p i, q i) (n i)
  · obtain ⟨e', he'⟩ := (B'.mem_closure_pair_iff i _).1
      ((hcl i).ge ((B.mem_closure_pair_iff i _).2 ⟨e, rfl⟩))
    exact ⟨e', (Subtype.ext he').symm⟩

end UniversalPairing

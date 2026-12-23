/-
The quantum PSU(n) invariant of the lens spaces L(f, 1) at a prime.
-/
import Canon.Lemmas.HabiroRing.AdicValue
import Canon.Lemmas.FurtherNotions.LensSeries.LevelSum
import Canon.Lemmas.FurtherNotions.LensSeries.RootWeights
import Canon.Lemmas.FurtherNotions.LensSeries.TypeA
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights
import Canon.Lemmas.Tilting.LowRank.CartanData
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The quantum `PSU(n)` invariant of the lens spaces `L(f, 1)`

At a prime `p > n` the surgery formula of the quantum `PSU(n)` invariant gives the unknot with
framing `f > 0` a number that, times the Legendre symbol of `f` to the power `n - 1`, is congruent
to the series of the lens space.

## Main results

* `FurtherNotions.LensSeries.isCongr_formula_unknot`: the congruence.
* `FurtherNotions.LensSeries.jacobiSym_pow_eq_of_congruence`: no other sign gives it.
-/

noncomputable section

open scoped Manifold
open Finset CyclotomicAdic OhtsukiGauss QuantumGroup QuantumGroup.CartanDatum QuantumInvariant
  WRT WRT.Lie

namespace FurtherNotions.LensSeries

variable {m p : ℕ} [hp : Fact p.Prime] {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin m → ℤ} {w₀ : List (Fin m)} {b : ℕ} {w : List (Fin (b - 1) × Bool)} {f : ℕ}
  {e : Fin 1 → ReshetikhinTuraev.Component w}

/-- **The lens spaces.** At a prime `p > n = m + 1` the value of the surgery formula of `PSU(n)` on
the unknot with framing `f > 0`, times the Legendre symbol of `f` to the rank `m`, is congruent to
the series of the lens space to the order `p - 2`. -/
theorem isCongr_formula_unknot (hm : 1 ≤ m) (hmp : m + 1 < p)
    (h : IsLevelValue.IsModule (typeA m) (p - (m + 1)) ρ col w₀)
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => (f : ℤ)⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (hf : ¬ p ∣ f) :
    IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) (p - 2) (lensSeries (m + 1) f)
      ((jacobiSym f p : ℂ) ^ m *
        IsLevelValue.formula (typeA m) (p - (m + 1)) (IsPSUValue.rootWeights (m + 1)) ρ col
          (braiding (typeA m) ratParam ρ ρ w₀) w) := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have hp2 : p ≠ 2 := by omega
  have hfz : (f : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff f p).not.2 hf
  have hdet : ((typeA m).index : ZMod p) ≠ 0 := by
    rw [index_typeA]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (m + 1) p).not.2 fun h =>
      absurd (Nat.le_of_dvd m.succ_pos h) (by omega)
  have hJ : (jacobiSym f p : ℂ) = legendre p (f : ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]
    rfl
  have hsq : legendre p (f : ZMod p) * legendre p (f : ZMod p) = 1 := by
    rw [← map_mul, ← sq]
    simp [quadraticChar_sq_one' hfz]
  have hval := formula_unknot hζ (isSimple_typeA hm) (fun _ => rfl)
    (by rw [typeA_dualCoxeterNumber]; omega) hp2 (fun μ => mem_rootWeights_iff) h hdet hw
    (Int.natCast_pos.2 (Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ dvd_zero p)))
    (by rwa [Int.cast_natCast])
  rw [Int.cast_natCast, prod_positiveRoots_typeA m fun t : ℤ =>
    (character hζ (-((t : ZMod p) / f)) - 1) / (character hζ (-t) - 1)] at hval
  rw [hval, hJ, Fintype.card_fin, ← mul_assoc, ← mul_pow, hsq, one_pow, one_mul]
  simpa using isCongr_lensSeries hζ hp2 (n := m + 1) hmp.le hf (six_mul_form_twoRho_rho_typeA m)

/-- **The sign.** If the value of the surgery formula on the unknot, times the power `a` of the
Legendre symbol, is congruent to the first term of the series of the lens space, then this power is
the power `m`. -/
theorem jacobiSym_pow_eq_of_congruence (hm : 1 ≤ m) (hmp : m + 1 < p)
    (h : IsLevelValue.IsModule (typeA m) (p - (m + 1)) ρ col w₀)
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => (f : ℤ)⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (hf : ¬ p ∣ f) {a : ℕ}
    (hc : ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧
      ∃ c ∈ Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / p)},
        (d : ℂ) * ((jacobiSym f p : ℂ) ^ a *
          IsLevelValue.formula (typeA m) (p - (m + 1)) (IsPSUValue.rootWeights (m + 1)) ρ col
            (braiding (typeA m) ratParam ρ ρ w₀) w -
          ∑ i ∈ range 1, ((PowerSeries.coeff i (lensSeries (m + 1) f) : ℚ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I / p) - 1) ^ i) =
          (Complex.exp (2 * Real.pi * Complex.I / p) - 1) ^ 1 * c) :
    jacobiSym f p ^ a = jacobiSym f p ^ m := by
  have hJ : ∀ i : ℕ, jacobiSym f p ^ i = 1 ∨ jacobiSym f p ^ i = -1 := fun i => by
    rw [← mul_self_eq_one_iff, ← mul_pow, ← sq, jacobiSym.sq_one, one_pow]
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hf
  by_contra hne
  have hs : jacobiSym f p ^ m = -jacobiSym f p ^ a := by
    rcases hJ a with h | h <;> rcases hJ m with h' | h' <;> simp_all
  obtain ⟨-, d₁, hd₁, c₁, hc₁, e₁⟩ :=
    ((isCongr_formula_unknot hm hmp h hw hf).mono (M := 1) (by omega)).exists_congruence
  obtain ⟨d₂, hd₂, c₂, hc₂, e₂⟩ := hc
  have hζ := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hf0 : (f : ℂ) ^ ((m + 1) * m / 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 fun h0 => hf (h0 ▸ dvd_zero p))
  rw [← Int.cast_pow] at e₁ e₂
  rw [hs] at e₁
  simp only [range_one, sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_lensSeries, Nat.add_sub_cancel] at e₁ e₂
  have h2 : ¬ (p : ℤ) ∣ 2 := fun h2 =>
    absurd (Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.1 h2)) (by omega)
  refine hp'.not_dvd_mul (hp'.not_dvd_mul hd₁ hd₂) h2 (natCast_dvd_of_eq_sub_one_mul hp.out
    one_ne_zero (by simpa using hζ)
    (c := -((f ^ ((m + 1) * m / 2) : ℕ) * (d₂ * c₁ + d₁ * c₂))) ?_ ?_)
  · exact neg_mem (mul_mem (natCast_mem _ _) (add_mem (mul_mem (intCast_mem _ _) hc₁)
      (mul_mem (intCast_mem _ _) hc₂)))
  · push_cast at e₁ e₂ ⊢
    generalize (f : ℂ) ^ ((m + 1) * m / 2) = F at *
    have hF := mul_inv_cancel₀ hf0
    linear_combination -F * d₂ * e₁ - F * d₁ * e₂ - 2 * d₁ * d₂ * hF

end FurtherNotions.LensSeries

end

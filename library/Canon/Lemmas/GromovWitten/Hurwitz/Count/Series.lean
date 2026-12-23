/-
The exponential series of the factorisations into transpositions.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Schur
import Canon.Lemmas.GromovWitten.Hurwitz.FactorizationSeries
import Canon.Lemmas.Homfly.TorusKnot.FramedValue

/-!
# The series of all factorisations

## Main results

* `GromovWitten.factorizationSeries_eq`: the series of factorisations counts the words of
  transpositions with a given product.
-/

open Equiv Finset SymmetricFunction Homfly.TorusKnot Nat

namespace GromovWitten

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The series of factorisations** is the exponential series of the words of transpositions
whose product is a given permutation with the given cycle lengths. -/
theorem factorizationSeries_eq {σ : Perm α} {L : List ℕ+}
    (h : σ.cycleWeight (powerSum ℚ) = (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod) :
    factorizationSeries L = HahnSeries.ofPowerSeries ℤ ℂ
        (wordSeries (transpositions α) fun v => if v.prod = σ then 1 else 0) := by
  obtain ⟨χ, hχ⟩ := exists_sum_cycleWeight_eq σ
  have h0 := hχ 0
  simp only [words, sum_singleton, List.prod_nil, mul_one, pow_zero] at h0
  set e : YoungDiagram → ℚ := fun Y =>
    specializePowerSum (fun k => if k = 1 then (1 : ℚ) else 0) (schur ℚ Y)
  have hP : (wordSeries (transpositions α) fun v => if v.prod = σ then (1 : ℂ) else 0) =
      ∑ Y ∈ LMOV.diagramsOfSize (Fintype.card α), PowerSeries.C ((χ Y * e Y : ℚ) : ℂ) *
        PowerSeries.rescale ((Y.kappa : ℂ) / 2) (PowerSeries.exp ℂ) := by
    ext r
    have h1 : ∑ v ∈ words (transpositions α) r, (if v.prod = σ then (1 : ℂ) else 0) =
        (factorizationCount r σ : ℚ) := by
      simp [factorizationCount]
    rw [wordSeries, PowerSeries.coeff_mk, h1, factorizationCount_eq (hχ r), Rat.cast_sum, sum_div,
      map_sum]
    refine sum_congr rfl fun Y _ => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    push_cast
    ring
  have hL : factorizationSeries L = MvPolynomial.eval (fun j => if j = 0 then 1 else 0)
    (framedProduct 1 (L.map fun w : ℕ+ => ((w : ℕ) : ℤ))) := rfl
  rw [hL, ← framing_prod_powerSum one_ne_zero, ← h, h0, hP]
  simp only [map_sum, map_rat_smul, framing_schur]
  refine sum_congr rfl fun Y _ => ?_
  have hv : MvPolynomial.eval (fun j => if j = 0 then (1 : LaurentSeries ℂ) else 0)
      (specializePowerSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries ℂ)))
        (schur ℚ Y)) = HahnSeries.C ((e Y : ℚ) : ℂ) := by
    have h1 := ringHom_specializePowerSum ((HahnSeries.C (Γ := ℤ)).comp (algebraMap ℚ ℂ))
      (fun k => if k = 1 then (1 : ℚ) else 0) (schur ℚ Y)
    refine (ringHom_specializePowerSum (K := MvPolynomial ℕ (LaurentSeries ℂ))
      (L := LaurentSeries ℂ) (MvPolynomial.eval fun j => if j = 0 then 1 else 0) _ _).trans
      (Eq.trans ?_ h1.symm)
    refine DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun m =>
      completeOfPowerSum_congr (fun k hk => ?_) (m + 1))) (schur ℚ Y)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rcases k with _ | k <;> simp
  rw [MvPolynomial.smul_eval, hv, mul_one, map_mul, HahnSeries.ofPowerSeries_C, expPow,
    ← Rat.cast_smul_eq_qsmul ℂ, ← HahnSeries.C_mul_eq_smul, Rat.cast_mul, map_mul]
  ring

end GromovWitten

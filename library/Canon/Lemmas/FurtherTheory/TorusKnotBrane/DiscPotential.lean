/-
The disc potential of the mirror curve and the disc invariants.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Disc
import Canon.Lemmas.Homfly.FangZong.Coefficients

/-!
# The disc potential and the disc invariants

For small `q` the divisible part of the disc potential is, up to `Q`, the generating series of the
disc invariants, which have a closed formula.

## Main results

* `FurtherTheory.TorusKnotBrane.sum_openInvariant`: the invariants of genus zero of given windings,
  as a polynomial in `q`.
* `FurtherTheory.TorusKnotBrane.exists_hasDivisiblePart_diskPotential`: the disc.
-/

noncomputable section

open Filter GromovWitten.TorusKnotBrane Homfly.TorusKnot TopologicalRecursion
open scoped Topology

namespace FurtherTheory.TorusKnotBrane

variable {P Q : ℕ}

/-- The generating polynomial of the invariants of genus zero is the value of a glued polynomial. -/
theorem sum_openInvariant (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {h : ℕ}
    (w : Fin (h + 1) → ℕ+) (q : ℂ) :
    ∑ d ∈ Finset.range (Q * ∑ i, (w i : ℕ) + 1),
      ((openInvariant P Q 0 d fun i => (w i : ℕ) : ℚ) : ℂ) * q ^ d = -mirrorValue P hQ 0 w q := by
  set G := gluedPoly ((P : ℂ) / Q) 0 (Q.toPNat hQ * w 0)
    (List.ofFn fun i : Fin h => Q.toPNat hQ * w i.succ) with hG
  have hdeg : G.natDegree < Q * ∑ i, (w i : ℕ) + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_gluedPoly_le _ _ _ _).trans_eq ?_)
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum, List.map_ofFn, List.sum_ofFn]
    rfl
  have hd : ∀ d, ((openInvariant P Q 0 d fun i => (w i : ℕ) : ℚ) : ℂ) =
      -(-1) ^ ((P + Q) * ∑ i, (w i : ℕ)) / (∏ i, (w i : ℂ)) * G.coeff d := fun d => by
    have h1 := congrArg (PowerSeries.coeff d) (isGlued_zero hP hQ hPQ h w)
    have hg := coeff_evalSigma_cumulant ((P : ℂ) / Q) 0 (Q.toPNat hQ * w 0)
      (List.ofFn fun i : Fin h => Q.toPNat hQ * w i.succ) d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul] at h1
    rw [List.length_ofFn] at hg
    rw [h1, hg, ← hG, show ((-1 : ℂ) ^ (((0 : ℕ) : ℤ) - 1)) = -1 by norm_num, neg_one_mul]
  generalize Q * ∑ i, (w i : ℕ) + 1 = N at hdeg ⊢
  rw [mirrorValue, ← hG, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hd]
  ring

/-- For small `q` the mirror curve has coordinates and invariants of genus zero. -/
theorem exists_mirrorInvariants (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    ∃ (γ δ : ℤ) (ε : ℝ), (Q : ℤ) * δ - P * γ = 1 ∧ 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      q ≠ 1 ∧ (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧ (∃ l : ℂˣ, (l : ℂ) ^ 2 * q = 1) ∧
        ∃ R σ ω, IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R σ ω := by
  obtain ⟨γ, δ, hdet⟩ : ∃ γ δ : ℤ, (Q : ℤ) * δ - (P : ℤ) * γ = 1 := by
    obtain ⟨u, v, h⟩ := hPQ.isCoprime
    exact ⟨-u, v, by linear_combination h⟩
  have hPQ0 : ((P : ℂ) + Q) ≠ 0 := by exact_mod_cast (show P + Q ≠ 0 by omega)
  have hcont : ∀ᶠ q : ℂ in 𝓝 0,
      q ≠ 1 ∧ ((P : ℂ) * (q - 1) - Q * (q + 1)) ^ 2 - 4 * q * (Q : ℂ) ^ 2 ≠ 0 :=
    (eventually_ne_nhds zero_ne_one).and
      ((by fun_prop : ContinuousAt
        (fun q : ℂ => ((P : ℂ) * (q - 1) - Q * (q + 1)) ^ 2 - 4 * q * (Q : ℂ) ^ 2) 0).eventually_ne
        (by
          have := pow_ne_zero 2 hPQ0
          intro e
          exact this (by linear_combination e)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hcont
  refine ⟨γ, δ, ε, hdet, hε, fun q hq0 hq => ?_⟩
  obtain ⟨hq1, hD⟩ := hball (show dist q 0 < ε by rwa [dist_zero_right])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q⁻¹ (n := 2) two_pos
  have hr0 : r ≠ 0 := fun e => inv_ne_zero hq0 (by rw [← hr, e]; ring)
  have hlq : ((Units.mk0 r hr0 : ℂˣ) : ℂ) ^ 2 * q = 1 := by
    rw [Units.val_mk0, hr, inv_mul_cancel₀ hq0]
  obtain ⟨R, -, -, ⟨σ, hσ⟩, hρ, hω⟩ := exists_mirrorCurve hP hQ hlq hq1 hD hdet
  obtain ⟨ω, hω⟩ := hω σ hσ
  exact ⟨hq1, hρ, ⟨_, hlq⟩, R, σ, ω, hω⟩

/-- **The disc theorem**: for small `q` and any coordinate `ρ` the divisible part of the disc
potential has, up to `Q`, the polynomials in `q` of the disc invariants as coefficients. -/
theorem exists_hasDivisiblePart_diskPotential (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε → ∀ ρ, IsMirrorCoordinate P Q q ρ →
      ∃ a, HasDivisiblePart Q (diskPotential q ρ) a ∧ ∀ w : Fin 1 → ℕ+,
        (Q : ℂ) * a (fun i => w i) = ∑ d ∈ Finset.range (Q * w 0 + 1),
          ((openInvariant P Q 0 d fun i => (w i : ℕ) : ℚ) : ℂ) * q ^ d := by
  obtain ⟨γ, δ, ε, hdet, hε, h⟩ := exists_mirrorInvariants hP hQ hPQ
  refine ⟨ε, hε, fun q hq0 hq ρ hρ => ?_⟩
  obtain ⟨hq1, -, ⟨l, hlq⟩, R, σ, ω, hω⟩ := h q hq0 hq
  obtain ⟨a, ha, -, hw⟩ := exists_hasDivisiblePart_disk hP hQ hlq hq1 hdet hω hρ
  exact ⟨a, ha, fun w => by rw [hw, ← sum_openInvariant hP hQ hPQ, Fin.sum_univ_one]⟩

end FurtherTheory.TorusKnotBrane

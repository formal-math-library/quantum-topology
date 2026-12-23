/-
The theorem of Fang and Zong from the glued form of the localisation invariants.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.Lemmas.Homfly.FangZong.Coefficients
import Canon.Lemmas.Homfly.FangZong.DivisorEquation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# From the glued invariants to the mirror curve

If the series in `q` of the open invariants are the glued values of the cumulants of the torus
knot, the open potentials are the divisible parts of the potentials of the mirror curve.

## Main definitions

* `GromovWitten.TorusKnotBrane.IsGlued`: the glued form of the invariants.

## Main results

* `GromovWitten.TorusKnotBrane.hasSum_openPotential`: the invariants summed at a number `q`.
* `GromovWitten.TorusKnotBrane.exists_curve_of_isGlued`: the comparison with the curve.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Filter TopologicalRecursion Homfly.TorusKnot
open scoped Topology

variable {P Q : ℕ} {γ δ : ℤ}

/-- The series in `q` of the invariants of genus `g` and windings `w` are the values at
`p_k = (1 - q^k) / ς(k)` of the cumulant of the parts `Q w`, with the sign
`(-1)^(g-1) (-1)^((P+Q)|w|)`, over `∏ w`. -/
def IsGlued (P : ℕ) {Q : ℕ} (hQ : 0 < Q) (g : ℕ) : Prop :=
  ∀ (h : ℕ) (w : Fin (h + 1) → ℕ+),
    PowerSeries.mk (fun d => ((openInvariant P Q g d fun i => (w i : ℕ) : ℚ) : ℂ)) =
      PowerSeries.C ((-1 : ℂ) ^ ((g : ℤ) - 1) * (-1) ^ ((P + Q) * ∑ i, (w i : ℕ)) /
          ∏ i, (w i : ℂ)) *
        (evalSigma ((PowerSeries.C : ℂ →+* PowerSeries ℂ)) (fun j => 1 - PowerSeries.X ^ (j + 1))
          (cumulant (gPos ((P : ℂ) / Q)) (Q.toPNat hQ * w 0)
            (List.ofFn fun i => Q.toPNat hQ * w i.succ))).coeff (2 * (g : ℤ) - 1 + h)

/-- The coefficients of the open potential at multiples of the class `H`. -/
theorem coeff_openPotential (hP : 0 < P) (hQ : 0 < Q) {g h : ℕ} {μ : Fin (h + 1) → ℕ}
    (hμ : ∀ j, 0 < μ j) (d ℓ : ℕ) : MvPowerSeries.coeff (Finsupp.single 1 ℓ) (PowerSeries.coeff d
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) (openPotential P Q g (h + 1)))) =
      (d : ℚ) ^ ℓ / ℓ.factorial * openInvariant P Q g d μ := by
  rw [div_mul_eq_mul_div, ← openInvariant_replicate hP hQ hμ]
  simp only [MvPowerSeries.coeff_apply, openPotential]
  erw [PowerSeries.coeff_mk]
  refine (if_pos hμ).trans ?_
  simp

/-- **The invariants summed at a number `q = exp τ`.** -/
theorem hasSum_openPotential (hP : 0 < P) {hQ : 0 < Q} {g : ℕ} (hA : IsGlued P hQ g) (q : ℂ) {h : ℕ}
    {a : (Fin (h + 1) → ℕ) → ℂ} {s : ℂ} (hzero : ∀ μ, (∃ i, μ i = 0) → a μ = 0)
    (hval : ∀ w : Fin (h + 1) → ℕ+,
      s * a (fun i => w i) = (-1 : ℂ) ^ ((g : ℤ) - 1) * mirrorValue P hQ g w q)
    (μ : Fin (h + 1) → ℕ) (τ : ℂ) (hτ : Complex.exp τ = q) :
    ∃ f : ℕ → ℂ, (∀ d, HasSum (fun ℓ => ((MvPowerSeries.coeff (Finsupp.single 1 ℓ)
      (PowerSeries.coeff d (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
        (openPotential P Q g (h + 1)))) : ℚ) : ℂ) * τ ^ ℓ) (f d)) ∧ HasSum f (s * a μ) := by
  classical
  have hco : ∀ d ℓ, MvPowerSeries.coeff (Finsupp.single 1 ℓ) (PowerSeries.coeff d
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) (openPotential P Q g (h + 1)))) =
      if ∀ j, 0 < μ j then (d : ℚ) ^ ℓ / ℓ.factorial * openInvariant P Q g d μ else 0 := by
    intro d ℓ
    by_cases hμ : ∀ j, 0 < μ j
    · rw [if_pos hμ, coeff_openPotential hP hQ hμ]
    · simp only [MvPowerSeries.coeff_apply, openPotential]
      erw [PowerSeries.coeff_mk]
      exact (if_neg hμ).trans (if_neg hμ).symm
  refine ⟨fun d => (if ∀ j, 0 < μ j then (openInvariant P Q g d μ : ℂ) else 0) * q ^ d,
    fun d => ?_, ?_⟩
  · simp only [hco]
    split_ifs with hμ
    · have he := ((NormedSpace.expSeries_div_hasSum_exp ((d : ℂ) * τ)).mul_left
        ((openInvariant P Q g d μ : ℚ) : ℂ))
      rw [← Complex.exp_eq_exp_ℂ, Complex.exp_nat_mul, hτ] at he
      refine he.congr_fun fun ℓ => ?_
      push_cast
      rw [mul_pow]
      ring
    · simp
  by_cases hμ : ∀ j, 0 < μ j
  · obtain ⟨w, rfl⟩ : ∃ w : Fin (h + 1) → ℕ+, (fun i => (w i : ℕ)) = μ :=
      ⟨fun i => ⟨μ i, hμ i⟩, rfl⟩
    simp only [if_pos hμ]
    set K := List.ofFn fun i => Q.toPNat hQ * w i.succ with hK
    set S := (evalSigma ((PowerSeries.C : ℂ →+* PowerSeries ℂ))
      (fun j => 1 - PowerSeries.X ^ (j + 1))
        (cumulant (gPos ((P : ℂ) / Q)) (Q.toPNat hQ * w 0) K)).coeff (2 * (g : ℤ) - 1 + h) with hS
    have hs := hasSum_eval_gluedPoly (f := (P : ℂ) / Q) (g := g) (m := Q.toPNat hQ * w 0) (K := K)
      (a := fun d => PowerSeries.coeff d S)
      (by
        rw [hK, List.length_ofFn, ← hK, ← hS]
        exact PowerSeries.ext fun d => PowerSeries.coeff_mk _ _) q
    have hsum := hs.mul_left ((-1 : ℂ) ^ ((g : ℤ) - 1) * (-1) ^ ((P + Q) * ∑ i, (w i : ℕ)) /
      ∏ i, (w i : ℂ))
    rw [show s * a (fun i => w i) = (-1 : ℂ) ^ ((g : ℤ) - 1) *
        (-1) ^ ((P + Q) * ∑ i, (w i : ℕ)) / (∏ i, (w i : ℂ)) *
          (gluedPoly ((P : ℂ) / Q) g (Q.toPNat hQ * w 0) K).eval q by
      rw [hval, mirrorValue]
      ring]
    refine hsum.congr_fun fun d => ?_
    have hd := congrArg (PowerSeries.coeff d) (hA h w)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul] at hd
    rw [hd, mul_assoc]
  · simp only [if_neg hμ, zero_mul]
    push Not at hμ
    obtain ⟨i, hi⟩ := hμ
    rw [hzero μ ⟨i, by omega⟩, mul_zero]
    exact hasSum_zero

/-- **The comparison with the mirror curve.** -/
theorem exists_curve_of_isGlued (hP : 0 < P) (hQ : 0 < Q) (hdet : (Q : ℤ) * δ - (P : ℤ) * γ = 1)
    (hA : ∀ g, IsGlued P hQ g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      let dx := logDeriv (mirrorX P Q q)
      let dy := mirrorDy γ δ q
      ∃ R : Finset ℂ, R.card = 2 ∧
        (∀ U, U ∈ R ↔ U ≠ 0 ∧ 1 + U ≠ 0 ∧ 1 + q * U ≠ 0 ∧ dx U = 0) ∧
        (∃ σ : ℂ → ℂ → ℂ, ∀ a ∈ R, IsDeckInvolution dx a (σ a)) ∧
        (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
        ∀ σ : ℂ → ℂ → ℂ, (∀ a ∈ R, IsDeckInvolution dx a (σ a)) →
          (∃ ω, IsGenusZeroInvariants dx dy R σ ω) ∧
          ∀ ω, IsGenusZeroInvariants dx dy R σ ω → ∀ ρ, IsMirrorCoordinate P Q q ρ →
            let F : (g n : ℕ) → (Fin n → ℕ) → ℕ → ℕ → ℂ := fun g n μ d ℓ =>
              ((MvPowerSeries.coeff (Finsupp.single 1 ℓ) (PowerSeries.coeff d
                (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
                  (openPotential P Q g n))) : ℚ) : ℂ)
            let Sums : (g n : ℕ) → (Fin n → ℕ) → ℂ → Prop := fun g n μ S =>
              ∀ τ : ℂ, Complex.exp τ = q →
                ∃ f : ℕ → ℂ, (∀ d, HasSum (fun ℓ => F g n μ d ℓ * τ ^ ℓ) (f d)) ∧ HasSum f S
            (∃ a, HasDivisiblePart Q (diskPotential q ρ) a ∧
              ∀ μ : Fin 1 → ℕ, Sums 0 1 μ ((-1) ^ ((0 : ℤ) - 1 + 1) * (Q : ℂ) * a μ)) ∧
            (∃ a, HasDivisiblePart Q (bidifferentialPotential ρ) a ∧
              ∀ μ : Fin 2 → ℕ, Sums 0 2 μ ((-1) ^ ((0 : ℤ) - 1 + 2) * (Q : ℂ) ^ 2 * a μ)) ∧
            ∀ g n : ℕ, 0 < n → 2 < 2 * g + n →
              ∃ a, HasDivisiblePart Q (fun η => potential (ω g n) fun i => ρ (η i)) a ∧
                ∀ μ : Fin n → ℕ,
                  Sums g n μ ((-1) ^ ((g : ℤ) - 1 + n) * (Q : ℂ) ^ n * a μ) := by
  have hPQ : ((P : ℂ) + Q) ≠ 0 := by exact_mod_cast (show P + Q ≠ 0 by omega)
  have hcont : ∀ᶠ q : ℂ in 𝓝 0,
      q ≠ 1 ∧ ((P : ℂ) * (q - 1) - Q * (q + 1)) ^ 2 - 4 * q * (Q : ℂ) ^ 2 ≠ 0 :=
    (eventually_ne_nhds zero_ne_one).and
      ((by fun_prop : ContinuousAt
        (fun q : ℂ => ((P : ℂ) * (q - 1) - Q * (q + 1)) ^ 2 - 4 * q * (Q : ℂ) ^ 2) 0).eventually_ne
        (by
          have := pow_ne_zero 2 hPQ
          intro e
          exact this (by linear_combination e)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hcont
  refine ⟨ε, hε, fun q hq0 hq => ?_⟩
  obtain ⟨hq1, hD⟩ := hball (show dist q 0 < ε by rwa [dist_zero_right])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q⁻¹ (n := 2) two_pos
  have hr0 : r ≠ 0 := fun e => inv_ne_zero hq0 (by rw [← hr, e]; ring)
  set l : ℂˣ := Units.mk0 r hr0 with hl
  have hlq : (l : ℂ) ^ 2 * q = 1 := by rw [hl, Units.val_mk0, hr, inv_mul_cancel₀ hq0]
  intro dx dy
  obtain ⟨R, hcard, hmem, hσ, hρ, hω⟩ := exists_mirrorCurve hP hQ hlq hq1 hD hdet
  refine ⟨R, hcard, hmem, hσ, hρ, fun σ hσ => ⟨hω σ hσ, fun ω hω ρ hρ => ?_⟩⟩
  intro F
  refine ⟨?_, ?_, fun g n hn hs => ?_⟩
  · obtain ⟨a, ha, h0, hw⟩ := exists_hasDivisiblePart_disk hP hQ hlq hq1 hdet hω hρ
    refine ⟨a, ha, fun μ => hasSum_openPotential hP (hA 0) q (h := 0)
      (s := (-1) ^ ((0 : ℤ) - 1 + 1) * (Q : ℂ)) h0 (fun w => ?_) μ⟩
    norm_num [hw]
  · obtain ⟨a, ha, h0, hw⟩ := exists_hasDivisiblePart_annulus hP hQ hlq hq1 hdet hω hρ
    refine ⟨a, ha, fun μ => hasSum_openPotential hP (hA 0) q (h := 1)
      (s := (-1) ^ ((0 : ℤ) - 1 + 2) * (Q : ℂ) ^ 2) h0 (fun w => ?_) μ⟩
    rw [mul_assoc, hw]
    norm_num
  · obtain ⟨h, rfl⟩ : ∃ h, n = h + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, ha, h0, hw⟩ :=
      exists_hasDivisiblePart_potential hP hQ hlq hq1 hdet hω hρ (g := g) (h := h) (by omega)
    refine ⟨a, ha, fun μ => hasSum_openPotential hP (hA g) q
      (s := (-1) ^ ((g : ℤ) - 1 + (h + 1 : ℕ)) * (Q : ℂ) ^ (h + 1)) h0 (fun w => ?_) μ⟩
    have hsq : (-1 : ℂ) ^ (h + 1) * (-1) ^ (h + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [mul_assoc, hw, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
    linear_combination ((-1 : ℂ) ^ ((g : ℤ) - 1) * mirrorValue P hQ g w q) * hsq

end GromovWitten.TorusKnotBrane

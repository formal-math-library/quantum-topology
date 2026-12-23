/-
Quantum SU(2) invariants of 3-manifolds that grow like a power of the level with the exponent in
thirds.
-/
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Lemmas.Disproofs.Proofs.LogarithmicGrowth
import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Proofs.Expansion
import Canon.Lemmas.FurtherProofs.FigureEightGrowth.PeakWidth
import Canon.Lemmas.FurtherProofs.FigureEightSurgery.Proofs.Ratio

/-!
# The conjecture of the asymptotic expansion, as we formalise it, fails in Lean for sums of figure-eight knots

Let `M_p` be the result of the surgery with the framing `0` on the connected sum of `p` figure-eight
knots.  At the level `r` the quotient of the quantum `SU(2)` invariants of `M_p` and of `S¹ × S²` is
`(2 / r) ∑_{l < r} sin (π l / r) ^ 2 J_l ^ p`, where `J_l` is the coloured Jones value of the
figure-eight knot for the dimension `l`.  When `3` divides `r`, the values `J_l` have a peak at
`l = r / 3`, where two critical points of the phase meet, and its width is of the order of
`r ^ (1 / 3)`.  So the quotients for `p = 16` and `p = 32` cannot both have the size of a
half-integral power of `r` times a power of `log r`, as the expansion of the conjecture demands.

## Main results

* `FurtherProofs.FigureEight.exists_isValue_div`: the manifolds and their invariants.
* `FurtherProofs.FigureEight.not_forall_exists_asymptotic_expansion_quantumInvariant`: the
  conjecture of the asymptotic expansion, with half-integral exponents and polynomials in the
  logarithm of the level, fails as we read it.
-/

noncomputable section

namespace FurtherProofs.FigureEight

open QuantumGroup FurtherProofs.ExpansionGrowth
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

/-- The root of unity of the level `r` of `SU(2)`. -/
theorem exp_level (r : ℕ) :
    Complex.exp (2 * π * Complex.I / (2 * (CartanDatum.typeA 1).rootLengthRatio *
        (CartanDatum.typeA 1).index * r)) =
      Complex.exp (2 * π * Complex.I / ((2 * (2 * r) : ℕ) : ℂ)) := by
  rw [CartanDatum.rootLengthRatio_of_cartan_eq_A (C := CartanDatum.typeA 1) rfl,
    QuantumInvariant.index_typeA_one]
  congr 2
  push_cast
  ring

/-- The even power sums are not negative. -/
theorem powerSum_nonneg {p : ℕ} (hp : Even p) (r : ℕ) : 0 ≤ powerSum p r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hp.pow_nonneg _)

/-- The zero surgery on the connected sum of `p` figure-eight knots, and `S¹ × S²`, with their
quantum `SU(2)` invariants at all levels. -/
theorem exists_isValue_div {p : ℕ} (hp : p ≠ 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (τ τ₀ : ℕ → ℂ),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∀ r : ℕ, 2 ≤ r →
        WRT.Lie.IsValue (CartanDatum.typeA 1)
          (Complex.exp (2 * π * Complex.I / (2 * (CartanDatum.typeA 1).rootLengthRatio *
            (CartanDatum.typeA 1).index * r))) M o (τ r) ∧
        WRT.Lie.IsValue (CartanDatum.typeA 1)
          (Complex.exp (2 * π * Complex.I / (2 * (CartanDatum.typeA 1).rootLengthRatio *
            (CartanDatum.typeA 1).index * r))) N oN (τ₀ r) ∧
        τ r / τ₀ r = ((2 / r * powerSum p r : ℝ) : ℂ) := by
  obtain ⟨M, _, _, _, o, hT2, hcpt, hconn, hM⟩ :=
    Disproofs.exists_isClosureSurgery_of_word (sumWord p)
  obtain ⟨N, _, _, _, oN, hdiff, hN⟩ := Disproofs.exists_circle_prod_sphere_isClosureSurgery
  set ζ : ℕ → ℂ := fun r => Complex.exp (2 * π * Complex.I / ((2 * (2 * r) : ℕ) : ℂ)) with hζ
  have hlevel : ∀ r, 2 ≤ r → WRT.Lie.IsStrongKirbyLevel (CartanDatum.typeA 1) (ζ r) := by
    intro r hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have h := WRT.Lie.isStrongKirbyLevel_typeA_exp (m := 1) QuantumInvariant.isSimple_typeA_one k
    rwa [Disproofs.exp_level_typeA_one] at h
  choose n ρ col hmod using fun r => WRT.Lie.exists_isColourModule_typeA_one (ζ r)
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, N, inferInstance, inferInstance,
    inferInstance, oN,
    fun r => WRT.Lie.IsValue.surgeryValue (CartanDatum.typeA 1) (ζ r) (ρ r) (col r)
      (braiding (CartanDatum.typeA 1) WRT.Lie.ratParam (ρ r) (ρ r) [0]) (sumWord p),
    fun r => WRT.Lie.IsValue.surgeryValue (CartanDatum.typeA 1) (ζ r) (ρ r) (col r)
      (braiding (CartanDatum.typeA 1) WRT.Lie.ratParam (ρ r) (ρ r) [0])
        ([] : List (Fin (1 - 1) × Bool)), hT2, hcpt, hconn, hdiff, fun r hr => ?_⟩
  rw [exp_level]
  exact ⟨⟨hlevel r hr, n r, ρ r, col r, [0], 2 * p + 1, sumWord p, hmod r, hM, rfl⟩,
    ⟨hlevel r hr, n r, ρ r, col r, [0], 1, [], hmod r, hN, rfl⟩,
    surgeryValue_sumWord_div hr rfl (hmod r) hp⟩

/-- **The conjecture of the asymptotic expansion, as we formalise it, fails in Lean**, also with
half-integral exponents and with amplitudes that are polynomials in the logarithm of the level: in this reading it fails for `SU(2)` and the
result of the surgery with the framing `0` on the connected sum of `16` or of `32` figure-eight
knots.  This is the negation of `Gauge.exists_asymptotic_expansion_quantumInvariant`. -/
theorem not_forall_exists_asymptotic_expansion_quantumInvariant :
    ¬ ∀ {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
      (_ : Gauge.IsCompactSimplyConnectedSimple G) {ι : Type} [Fintype ι] [DecidableEq ι]
      (C : CartanDatum ι) (_ : C.IsSimple) (_ : Gauge.HasCartanType G C.cartan)
      {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M)
      {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
      (_ : Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ r : ℕ, C.dualCoxeterNumber ≤ r →
        (∃ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * r))) M o z) ∧
        (∃ z₀ : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * r))) N oN z₀) ∧
        ∀ z₀ : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * r))) N oN z₀ → z₀ ≠ 0) ∧
      ∃ (m : ℕ) (c : Fin (m + 1) → ℝ), c 0 = 0 ∧
        Function.Injective (fun j => (c j : AddCircle (1 : ℝ))) ∧
        Set.range (fun j => (c j : AddCircle (1 : ℝ))) = Gauge.flatChernSimonsValues o G ∧
        ∃ (d : Fin (m + 1) → ℤ) (b : Fin (m + 1) → ℕ → Polynomial ℂ),
          ∀ E : ℕ, ∃ cE pE : ℝ, ∀ r : ℕ, C.dualCoxeterNumber ≤ r → ∀ z z₀ : ℂ,
            WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
              (2 * C.rootLengthRatio * C.index * r))) M o z →
            WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
              (2 * C.rootLengthRatio * C.index * r))) N oN z₀ →
            ‖z / z₀ -
                ∑ j, Complex.exp (2 * Real.pi * Complex.I * r * c j) *
                  (((r : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) *
                  ∑ e ∈ Finset.range (E + 1),
                    (b j e).eval (Real.log r : ℂ) * (((r : ℝ) ^ (-(e : ℝ) / 2) : ℝ) : ℂ)‖ ≤
              cE * (1 + Real.log r) ^ pE *
                (r : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (E + 1) / 2) := by
  intro H
  have key : ∀ {p : ℕ}, p ≠ 0 → Even p →
      ∃ f : ℕ → ℂ, HasExpansion 2 f ∧ ∀ r, 2 ≤ r → ‖f r‖ = 2 / r * powerSum p r := by
    intro p hp hpe
    obtain ⟨M, _, _, _, o, N, _, _, _, oN, τ, τ₀, _, _, _, hN, hτ⟩ := exists_isValue_div hp
    obtain ⟨-, m, c, -, -, -, d, b, hexp⟩ := H (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      Gauge.isCompactSimplyConnectedSimple_su_two (CartanDatum.typeA 1)
      QuantumInvariant.isSimple_typeA_one Gauge.exists_serre_iso_sl2 o oN hN
    refine ⟨fun r => τ r / τ₀ r, ⟨m, c, d, b, fun E => ?_⟩, fun r hr => ?_⟩
    · obtain ⟨cE, pE, hE⟩ := hexp E
      exact ⟨cE, pE, fun r hr => hE r (by rwa [CartanDatum.typeA_dualCoxeterNumber]) _ _
        (hτ r hr).1 (hτ r hr).2.1⟩
    · change ‖τ r / τ₀ r‖ = _
      rw [(hτ r hr).2.2, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (by positivity) (powerSum_nonneg hpe r)
  obtain ⟨f, hf, hf'⟩ := key (p := 16) (by norm_num) (by decide)
  obtain ⟨g, hg, hg'⟩ := key (p := 32) (by norm_num) (by decide)
  exact false_of_hasExpansion powerSum_isTheta hf hg hf' hg'

end FurtherProofs.FigureEight

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

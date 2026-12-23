/-
The bracket of the self-dual curvature of an approximate solution and a twisted function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coulomb
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantPowers

/-!
# The curvature of approximate solutions

Let the self-dual curvature of a connection be the sum of a bounded form and of one which is small
in `L^(12/5)`.  Then its bracket with a twisted function is bounded in `L²` by the covariant
derivative of the function.  This is the assumption on the curvature in the construction of slices.

## Main results

* `FurtherProofs.PropertyP.eLpNorm_selfDualForm_lie_le`: brackets with forms of this kind.
* `FurtherProofs.PropertyP.IsCovariantJet.eLpNorm_curvatureBracket_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The norm of a self-dual form. -/
private theorem norm_selfDualForm_sq {M : Type*} (f : Fin 3 → M → ℍ[ℝ]) (x : M) :
    ‖selfDualForm f x‖ ^ 2 = ∑ i, ‖f i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp [selfDualForm]

/-- The norm of a bracket. -/
private theorem norm_selfDualForm_lie_le {M : Type*} (f : Fin 3 → M → ℍ[ℝ]) (η : M → ℍ[ℝ]) (x : M) :
    ‖selfDualForm (fun i x => ⁅f i x, η x⁆) x‖ ≤ 2 * ‖selfDualForm f x‖ * ‖η x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_selfDualForm_sq, mul_pow, mul_pow, norm_selfDualForm_sq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_lie_le _ _) 2

/-- **The bracket of the sum of a bounded form and a small one** with a function `η`, where `ζ`
bounds `η` as the covariant derivative does. -/
theorem eLpNorm_selfDualForm_lie_le {M W : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup W] {η : M → ℍ[ℝ]} {ζ : M → W} (hη : AEStronglyMeasurable η μ)
    {S C L κ : ℝ≥0} (h4 : eLpNorm η 4 μ ≤ (S + 1) * (eLpNorm η 2 μ + 3 * eLpNorm ζ 2 μ))
    (h12 : eLpNorm η 12 μ ≤ (S + 1) * (eLpNorm η 4 μ + 3 * eLpNorm ζ 4 μ))
    (hC : eLpNorm η 2 μ ≤ C * eLpNorm ζ 2 μ) {Θ : Fin 3 → M → ℍ[ℝ]} {f : M → FormSpace}
    (hf : AEStronglyMeasurable f μ) (hL : ∀ x, ‖selfDualForm Θ x - f x‖ ≤ L)
    (hκ : eLpNorm f (12 / 5) μ ≤ κ) :
    eLpNorm (selfDualForm fun i x => ⁅Θ i x, η x⁆) 2 μ ≤
      (2 * (L * C + (S + 1) ^ 2 * (C + 3) * κ) : ℝ≥0) * eLpNorm ζ 2 μ +
        (2 * ((S + 1) ^ 2 * (C + 3) * κ) : ℝ≥0) * eLpNorm ζ 4 μ := by
  have hH : ENNReal.HolderTriple (12 / 5) 12 2 := by
    have h : NNReal.HolderTriple (12 / 5) 12 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa using h.coe_ennreal
  set a := eLpNorm ζ 2 μ
  set b := eLpNorm ζ 4 μ
  have h1 : eLpNorm η 12 μ ≤ (S + 1) ^ 2 * (C + 3) * (a + b) := by
    refine h12.trans ?_
    calc (S + 1) * (eLpNorm η 4 μ + 3 * b)
        ≤ (S + 1) * ((S + 1) * (C * a + 3 * a) + (S + 1) * (C + 3) * b) := by
          gcongr
          · exact h4.trans (by gcongr)
          · exact le_mul_of_one_le_of_le le_add_self le_add_self
      _ = _ := by ring
  have h2 (x : M) : ‖selfDualForm (fun i x => ⁅Θ i x, η x⁆) x‖ ≤
      2 * ‖((L : ℝ) • fun x => ‖η x‖) x + ((fun x => ‖f x‖) • fun x => ‖η x‖) x‖ := by
    rw [Pi.smul_apply, Pi.smul_apply', smul_eq_mul, smul_eq_mul, ← add_mul, norm_mul, norm_norm,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    refine (norm_selfDualForm_lie_le _ η x).trans ?_
    gcongr
    linarith [hL x, norm_sub_norm_le (selfDualForm Θ x) (f x)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ h2) 2).trans ((mul_le_mul' le_rfl
    (eLpNorm_add_le (hη.norm.const_smul (L : ℝ)) (hf.norm.smul hη.norm) one_le_two)).trans ?_)
  calc _ ≤ 2 * (L * (C * a) + κ * ((S + 1) ^ 2 * (C + 3) * (a + b))) := by
        rw [eLpNorm_const_smul, eLpNorm_norm, ENNReal.ofReal_ofNat]
        gcongr
        · simp
        · refine (eLpNorm_smul_le_mul_eLpNorm (p := 12 / 5) (q := 12) hη.norm hf.norm).trans ?_
          rw [eLpNorm_norm, eLpNorm_norm]
          gcongr
    _ = _ := by
        push_cast
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The bracket of the curvature of an approximate solution** and a twisted function. -/
theorem IsCovariantJet.eLpNorm_curvatureBracket_le {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (hη : IsCovariantJet he q A η ζ) {S C L κ : ℝ≥0} (hS : IsSobolevPiece I e univ S)
    (hA : IsConnection I q A)
    (hC : eLpNorm η 2 (frameVolume e) ≤ C * eLpNorm ζ 2 (frameVolume e)) {f : M → FormSpace}
    (hf : AEStronglyMeasurable f (frameVolume e))
    (hL : ∀ x, ‖selfDualForm (selfDualCurvature he A) x - f x‖ ≤ L)
    (hκ : eLpNorm f (12 / 5) (frameVolume e) ≤ κ) :
    eLpNorm (curvatureBracket he A η) 2 (frameVolume e) ≤
      (2 * (L * C + (S + 1) ^ 2 * (C + 3) * κ) : ℝ≥0) * eLpNorm ζ 2 (frameVolume e) +
        (2 * ((S + 1) ^ 2 * (C + 3) * κ) : ℝ≥0) * eLpNorm ζ 4 (frameVolume e) :=
  eLpNorm_selfDualForm_lie_le hη.memLp.1 (hη.eLpNorm_four_le hS hA) (hη.eLpNorm_twelve_le hS hA) hC
    hf hL hκ

end FurtherProofs.PropertyP

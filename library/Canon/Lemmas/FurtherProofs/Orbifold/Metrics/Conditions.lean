/-
The inequality of Sobolev over an orbifold for another metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Piece

/-!
# The inequality of Sobolev for another metric of an orbifold

Let the metrics of a smooth family be equal to the given one off a compact set.  If the inequality
of Sobolev holds for the given metric, then it holds with one constant for the parameters near a
given one.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsSobolevPiece.exists_stretch`: the constant.
-/

open scoped Topology NNReal ENNReal
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {T : MetricFrame I X n} {C : ℝ≥0}

/-- The derivatives of a function along the frame. -/
private def derivs (T : MetricFrame I X n) (w : X → ℝ) (x : X) : PiLp 2 fun _ : Fin n => ℝ :=
  WithLp.toLp 2 fun i => T.frameDeriv i w x

private theorem energy_eq (T : MetricFrame I X n) (w : X → ℝ) :
    T.energy w = ∫⁻ x, (‖w x‖ₑ ^ 2 + ‖T.derivs w x‖ₑ ^ 2) ∂T.volume := by
  refine lintegral_congr fun x => congrArg (‖w x‖ₑ ^ 2 + ·) ?_
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm

/-- **The inequality of Sobolev for the metrics of a smooth family.** -/
theorem IsSobolevPiece.exists_stretch [I.Boundaryless] [T2Space X] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch} {K : Set X}
    (hC : T.IsSobolevPiece univ C) (hG : IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (s₀ : P) :
    ∃ C', ∀ᶠ s in 𝓝 s₀, (T.stretch (G s)).IsSobolevPiece univ C' := by
  obtain ⟨B, hB⟩ :=
    MetricBundle.exists_eventually_isJetField_forms hG hK h s₀ (MetricBundle.trivial T ℝ)
  refine ⟨B * (C * (B * B ^ 2) ^ 2), hB.mono fun s ⟨hY, hZ⟩ w hw hc _ => ?_⟩
  have hB : (1 : ℝ≥0∞) ≤ B := by exact_mod_cast hY.one_le
  have h1 (x : X) : ‖T.derivs w x‖ₑ ≤ B * ‖(T.stretch (G s)).derivs w x‖ₑ := by
    have h2 : (G s).inv.componentMap ℝ x ((T.stretch (G s)).derivs w x) = T.derivs w x := by
      have h3 : (T.stretch (G s)).derivs w = (G s).components (T.derivs w) :=
        funext fun y => PiLp.ext fun i => frameDeriv_stretch (G s) i w y
      rw [h3, (G s).inv.componentMap_apply, (G s).components_inv]
    rw [← h2, enorm_eq_nnnorm, enorm_eq_nnnorm]
    exact_mod_cast ((G s).inv.componentMap ℝ x).le_of_opNorm_le (hZ.norm_le x) _
  have h2 : T.energy w ≤ B * B ^ 2 * (T.stretch (G s)).energy w := by
    have h3 (x : X) : ‖w x‖ₑ ^ 2 + ‖T.derivs w x‖ₑ ^ 2 ≤
        B ^ 2 * (‖w x‖ₑ ^ 2 + ‖(T.stretch (G s)).derivs w x‖ₑ ^ 2) := by
      rw [mul_add, ← mul_pow, ← mul_pow]
      exact add_le_add (pow_le_pow_left₀ zero_le (le_mul_of_one_le_left zero_le hB) 2)
        (pow_le_pow_left₀ zero_le (h1 x) 2)
    rw [energy_eq, energy_eq]
    refine (lintegral_mono' hZ.volume_le h3).trans_eq ?_
    rw [lintegral_smul_measure, lintegral_const_mul' _ _ (by simp), smul_eq_mul, mul_assoc]
  have h3 : ∫⁻ x, ‖w x‖ₑ ^ 4 ∂(T.stretch (G s)).volume ≤ B * ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hY.volume_le le_rfl
  refine h3.trans ((mul_le_mul_right ((hC w hw hc (subset_univ _)).trans
    (mul_le_mul_right (pow_le_pow_left₀ zero_le h2 2) _)) _).trans_eq ?_)
  push_cast
  ring

end FurtherProofs.Orbifold.MetricFrame

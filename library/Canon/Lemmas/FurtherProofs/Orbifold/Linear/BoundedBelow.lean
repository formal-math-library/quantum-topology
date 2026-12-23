/-
Operators of Dirac type which are bounded below.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Green
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Operators which are bounded below

A Fredholm operator of Dirac type which, like its formal adjoint, is bounded below on the smooth
sections with compact support is an isomorphism from `L²_1` to `L²`.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isInvertible_diracOperator`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}
  {c : ℝ}

/-- An operator which is bounded below on the smooth sections with compact support has no kernel. -/
private theorem ker_eq_bot_of_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : F.jets →L[ℝ] X} (hc : 0 < c)
    (h : ∀ (K : F.jets) (u : M → V), F.IsJet K.1 u → HasCompactSupport u →
      c * ‖F.jetValue K‖ ≤ ‖L K‖) : L.ker = ⊥ := by
  have h1 (K : F.jets) : c * ‖F.jetValue K‖ ≤ ‖L K‖ :=
    jets_induction (P := fun K => c * ‖F.jetValue K‖ ≤ ‖L K‖)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun K u hu hK => h K u hK hu) K
  refine LinearMap.ker_eq_bot'.2 fun K hK => F.injective_jetValue ?_
  have h2 := h1 K
  rw [show L K = 0 from hK, norm_zero] at h2
  rw [map_zero, ← norm_le_zero_iff]
  exact nonpos_of_mul_nonpos_right h2 hc

/-- **Operators of Dirac type which are bounded below**, like their formal adjoints, are
invertible. -/
theorem isInvertible_diracOperator (hF : (F.diracOperator γ B).IsFredholm ∧
      (F.diracOperator γ B).toLinearMap.index =
        (finrank ℝ (F.diracOperator γ B).ker : ℤ) - finrank ℝ (F'.formalAdjoint γ B).ker)
    (hc : 0 < c) (h : ∀ (K : F.jets) (u : M → V), F.IsJet K.1 u → HasCompactSupport u →
      c * ‖F.jetValue K‖ ≤ ‖F.diracOperator γ B K‖)
    (h' : ∀ (K : F'.jets) (u : M → W), F'.IsJet K.1 u → HasCompactSupport u →
      c * ‖F'.jetValue K‖ ≤ ‖F'.formalAdjoint γ B K‖) : (F.diracOperator γ B).IsInvertible := by
  have h1 := ker_eq_bot_of_le hc h
  have h2 := hF.2
  rw [h1, ker_eq_bot_of_le hc h', finrank_bot, finrank_bot, sub_self] at h2
  have h3 : (F.diracOperator γ B).range = ⊤ := by
    have : Module.Finite ℝ (Lp W 2 T.volume ⧸ (F.diracOperator γ B).range) := hF.1.finite_coker
    rw [LinearMap.index_of_injective (LinearMap.ker_eq_bot.1 h1)] at h2
    exact Submodule.Quotient.subsingleton_iff.1
      ((finrank_eq_zero_iff_of_free ℝ _).1 (by exact_mod_cast neg_eq_zero.1 h2))
  exact ⟨.ofBijective _ h1 h3, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end FurtherProofs.Orbifold.MetricBundle

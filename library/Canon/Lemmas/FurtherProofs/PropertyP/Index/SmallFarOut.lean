/-
Operators of order zero which are small far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator

/-!
# Operators which are small far out

On a manifold with an exhaustion a bounded operator on square integrable functions may be small on
the functions with support far out.  Such an operator is compact on the functions of class `L²_1`.

## Main definitions

* `FurtherProofs.PropertyP.IsSmallFarOut τ C`: the operator `C` is small far out.

## Main results

* `FurtherProofs.PropertyP.IsSmallFarOut.isCompactOperator`: compactness.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory
open SeibergWitten (jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The bounded operator is small on functions with support far out. -/
def IsSmallFarOut (τ : M → ℝ) (C : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] Y) : Prop :=
  ∀ ε > 0, ∃ R, ∀ u : TwistedLp r V₀ 2 (frameVolume e),
    (∀ᵐ x ∂frameVolume e, τ x ≤ R → u.1 x = 0) → ‖C u‖ ≤ ε * ‖u‖

omit [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ V]
  [CompleteSpace Y] in
theorem IsSmallFarOut.add {B C : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] Y}
    (hB : IsSmallFarOut τ B) (hC : IsSmallFarOut τ C) : IsSmallFarOut τ (B + C) := fun ε hε => by
  obtain ⟨R, hR⟩ := hB (ε / 2) (half_pos hε)
  obtain ⟨R', hR'⟩ := hC (ε / 2) (half_pos hε)
  refine ⟨max R R', fun u hu => (norm_add_le (B u) (C u)).trans ((add_le_add
    (hR u (hu.mono fun x hx h => hx (h.trans (le_max_left _ _))))
    (hR' u (hu.mono fun x hx h => hx (h.trans (le_max_right _ _))))).trans_eq ?_)⟩
  rw [← add_mul, add_halves]

/-- **Operators which are small far out** are compact on functions of class `L²_1`. -/
theorem IsSmallFarOut.isCompactOperator {C : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] Y}
    (hC : IsSmallFarOut τ C) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) :
    IsCompactOperator (C ∘L twistedValue r V₀ he) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set j := twistedValue r V₀ he
  obtain ⟨R, hR⟩ := hC (ε / (2 * (‖j‖ + 1))) (by positivity)
  have hθ := hτ.isBoundedCutoff_step R
  have hθ' := hτ.isBoundedCutoff_one_sub_step R
  set m : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
    twistedSmul hθ fun g x => by rw [hτG]
  set m' : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
    twistedSmul hθ' fun g x => by rw [hτG]
  refine ⟨C ∘L m ∘L j, ?_, ?_⟩
  · have h1 : IsCompactOperator (m ∘L j) := by
      obtain ⟨K, hK, hK'⟩ := (isCompactOperator_jetValue_jetSmul (V := V) hθ
        (hτ.hasCompactSupport_comp fun t => stepCutoff_eq_zero)).comp_clm
          (twistedJets r V₀ he).subtypeL
      refine ⟨_, (isClosed_twistedLp (r := r)
        V₀.closed_of_finiteDimensional).isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
      filter_upwards [hK'] with A hA
      have h0 : (m (j A)).1 = jetValue he V (jetSmul he hθ A.1) := (jetValue_jetSmul hθ A.1).symm
      exact (congrArg (· ∈ K) h0).mpr hA
    exact h1.clm_comp C
  · have h1 : ∀ u, u - m u = m' u := fun u => Subtype.ext (Lp.ext (by
      filter_upwards [Lp.coeFn_sub u.1 (m u).1, coeFn_lpSmul hθ u.1, coeFn_lpSmul hθ' u.1]
        with x h1 h2 h3
      refine h1.trans (Eq.trans ?_ h3.symm)
      have h4 : (m u).1 x = _ := h2
      rw [Pi.sub_apply, h4, sub_smul, one_smul]))
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_).trans_lt
      (half_lt_self hε)
    have h2 : (C ∘L j - C ∘L m ∘L j) A = C (m' (j A)) := by
      rw [← h1, map_sub]
      rfl
    rw [h2]
    refine (hR _ ?_).trans ?_
    · filter_upwards [coeFn_lpSmul hθ' (j A).1] with x h3 hx
      refine h3.trans ?_
      rw [stepCutoff_eq_one hx, sub_self, zero_smul]
    · have h3 : ‖m' (j A)‖ ≤ 1 * ‖j A‖ := norm_fieldMulL_apply_le _ _ (ae_of_all _ fun x _ => by
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
          (abs_le.2 ⟨?_, ?_⟩) <;> linarith [stepCutoff_nonneg R (τ x), stepCutoff_le_one R (τ x)])
      have h4 := j.le_opNorm A
      calc ε / (2 * (‖j‖ + 1)) * ‖m' (j A)‖ ≤ ε / (2 * (‖j‖ + 1)) * ((‖j‖ + 1) * ‖A‖) := by
            gcongr
            nlinarith [norm_nonneg A]
        _ = ε / 2 * ‖A‖ := by field_simp

end FurtherProofs.PropertyP

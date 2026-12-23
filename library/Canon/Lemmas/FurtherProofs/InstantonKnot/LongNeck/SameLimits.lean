/-
Solutions near a solution on a manifold with ends have the same limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.BoundedZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Matched

/-!
# Limits of solutions near a solution

On a manifold with cylindrical ends let the difference of two solutions be of class `L²_1`, and let
it satisfy the condition of gauge fixing.  Then it tends to zero on the ends.  So both solutions
have the same limits there.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.of_fixing_eq_zero`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {A : M → FormSpace}

/-- **Solutions near a solution** have the same limits. -/
theorem QuaternionBundle.Ends.IsAsymptotic.of_fixing_eq_zero
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : W.IsAsymptotic A B)
    (hA : P.problem.IsSolution ((), A)) {K : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsJet K.1 w)
    (hA' : P.problem.IsSolution ((), A + fun x => toForm (w x)))
    (hf : F.theory.fixing 1 A (fun x => toForm (w x)) = 0) :
    W.IsAsymptotic (A + fun x => toForm (w x)) B := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hw' := QuaternionBundle.isConnection_toForm (F := F) hw.isSmooth
  have heq {A : M → FormSpace} (hA : P.problem.IsSolution ((), A)) (x : M) :
      F.theory.equation 1 A x + P.toFun A x = 0 := by
    rw [← P.family_term ()]
    exact congrFun hA.equation_eq_zero x
  have h1 : Tendsto (fun x => toForm (w x)) (cocompact M) (𝓝 0) := by
    refine QuaternionBundle.tendsto_cocompact_of_equation (F := F) (P := P) (G := 1)
      W.isEndSystem (fun k => (W.toEnd k).isIdentification) isCompact_empty (fun _ _ => rfl)
      hA.isField ⟨P.bound, fun x => ?_⟩ hw' ⟨hw'.1.stronglyMeasurable.aestronglyMeasurable,
        (Problem.eLpNorm_toForm_le (F.imaginaryForms.isEmbedded hC) hw).2.trans_lt
          (by finiteness)⟩ fun x _ => ?_
    · have h2 : F.theory.equation 1 A x = -P.toFun A x :=
        eq_neg_of_add_eq_zero_left (heq hA x)
      rw [h2, norm_neg]
      exact NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hA.isField.1))
    · rw [hf, Pi.zero_apply, add_zero]
      exact heq hA' x
  obtain ⟨A₀, c, h0, h2⟩ := h
  refine ⟨A₀, c, h0, ?_, fun {ε} hε => ?_⟩
  · obtain ⟨K₀, u, c', hu, hu'⟩ := h2.exists_isJet
    refine ⟨K₀ + K, u + w, c', hu.add hw, fun x hx => ?_⟩
    rw [Pi.add_apply, hu' x hx, Pi.add_apply, map_add, add_assoc]
  · obtain ⟨c₁, h3⟩ := h2.exists_norm_le (half_pos hε)
    obtain ⟨L, hL, h4⟩ := mem_cocompact.1 (h1.norm.eventually_lt_const
      (norm_zero.trans_lt (half_pos hε)))
    obtain ⟨c₂, h5⟩ := (hL.image W.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨max c₁ (c₂ + 1), fun x hx => ?_⟩
    have h6 : x ∈ Lᶜ := fun h => by
      linarith [h5 (mem_image_of_mem _ h), (le_max_right c₁ (c₂ + 1)).trans hx]
    have h7 : A x + toForm (w x) - A₀ x = (A x - A₀ x) + toForm (w x) := by abel
    rw [Pi.add_apply, h7, ← add_halves ε]
    exact norm_add_le_of_le (h3 x ((le_max_left _ _).trans hx)) (le_of_lt (h4 h6))

end FurtherProofs.InstantonKnot

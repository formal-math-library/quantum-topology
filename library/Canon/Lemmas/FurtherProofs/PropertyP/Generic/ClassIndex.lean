/-
The index of the linearised equation in a class of connections.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Linearization

/-!
# The index in a class of connections

The linearised equations at two connections which are near each other differ by a limit of operators
of finite rank.  So one of them is Fredholm if and only if the other one is, and then they have the
same index.

## Main results

* `FurtherProofs.PropertyP.isFredholm_of_sub_mem_approximable`: the index and limits of operators
  of finite rank.
* `FurtherProofs.PropertyP.IsNear.sliceDeriv_sub_mem_approximable`: the linearised equations at
  connections which are near each other.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Limits of operators of finite rank** change neither the Fredholm property nor the index. -/
theorem isFredholm_of_sub_mem_approximable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S T : X →L[ℝ] Y}
    (hS : S.IsFredholm) (h : T - S ∈ approximable X Y) :
    T.IsFredholm ∧ T.toLinearMap.index = S.toLinearMap.index := by
  have h1 : IsCompactOperator (T - S) := by
    refine isClosed_setOfPred_isCompactOperator.closure_subset_iff.2 (fun K hK => ?_) h
    have h2 : FiniteDimensional ℝ K.range := mem_finiteRank_iff.1 hK
    exact (isCompactOperator_of_locallyCompactSpace_rng K.range.subtypeL).comp_clm K.rangeRestrict
  have h2 := FloerAnalysis.isFredholm_add_compact hS h1
  rwa [add_sub_cancel] at h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} {τ : M → ℝ}
  {P : Perturbation (I := I) e q}

/-- **The linearised equation in a class of connections** only changes by a limit of operators of
finite rank. -/
theorem IsNear.sliceDeriv_sub_mem_approximable (h : IsNear e A B) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {K : ℝ} (hK : ∀ i x, ‖B i x‖ ≤ K)
    (ht : IsTwist e q) (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hm' : MemLp (deformationPotential he B) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hP : P.HasCompactDomain) :
    sliceDeriv P ht hA hm hC hd 0 - deformationOperator ht hB hm' ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  obtain ⟨K', hK'⟩ := h.exists_norm_le
  have hβ := hA.sub hB
  have hβc : Continuous (toForm (A - B)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hβ i).1.continuous)
  refine (Submodule.isClosed_topologicalClosure _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ linearBound P C * (δ : ℝ) < ε := by
    have hL : 0 < (linearBound P C : ℝ) + 1 := by positivity
    refine ⟨⟨ε / (linearBound P C + 1), by positivity⟩, div_pos hε hL, ?_⟩
    show (linearBound P C : ℝ) * (ε / (linearBound P C + 1)) < ε
    rw [mul_div_assoc', div_lt_iff₀ hL]
    nlinarith
  obtain ⟨r, hr⟩ := ((tendsto_eLpNorm_indicator_le hτ.contMDiff.continuous.measurable (by norm_num)
    (by norm_num) h.memLp_four).eventually (gt_mem_nhds (ENNReal.coe_pos.2 hδ))).exists
  set φ : M → ℝ := fun x => stepCutoff r (τ x)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := (contDiff_stepCutoff r).comp_contMDiff hτ.contMDiff
  set B' : Fin 4 → M → ℍ[ℝ] := truncate τ r B A
  have hB' : IsConnection I q B' := hB.add (hβ.fun_smul hφ fun g x => by simp only [hτG])
  have h1 : ∀ x, deformationPotential he B' x =
      deformationPotential he B x + formBracket (φ x • toForm (A - B) x) := fun x => by
    rw [deformationPotential_eq he B', deformationPotential_eq he B, add_assoc, ← map_add]
    rfl
  have hκ : Continuous fun x => formBracket (φ x • toForm (A - B) x) :=
    formBracket.continuous.comp (hφ.continuous.smul hβc)
  have hm'' : MemLp (deformationPotential he B') ∞ (frameVolume e) := by
    refine memLp_top_deformationPotential (fun i => (hB' i).1.continuous) hN (K := K + K')
      fun i x => (norm_add_le _ _).trans (add_le_add (hK i x) ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_stepCutoff_le_one r _)).trans
      ((PiLp.norm_apply_le (toForm (A - B) x) i).trans (hK' x))
  have h2 : deformationOperator ht hB' hm'' - deformationOperator ht hB hm' ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
    refine mem_approximable_of_hasCompactSupport hκ (.intro (hτ.isCompact_le (r + 1))
      fun x hx => ?_) fun J => ?_
    · have h3 : φ x = 0 := stepCutoff_eq_zero (not_le.1 hx).le
      rw [h3, zero_smul, map_zero]
    · filter_upwards [coeFn_deformationOperator ht hB' hm'' J,
        coeFn_deformationOperator ht hB hm' J,
        Lp.coeFn_sub (deformationOperator ht hB' hm'' J).1 (deformationOperator ht hB hm' J).1]
        with x h3 h4 h5
      refine h5.trans ?_
      rw [Pi.sub_apply, h3, h4, h1, add_apply]
      abel
  refine ⟨sliceDeriv P ht hB' hm'' hC hd 0 - deformationOperator ht hB hm', ?_, ?_⟩
  · have h3 : sliceDeriv P ht hB' hm'' hC hd 0 - deformationOperator ht hB hm' =
        deformationOperator ht hB' hm'' - deformationOperator ht hB hm' +
          perturbationDeriv P hB' hC ht hd 0 := by
      have h4 : (bracketMap hC ht).flip 0 = 0 := map_zero _
      rw [sliceDeriv, map_zero, h4, add_zero, smul_zero, add_zero]
      abel
    rw [h3]
    exact add_mem h2 (perturbationDeriv_mem_approximable hB' ht hC hd hP 0)
  · rw [dist_sub_right, dist_comm, dist_eq_norm]
    exact (norm_sliceDeriv_sub_le_of_near ht hA hB' hm hm'' hC hd ((eLpNorm_mono
      (norm_toForm_truncate_sub_le B A r)).trans hr.le)).trans_lt hδε

end FurtherProofs.PropertyP

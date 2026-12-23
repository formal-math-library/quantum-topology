/-
Limits and gaps of connections on isometric four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate

/-!
# Limits on an end and isometries

Isometries preserve the bounds of functions by their covariant derivatives, and the limits of
connections on an end.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.hasGap_pushForm`
* `FurtherProofs.PropertyP.IsIsometry.hasEndLimit_pushForm`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {φ : M ≃ₘ^∞⟮I, I⟯ N} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0}
  (h : IsIsometry G he e' f φ)

include h

private theorem map_frameVolume : Measure.map φ.toHomeomorph (frameVolume e) = frameVolume f := by
  rw [← h.frameVolume_eq]
  exact (measurePreserving_of_diffeomorph h.mfderiv_eq).map_eq

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [FiniteDimensional ℝ E] in
private theorem norm_toForm_pushForm (A : Fin 4 → M → ℍ[ℝ]) (x : M) :
    ‖toForm (pushForm he e' φ A) (φ x)‖ = ‖toForm A x‖ := by
  rw [toForm_pushForm, norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1]

/-- **Gaps** are the same for the image of a connection. -/
theorem hasGap_pushForm (hC : HasGap (I := I) e q A C) :
    HasGap (I := I) f q (pushForm he e' φ A) C := fun ψ hψ => by
  have h1 : IsTwistedTest I q fun x => ψ (φ x) :=
    ⟨hψ.contMDiff.comp φ.contMDiff, hψ.hasCompactSupport.comp_homeomorph φ.toHomeomorph,
      fun x => hψ.re_eq_zero _, fun g x => by rw [h.map_smul]; exact hψ.isTwisted g _⟩
  have h3 : ∀ x, covForm f (pushForm he e' φ A) ψ (φ x) =
      formTurn (frameMatrix he e' x) (covForm e A (fun x => ψ (φ x)) x) := fun x => by
    rw [← covForm_formIn]
    ext i : 1
    rw [covForm_apply, covForm_apply, pushForm_apply]
    exact congrArg (· + _) (h.isFrameIdentification.frameDeriv_comp (x := x) (mem_univ x) i
      (hψ.contMDiff.mdifferentiableAt (by simp))).symm
  rw [← h.map_frameVolume, φ.toHomeomorph.measurableEmbedding.eLpNorm_map_measure,
    φ.toHomeomorph.measurableEmbedding.eLpNorm_map_measure]
  refine (hC _ h1).trans_eq (congrArg _ (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)))
  exact ((congrArg norm (h3 x)).trans (norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1
    (h.mem x)).1 _)).symm

/-- **Limits on an end** are carried to limits on the image of the end, or a part of it. -/
theorem hasEndLimit_pushForm (ht : IsTwist e q) (ht' : IsTwist e' q)
    (he' : IsLocalFrameOn I E ∞ e' univ) {hf : IsLocalFrameOn I E ∞ f univ}
    {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}
    (hP : IsPushedTerm he e' φ P P') {s : M → ℝ} {s' : N → ℝ} (hs' : Continuous s')
    (hs : ∀ x, s' (φ x) ≤ s x) {X : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hX : HasEndLimit he P s A X) :
    HasEndLimit hf P' s' (pushForm he e' φ A) (pushForm he e' φ X) where
  isConnection := h.isConnection_pushForm ht ht' he' hX.isConnection
  selfDualCurvature_add i y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    rw [h.selfDualCurvature_pushForm he' fun i => (hX.isConnection i).1,
      hP.toFun_eq i x hX.isConnection, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => by
      rw [← smul_add, hX.selfDualCurvature_add k x (hy.trans_le (hs x)), smul_zero]
  memLp := by
    have h1 := (h.isConnection_pushForm (he := he) ht ht' he' hA).continuous_toForm_sub
      (h.isConnection_pushForm (he := he) ht ht' he' hX.isConnection)
    rw [← h.map_frameVolume, φ.toHomeomorph.measurableEmbedding.memLp_map_measure_iff]
    refine hX.memLp.of_le ((h1.aestronglyMeasurable.indicator (isOpen_lt continuous_const
      hs').measurableSet).comp_measurable φ.toHomeomorph.measurable) (.of_forall fun x => ?_)
    by_cases hx : 0 < s' (φ x)
    · refine (congrArg norm ((indicator_of_mem (s := {y | 0 < s' y}) hx _).trans (by
        rw [← pushForm_sub]))).trans_le ((h.norm_toForm_pushForm _ x).trans_le ?_)
      rw [indicator_of_mem (s := {x | 0 < s x}) (hx.trans_le (hs x))]
    · exact (norm_eq_zero.2 (indicator_of_notMem (s := {y | 0 < s' y}) hx _)).trans_le
        (norm_nonneg _)
  exists_norm_le := by
    obtain ⟨m, hm⟩ := hX.exists_norm_le
    refine ⟨m, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    rw [← pushForm_sub, h.norm_toForm_pushForm]
    exact hm x (hy.trans_le (hs x))

end FurtherProofs.PropertyP.IsIsometry

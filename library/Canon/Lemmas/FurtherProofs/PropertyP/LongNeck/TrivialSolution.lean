/-
The trivial connection on a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ClassFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MatchedFamily

/-!
# The trivial connection

The trivial connection is a solution without perturbation and without insertions, with the limit
zero on the neck of a half.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.zero_mem_insertionsToward`
* `FurtherProofs.PropertyP.TwistedHalf.hasRegularLimit_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]}

/-- The trivial connection is trivial on the ends. -/
theorem hasTrivialEnds_zero (τ : M → ℝ) : HasTrivialEnds e q τ 0 := by
  have h1 : toForm (gaugeTransform e 1 0) = 0 := by
    rw [gaugeTransform_one]
    rfl
  exact ⟨1, 0, fun x _ => ⟨contMDiffAt_const, norm_one, fun g => by simp⟩, h1 ▸ MemLp.zero,
    0, fun x _ => h1 ▸ norm_zero.le⟩

/-- The trivial connection is a solution. -/
theorem isSolution_zero (he : IsLocalFrameOn I E ∞ e univ) :
    IsSolution he (0 : Perturbation e q) 0 where
  isConnection := isConnection_zero _
  selfDualCurvature_add i x := by
    rw [selfDualCurvature, selfDual, curvature_zero, curvature_zero, add_zero, zero_add]
    rfl
  integrable := by
    have h1 : energyDensity he 0 = 0 := by
      funext x
      simp [energyDensity, curvature_zero]
    rw [h1]
    exact integrable_zero _ _ _

end Manifold

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ ι : Type*} [IsEmpty ι] {ϑ : Type} [Fintype ϑ]
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ}

/-- **The trivial connection** is a solution without insertions. -/
theorem zero_mem_insertionsToward : (0, isEmptyElim) ∈ insertionsToward L.toPiece.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) hf A L.neck C 0 0 := by
  refine ⟨isSolution_zero _, ⟨0, fun i y => norm_zero.le⟩,
    fun ε hε => ⟨1, one_pos, fun t _ => ?_⟩, ?_, isEmptyElim, funext isEmptyElim⟩
  · have h1 : productForm A L.neck (0 : Fin 4 → L.toPiece → ℍ[ℝ]) = 0 := by
      funext i p
      simp [productForm]
    rw [h1]
    refine ⟨⟨1, one_mem _, fun i y => ?_⟩, fun y => ?_⟩
    · rw [gaugeTransform_one]
      simpa using hε.le
    · simp [energyDensity, curvature_zero, hε.le]
  · simp [charge, chargeDensity, curvature_zero]

/-- **The trivial connection** has the limit zero. -/
theorem hasRegularLimit_zero [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace N] [BorelSpace N] [Fintype ι]
    {S : SliceTerm hf pairTwist} {x : κ → Fin 3 → N → ℍ[ℝ]}
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) L.time L.neckTime L.endTime S x A
      L.neck)
    (h : IsRegularInsertion L.toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) C 0 isEmptyElim) :
    L.HasRegularLimit 0 C 0 0 0 isEmptyElim := by
  have h1 : toForm ((0 : Fin 4 → L.toPiece → ℍ[ℝ]) - 0) = 0 := by
    funext y
    ext i : 1
    simp [toForm]
  exact
  { isRegularToward :=
      { isSolution := isSolution_zero _
        exists_norm_le := ⟨0, fun i y => norm_zero.le⟩
        exists_hasGap := hL.exists_hasGap (isSolution_zero _)
        hasEndLimit :=
          { isConnection := isConnection_zero _
            selfDualCurvature_add := fun i y _ => (isSolution_zero _).selfDualCurvature_add i y
            memLp := by
              rw [h1, indicator_zero']
              exact MemLp.zero
            exists_norm_le := ⟨0, fun y _ => by rw [h1]; exact norm_zero.le⟩ }
        mem_domain := isEmptyElim
        value_eq_zero := funext isEmptyElim
        isRegular := h }
    hasExpLimit := ⟨1, one_pos, 0, fun x _ i => by simp⟩
    isConstantAt := fun t _ y => by simp [productForm] }

end TwistedHalf

end FurtherProofs.PropertyP

import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Manifold.Morse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Blending two functions near an end

Let `f` and `g` be non-negative, vanish on an end of a collar and be regular there.  After an
increasing change `φ` of the value `φ ∘ g` dominates `f` near the end, and then the blend
`(1 - b λ) φ ∘ g + b λ f` increases along the collar for a cutoff `λ` decreasing in the collar
coordinate and every `b` in the unit interval.  So it has no critical point in the support of `λ`.

## Main results

* `FurtherProofs.DInvariant.Manifold.halfLineRate_pos_of_bottom`: the rate of such a function is
  positive at the bottom. -/

open Set Filter Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
/-- A non-negative function that vanishes at the bottom has positive rate at a bottom point which
is not critical. -/
theorem halfLineRate_pos_of_bottom {φ : EuclideanHalfSpace 1 × N → ℝ}
    (hs : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ φ) (hnn : ∀ q, 0 ≤ φ q)
    (h0 : ∀ y, φ (halfLineMk 0, y) = 0) {y : N}
    (hc : ¬ IsCriticalPoint ((𝓡∂ 1).prod J) φ (halfLineMk 0, y)) :
    0 < halfLineRate (I := J) φ (halfLineMk 0, y) := by
  refine lt_of_le_of_ne ?_ fun e => hc ⟨hs.mdifferentiableAt (by simp), ?_⟩
  · have h := hasDerivWithinAt_halfLine hs (le_refl (0 : ℝ)) y
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
    refine ge_of_tendsto h (eventually_nhdsWithin_of_forall fun t ht => ?_)
    rw [slope_def_field, h0, sub_zero, sub_zero]
    exact div_nonneg (hnn _) (le_of_lt ht)
  · set q : EuclideanHalfSpace 1 × N := (halfLineMk 0, y) with hq
    set D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ :=
      mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) φ q with hD
    have hφd : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) φ q D :=
      (hs.mdifferentiableAt (by simp)).hasMFDerivAt
    have hι : HasMFDerivAt J ((𝓡∂ 1).prod J)
        (fun y' : N => ((halfLineMk 0, y') : EuclideanHalfSpace 1 × N)) y
        ((0 : F →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (ContinuousLinearMap.id ℝ F)) :=
      (hasMFDerivAt_const (halfLineMk 0) y).prodMk (hasMFDerivAt_id y)
    have hcomp := HasMFDerivAt.comp (g := φ) y hφd hι
    have hzero : (φ ∘ fun y' : N => ((halfLineMk 0, y') : EuclideanHalfSpace 1 × N)) =
        fun _ => (0 : ℝ) := funext h0
    rw [hzero] at hcomp
    have h2 := hcomp.mfderiv
    rw [mfderiv_const] at h2
    have htan : ∀ u : F, D (0, u) = 0 := fun u => (DFunLike.congr_fun h2.symm u :)
    have hnor : D (EuclideanSpace.single 0 1, 0) = 0 := e.symm
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : (v : EuclideanSpace ℝ (Fin 1) × F) =
        (v.1 0) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : F)) + (0, v.2) := by
      refine Prod.ext ?_ (by simp)
      ext i
      rw [Subsingleton.elim i 0]
      simp
    show D v = 0
    rw [hv, map_add, map_smul, hnor, htan]
    simp

end FurtherProofs.DInvariant.Manifold

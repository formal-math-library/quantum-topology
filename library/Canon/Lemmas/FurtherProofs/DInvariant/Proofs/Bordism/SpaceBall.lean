import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CGP.UnitBall.Ball
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.RadialCollar

/-!
# The 3-ball and the 3-ball with two balls removed

The closed unit ball of `ℝ³` and the closed ball of radius `4` minus two open unit balls are
bordisms of the three-dimensional theory, given by coordinates `(x, y, z)`.  This file reads
them in the Euclidean space `EuclideanSpace ℝ (Fin 3)`, the second one scaled by `1 / 4`, and
shows that the maps to Euclidean space are smooth domains: smoothness of a map into the
bordism is detected in the ambient space, in the interior by a smooth retraction and near each
boundary sphere by the radial collar.

## Main results

* `FurtherProofs.DInvariant.BordismB.exists_spaceBall`: a bordism from the empty surface to `S²`
  with an orientation-preserving smooth domain map onto the closed unit ball of `ℝ³`, the outgoing
  sphere being the unit sphere. -/

open Set Metric

open scoped Manifold ContDiff

open Knot (coords3)

noncomputable section

namespace FurtherProofs.DInvariant.Skein

/-- The square of the norm of the point of Euclidean 3-space with coordinates `p`. -/
theorem norm_sq_ofCoords3 (p : ℝ × ℝ × ℝ) :
    ‖ofCoords3 p‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  rw [Knot.norm_sq_eq_sum_three, ofCoords3_apply]
  rfl

/-- The point of Euclidean 3-space whose coordinates are those of `z` multiplied by `c`. -/
theorem ofCoords3_mul (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ofCoords3 (c * z 0, c * z 1, c * z 2) = c • z := by
  have h : ((c * z 0, c * z 1, c * z 2) : ℝ × ℝ × ℝ) = c • coords3 z := rfl
  rw [h, map_smul, ofCoords3_coords3]

end FurtherProofs.DInvariant.Skein

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant.Skein (ofCoords3 norm_sq_ofCoords3 ofCoords3_mul)

/-- The closed unit ball of Euclidean 3-space is a bordism from the empty surface to the
sphere: there are a bordism and an orientation-preserving smooth domain map from it onto the
closed unit ball which carries the outgoing sphere to the unit sphere by the inclusion. -/
theorem exists_spaceBall :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (2 + 1))),
      Manifold.IsSmoothDomain (𝓡∂ (2 + 1)) ι ∧
      W.orientation.Preserves (Manifold.Orientation.euclidean (2 + 1)) ι ∧
      Set.range ι = Metric.closedBall 0 1 ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
        ι (W.outCollar (Manifold.halfLineMk 0, z)) = z := by
  obtain ⟨W, ι, σ, ⟨hsm, hinj, hrange, hor⟩, hcol, hσι, hσsm, -⟩ :=
    CGP.UnitBall.exists_ballBordism
  have hle : ∀ w, (ι w).1 ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 ≤ 1 := fun w => by
    have h : ι w ∈ range ι := mem_range_self w
    rw [hrange] at h
    exact h
  have hinj' : Function.Injective fun w => ofCoords3 (ι w) := by
    intro w w' h
    apply hinj
    have h' := congrArg coords3 h
    simpa using h'
  refine ⟨W, fun w => ofCoords3 (ι w), ⟨hinj', ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (ofCoords3.contMDiff (n := ∞)).comp hsm
  · intro E _ _ H _ J X _ _ f x hf
    have hf' : ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ι ∘ f) x := by
      have h1 := (coords3.contMDiff (n := ∞)).contMDiffAt.comp x hf
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp
    by_cases hx : (ι (f x)).1 ^ 2 + (ι (f x)).2.1 ^ 2 + (ι (f x)).2.2 ^ 2 < 1
    · have hcont : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        fun_prop
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
        isOpen_lt hcont continuous_const
      have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ (ι (f x)) :=
        hσsm.contMDiffAt (hopen.mem_nhds hx)
      have h2 := hσ.comp x hf'
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp [hσι]
    · have heq : (ι (f x)).1 ^ 2 + (ι (f x)).2.1 ^ 2 + (ι (f x)).2.2 ^ 2 = 1 :=
        le_antisymm (hle _) (not_lt.mp hx)
      refine Manifold.contMDiffAt_of_radial_collar (c := W.outCollar)
        W.isLocalDiffeomorph_outCollar.contMDiff hinj' (a := 0) (R := 1) (s := -1)
        (ε := 1 / 8) one_pos (by norm_num) (by norm_num) ?_ ?_ J f x ?_ hf
      · intro u z hu
        refine (congrArg ofCoords3 (hcol u hu z)).trans ?_
        rw [ofCoords3_mul, zero_add]
        congr 1
        simp only [Manifold.halfLineCoord]
        ring
      · intro w
        have h1 : ‖ofCoords3 (ι w)‖ ≤ 1 := by
          have h2 := norm_sq_ofCoords3 (ι w)
          have h3 := hle w
          nlinarith [norm_nonneg (ofCoords3 (ι w))]
        rw [sub_zero]
        exact div_nonneg_of_nonpos (by linarith) (by norm_num)
      · have h1 : ‖ofCoords3 (ι (f x))‖ ^ 2 = 1 := by rw [norm_sq_ofCoords3, heq]
        rw [sub_zero]
        nlinarith [norm_nonneg (ofCoords3 (ι (f x)))]
  · intro w
    have h1 := RibbonGraphB.preserves_ofCoords3 (ι w)
    exact Manifold.Orientation.PreservesAt.comp h1 (hor w)
      ((ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  · ext v
    simp only [mem_range, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨w, rfl⟩
      have h2 := norm_sq_ofCoords3 (ι w)
      have h3 := hle w
      nlinarith [norm_nonneg (ofCoords3 (ι w))]
    · intro hv
      have h1 : coords3 v ∈ range ι := by
        rw [hrange]
        have h2 := norm_sq_ofCoords3 (coords3 v)
        rw [Skein.ofCoords3_coords3] at h2
        show (coords3 v).1 ^ 2 + (coords3 v).2.1 ^ 2 + (coords3 v).2.2 ^ 2 ≤ 1
        nlinarith [norm_nonneg v]
      obtain ⟨w, hw⟩ := h1
      exact ⟨w, by rw [hw, Skein.ofCoords3_coords3]⟩
  · intro z
    have h0 : (Manifold.halfLineMk 0).1 0 < 1 / 8 := by
      have : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) < 1 / 8
      rw [this]; norm_num
    have hz0 : (Manifold.halfLineMk 0).1 0 = 0 := by
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
      simp
    refine (congrArg ofCoords3 (hcol _ h0 z)).trans ?_
    rw [ofCoords3_mul, hz0, sub_zero, one_smul]

end FurtherProofs.DInvariant.BordismB

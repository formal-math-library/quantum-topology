/-
Vertical maps on a product sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Bridge.Proofs.Sutured.Product.Projection
import Canon.Lemmas.ContinuousLog.CircleLift
import Canon.Lemmas.Sutured.CollarLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Vertical maps on a product

The projection of a product sutured manifold to `R₊`, followed by the map that collapses the bands
about the sutures to them, is constant across the annuli and near their edges.  So a function of
the edge gives one of the whole manifold that is constant along the fibres.

## Main definitions

* `FurtherTheorems.ZeroSurgery.flattenPos`, `FurtherTheorems.ZeroSurgery.flatten`
* `FurtherTheorems.ZeroSurgery.vertical`
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.SuturedManifold Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-! ### The line -/

/-- A motion of the line that collapses `[-3, 3]` to zero and rests far out. -/
def flattenPos (t : ℝ) : ℝ :=
  t * (Real.smoothTransition ((t - 3) / 3) + Real.smoothTransition ((-t - 3) / 3))

/-- The motion of the line is smooth. -/
theorem contDiff_flattenPos : ContDiff ℝ ∞ flattenPos :=
  contDiff_id.mul ((Real.smoothTransition.contDiff.comp (by fun_prop)).add
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The motion collapses `[-3, 3]` to zero. -/
theorem flattenPos_of_le {t : ℝ} (h : |t| ≤ 3) : flattenPos t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [flattenPos, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, mul_zero]

/-- The motion rests outside `(-6, 6)`. -/
theorem flattenPos_of_ge {t : ℝ} (h : 6 ≤ |t|) : flattenPos t = t := by
  rcases le_abs.1 h with h | h
  · rw [flattenPos, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, mul_one]
  · rw [flattenPos, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), zero_add, mul_one]

/-- The motion is odd. -/
theorem flattenPos_neg (t : ℝ) : flattenPos (-t) = -flattenPos t := by
  simp only [flattenPos, neg_neg]
  ring

/-- The motion keeps the order of the line. -/
theorem monotone_flattenPos : Monotone flattenPos := by
  have h0 : MonotoneOn flattenPos (Ici 0) := fun s hs t ht hst => by
    have hs0 : (0 : ℝ) ≤ s := hs
    have ht0 : (0 : ℝ) ≤ t := ht
    simp only [flattenPos, Real.smoothTransition.zero_of_nonpos (show (-s - 3) / 3 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show (-t - 3) / 3 ≤ 0 by linarith), add_zero]
    exact mul_le_mul hst (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) ht0
  have h00 : flattenPos 0 = 0 := flattenPos_of_le (by norm_num)
  have hneg : MonotoneOn flattenPos (Iic 0) := fun s hs t ht hst => by
    have := h0 (show (0 : ℝ) ≤ -t from neg_nonneg.2 ht) (show (0 : ℝ) ≤ -s from neg_nonneg.2 hs)
      (neg_le_neg hst)
    rw [flattenPos_neg, flattenPos_neg] at this
    linarith
  exact hneg.Iic_union_Ici h0

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The boundary with the bands about the sutures collapsed to them. -/
def flatten (γ : SuturedManifold o) : (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M :=
  γ.collarLift flattenPos

/-- The projection of a product to its top, with the bands about the sutures collapsed. -/
def vertical (γ : SuturedManifold o) (E : M ≃ₜ γ.rPlus × HeightInterval) (q : M) :
    (𝓡∂ 3).boundary M :=
  flatten γ (γ.rPlusToBoundary (E q).1)

variable {γ : SuturedManifold o} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {o₀ : Manifold.Orientation (𝓡 3) X} {P : Piece X} {e : M → X}

/-- In the collars the sign has the sign of the coordinate. -/
theorem sign_collar_nonneg_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) (i : Fin γ.numAnnuli)
    (z : Circle) (t : ℝ) : 0 ≤ P.sign (e (γ.collarToBoundary i (z, t))) ↔ 0 ≤ t :=
  (hc.sign_collar_iff i z t).1

end FurtherTheorems.ZeroSurgery

end

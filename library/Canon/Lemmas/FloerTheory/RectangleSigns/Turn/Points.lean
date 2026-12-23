/-
The points of a rectangle under the turn, in strip coordinates.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Sections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass

/-!
# The turn at the points of a rectangle

In strip coordinates the automorphism that turns the rectangle of height `k` is `turnStrip k`, so a
turned rectangle read in the strip is the rectangle read at the turned points.

## Main results

* `FloerTheory.RectangleSigns.trianglePoint_turnStrip`: the turn of the points.
* `FloerTheory.RectangleSigns.stripForm_turnPair`: the turned rectangle at a point.
* `FloerTheory.RectangleSigns.turnedFamily_trianglePoint`: the turned family there.
-/

open Complex Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real Manifold

noncomputable section

namespace FloerTheory.RectangleSigns

variable {k : ℝ} {x : ℝ × ℝ}

/-- Points of the strip give points of the closed disc other than the two ends. -/
theorem trianglePoint_ne_ends (hx : x ∈ strip) :
    ‖trianglePoint x‖ ≤ 1 ∧ trianglePoint x ≠ -I ∧ trianglePoint x ≠ I := by
  have hre : ((x.1 : ℂ) + x.2 * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hx.1
  exact ⟨mem_closedBall_zero_iff.1 (StripDisc.stripMap_mem_closedBall hre),
    stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2), stripMap_ne_I hre⟩

/-- The exponential at the origin is the point of the half plane. -/
theorem halfPlanePoint_trianglePoint_cornerExp (hx : x ∈ strip) :
    halfPlanePoint (trianglePoint x) = cornerExp 0 (equivRealProdCLM.symm x) := by
  rw [trianglePoint, halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero (by simpa using hx.1.1)
    (by simpa using hx.1.2)), cornerExp, equivRealProdCLM_symm_apply]
  simp

/-- **The turn of the points.** -/
theorem trianglePoint_turnStrip (hk : 0 < k) (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    trianglePoint (holoMap (turnStrip k) x) = rectangleTurn k (trianglePoint x) := by
  have hxs := puncturedStrip_subset hx
  have hy := puncturedStrip_subset (mapsTo_turnStrip_puncturedStrip hk hx)
  obtain ⟨hn, h₁, h₂⟩ := trianglePoint_ne_ends hxs
  obtain ⟨g₁, g₂⟩ := halfPlanePoint_rectangleTurn k hn h₁ h₂
  refine eq_of_halfPlanePoint_eq (trianglePoint_ne_ends hy).2.1 g₁ ?_
  rw [g₂, halfPlanePoint_trianglePoint_cornerExp hy, halfPlanePoint_trianglePoint_cornerExp hxs,
    holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerExp_zero_turnStrip (cornerExp_ne_one_of_mem hx (by simp)), cornerExp_eq_mul k, mul_inv,
    ← ofReal_inv, ← Real.exp_neg, ← div_eq_mul_inv]

variable {X : Type*} [TopologicalSpace X]

/-- **The turned rectangle at a point** is the rectangle at the turned point. -/
theorem stripForm_turnPair {q : ℝ × C(closedBall (0 : ℂ) 1, X)} (hk : 0 < k)
    (hq : q.1 = dualHeight k) (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    stripForm (turnPair q).2 x = stripForm q.2 (holoMap (turnStrip k) x) := by
  have hn := mem_closedBall_zero_iff.2 (trianglePoint_ne_ends (puncturedStrip_subset hx)).1
  have hy := mem_closedBall_zero_iff.2
    (trianglePoint_ne_ends (puncturedStrip_subset (mapsTo_turnStrip_puncturedStrip hk hx))).1
  show diskExtension _ (trianglePoint x) = diskExtension _ (trianglePoint (holoMap (turnStrip k) x))
  rw [diskExtension, diskExtension, dif_pos hn, dif_pos hy]
  refine congrArg q.2 (Subtype.ext ?_)
  rw [coe_turnMap, hq, dualHeight_dualHeight hk]
  exact (trianglePoint_turnStrip hk hx).symm

/-- **The turned family at a point** is the family at the turned point. -/
theorem turnedFamily_trianglePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X]
    {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q} (hk : 0 < k)
    (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    turnedFamily J (k, trianglePoint x) =
      J (dualHeight k, trianglePoint (holoMap (turnStrip k) x)) := by
  rw [trianglePoint_turnStrip hk hx, turnedFamily]

end FloerTheory.RectangleSigns

end

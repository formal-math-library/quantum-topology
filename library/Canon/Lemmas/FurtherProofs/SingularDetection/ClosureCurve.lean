/-
A curve in the closure of a knot that crosses a torus and the surface once.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Straight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.OddCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMap
import Canon.Lemmas.FurtherProofs.SingularDetection.LinkLocus
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A curve in the closure of a knot

In the closure of a knot the points with first coordinates `1` and `-1` form a closed curve, which
crosses the surface once.

## Main results

* `FurtherProofs.InstantonKnot.isLinkLocus_closureCurve`: the curve is a closed one-manifold.
* `FurtherProofs.InstantonKnot.IsSeifertMap.isOddCurve_closureCurve`: it crosses the surface once.
-/

open scoped Manifold ContDiff
open Set Topology Metric Real Function

noncomputable section

namespace FarTopology.Excision

open GaugeAnalysis.KnotClosure GaugeAnalysis.TwistedLinkAtlas

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)

/-- The point with given coordinates, if it is not taken out. -/
theorem closurePoint_of_mem {p a b : Circle} (h : torusPoint p a b ∈ piece) :
    closurePoint T p a b = (gluing T).inr ⟨_, h⟩ :=
  congrArg _ (dif_pos h)

end FarTopology.Excision

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure InstantonFloer.Admissible FarTopology.Excision

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
  {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- The points of the torus with first coordinates `1` and `-1`. -/
private def crossingPoint (b : Circle) : piece :=
  ⟨torusPoint 1 (-1) b, mem_piece_of_re_nonpos (by simp)⟩

/-- They form a smooth curve. -/
private theorem contMDiff_crossingPoint : ContMDiff (𝓡 1) (𝓡 3) ∞ crossingPoint :=
  Manifold.contMDiff_opens_iff.2 fun _ =>
    contMDiffAt_torusPoint contMDiffAt_const contMDiffAt_const contMDiffAt_id

/-- The curve in the closure. -/
private def crossingCircle (T : Knot.Tube K) : C^∞⟮𝓡 1, Circle; 𝓡 3, Closed T⟯ :=
  ⟨fun b => (gluing T).inr (crossingPoint b),
    ((gluing T).contMDiff_inr (isSmooth_gluing T)).comp contMDiff_crossingPoint⟩

/-- The curve has no double points. -/
private theorem injective_crossingCircle (T : Knot.Tube K) : Injective (crossingCircle T) :=
  fun z z' h => by
    have h1 := congrArg (fun y : piece => torusCoord 2 y.1) ((gluing T).inr_injective h)
    simpa only [crossingPoint, torusCoord_two] using h1

/-- It is the curve of all points with these coordinates. -/
private theorem range_crossingCircle (T : Knot.Tube K) :
    range (crossingCircle T) = closureCurve T :=
  congrArg range (funext fun _ => (closurePoint_of_mem T _).symm)

/-- The curve is a closed one-manifold. -/
theorem isLinkLocus_closureCurve (T : Knot.Tube K) :
    InstantonFloer.IsLinkLocus ∅ (closureCurve T) := by
  refine isLinkLocus_of_isSmoothLink
    (exists_orientation T (Manifold.sphereOrientation 3)).choose ⟨1, fun _ => crossingCircle T,
      fun _ => Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
        (crossingCircle T).contMDiff (injective_crossingCircle T) fun z => ?_,
      fun i j h => absurd (Subsingleton.elim i j) h,
      (iUnion_const _).trans (range_crossingCircle T)⟩
  have h1 : Injective (mfderiv (𝓡 3) (𝓡 3) (gluing T).inr (crossingPoint z)) :=
    (((gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T)
      (crossingPoint z)).mfderivToContinuousLinearEquiv (by simp)).injective
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 1) (fun y : piece => torusCoord 2 y.1) (crossingPoint z) :=
    ((contMDiff_torusCoord 2).comp contMDiff_subtype_val).mdifferentiableAt (by simp)
  have h3 := contMDiff_crossingPoint.mdifferentiableAt (by simp) (x := z)
  have h4 := mfderiv_comp z h2 h3
  rw [show (fun y : piece => torusCoord 2 y.1) ∘ crossingPoint = id from
    funext fun b => torusCoord_two _ _ _, mfderiv_id] at h4
  have h5 : Injective (mfderiv (𝓡 1) (𝓡 3) crossingPoint z) := fun v w e =>
    (DFunLike.congr_fun h4 v).trans ((congrArg _ e).trans (DFunLike.congr_fun h4 w).symm)
  show Injective (mfderiv (𝓡 1) (𝓡 3) ((gluing T).inr ∘ crossingPoint) z)
  rw [mfderiv_comp z
    (((gluing T).contMDiff_inr (isSmooth_gluing T)).mdifferentiableAt (by simp)) h3]
  exact h1.comp h5

/-- Along the curve the dual of the surface is minus the last coordinate. -/
private theorem surfaceDual_crossingCircle (T : Knot.Tube K) (z : Circle) :
    surfaceDual T (crossingCircle T z) = -(z : ℂ) := by
  refine (glueFun_inr T (fun x hx => innerDual_toPiece T hx) (crossingPoint z)).trans ?_
  rw [innerDual, if_neg fun h => absurd h.1 (by simp [crossingPoint]), crossingPoint,
    torusCoord_two]

/-- The curve meets the surface in one point. -/
private theorem surfaceDual_crossingCircle_eq_one_iff (T : Knot.Tube K) (z : Circle) :
    surfaceDual T (crossingCircle T z) = 1 ↔ z = -1 := by
  rw [surfaceDual_crossingCircle, neg_eq_iff_eq_neg, ← Circle.coe_inj]
  simp

/-- The curve is transverse to the surface. -/
private theorem isTransverseCurve_closureCurve (T : Knot.Tube K) :
    IsTransverseCurve (𝓡 3) (surfaceDual T) (closureCurve T) := by
  refine ⟨1, fun _ => crossingCircle T, fun _ => ((crossingCircle T).contMDiff.continuous
    |>.isClosedEmbedding (injective_crossingCircle T)).isEmbedding,
      fun i j h => absurd (Subsingleton.elim i j) h,
      (range_crossingCircle T).symm.trans (iUnion_const _).symm, fun _ t => ⟨?_, fun h1 => ?_⟩⟩
  · exact mfderiv_inr_ne_zero T (k := 2) ((contMDiff_crossingPoint.comp
      contMDiff_circleExp).mdifferentiableAt (by simp)) fun s => torusCoord_two _ _ _
  · have ht : (Circle.exp t : ℂ).re = -1 := by
      rw [(surfaceDual_crossingCircle_eq_one_iff T _).1 h1]
      simp
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at ht
    refine angularForm_ne_zero_of_hasDerivAt_im
      (γ := fun s => crossingCircle T (Circle.exp s)) one_ne_zero
      (((crossingCircle T).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t)
      ((contMDiff_surfaceDual T).mdifferentiable (by simp) _) h1 ?_
    simp only [surfaceDual_crossingCircle, Complex.neg_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
    exact (hasDerivAt_sin t).neg.congr_deriv (by rw [ht, neg_neg])

/-- **The curve crosses the surface of the closure once.** -/
theorem IsSeifertMap.isOddCurve_closureCurve (h : IsSeifertMap T F δ θ) :
    IsOddCurve (seifertClosure h).closure (closureCurve T) := by
  refine ⟨isTransverseCurve_closureCurve T, ?_⟩
  have h1 : closureCurve T ∩ (seifertClosure h).closure.surface = {crossingCircle T (-1)} := by
    ext y
    rw [← range_crossingCircle]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩
      rw [(surfaceDual_crossingCircle_eq_one_iff T z).1
        (((seifertClosure h).closure.dual_eq_one _).2 hz)]
      rfl
    · rintro rfl
      exact ⟨mem_range_self _, ((seifertClosure h).closure.dual_eq_one _).1
        ((surfaceDual_crossingCircle_eq_one_iff T _).2 rfl)⟩
  exact (congrArg Odd (congrArg ncard h1)).mpr (by rw [ncard_singleton]; exact odd_one)

end FurtherProofs.InstantonKnot

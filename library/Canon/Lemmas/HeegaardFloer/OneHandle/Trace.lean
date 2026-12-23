/-
The cobordism of a one-handle on the three-sphere.
-/
import Canon.Bordism.Bend
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveTriple
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Belt
import Canon.Lemmas.Manifold.OrientedBoundarySum

/-!
# The cobordism of a one-handle on the three-sphere

A one-handle on the three-sphere, with its feet about the two points `x₃ = ± 1`, gives a cobordism
to `S² × S¹`: the product `S¹ × D³` without an open ball.

## Main results

* `FloerAnalysis.OneHandleTrace.exists_isTraceWith`: the cobordism, and the places of the points of
  the three-sphere off the feet.
-/

open scoped Manifold ContDiff
open Metric Set HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)
open Manifold (halfLineMk)

noncomputable section

namespace FloerAnalysis.OneHandleTrace

open StabilisationExample (baseSphere)
open SphereCircleWaves (sphereCircle)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The point `x` of the three-sphere, off the feet, is the point `y` of `S² × S¹`. -/
def IsPlace (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : Prop :=
  2 * x.1 3 ^ 2 ≤ 1 ∧ √(1 - x.1 3 ^ 2) • y.1.1 = -!₂[x.1 0, x.1 2, x.1 1] ∧
    (y.2 : ℂ) = -(√(1 - x.1 3 ^ 2) + x.1 3 * Complex.I) ^ 2

/-- The cobordism. -/
def traceBordism :
    BordismB baseSphere.toClosedOrientedManifold sphereCircle.toClosedOrientedManifold where
  carrier := Trace
  orientation := traceOrientation
  inCollar := inCollar
  outCollar := outCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_inCollar
  injective_inCollar := injective_inCollar
  preserves_inCollar := preserves_inCollar
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_outCollar
  injective_outCollar := injective_outCollar
  reverses_outCollar := reverses_outCollar
  disjoint_range := disjoint_range_collars
  boundary_eq := boundary_eq_collars

/-- The bottom of the incoming collar is the bottom of the cylinder. -/
theorem inEnd_eq_cyl (x : S3) : (traceBordism.inEnd x : Trace) = cyl (x, 0) := by
  refine Subtype.ext ((val_inCollar (halfLineMk 0, x)).trans ((val_cyl _).trans ?_).symm)
  congr 1
  have hr : radiusInv x.1 1 = 4 := by
    rw [radiusInv, radicand, sub_self, zero_mul, zero_add, mul_one,
      show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  show (√(radiusInv x.1 (1 - ((0 : unitInterval) : ℝ))))⁻¹ • x.1 = _
  rw [show (1 : ℝ) - ((0 : unitInterval) : ℝ) = 1 by simp, hr,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [UnknotTrace.inVec, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  norm_num [UnknotTrace.inRadius]

/-- The bottom of the outgoing collar is `S² × S¹` itself. -/
theorem val_outEnd (y : Space) :
    ((show Trace from traceBordism.outEnd y) : Ambient) = sidePoint y := by
  refine (val_outCollar (halfLineMk 0, y)).trans ?_
  simp only [outPoint, sidePoint, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  rw [show UnknotTrace.outRadius 0 = 1 by norm_num [UnknotTrace.outRadius], one_smul]

/-- The cobordism is the trace of the surgery along the feet. -/
theorem isTraceWith_feet : feet.IsTraceWith sphereCircle.orientation traceOrientation
    (Sum.elim traceBordism.inEnd traceBordism.outEnd) cyl handle := by
  have hb := (BordismB.isBoundary_outEnd traceBordism.bendIn).comp_sumSwap
  refine ⟨isClosedEmbedding_cyl, fun q hq => (contMDiffWithinAt_handle hq).continuousWithinAt,
    injOn_handle, range_cyl_union_image_handle,
    fun p => handle_eq_cyl p.1 (mem_closedBall_zero_iff.1 p.2.2),
    fun z q hq h => norm_eq_one_of_cyl_eq hq h,
    fun z hz => ⟨contMDiffAt_cyl (not_corner hz), injective_mfderiv_cyl (not_corner hz)⟩,
    fun q hq _ => ⟨contMDiffWithinAt_handle hq, injective_mfderivWithin_handle hq⟩,
    fun x => inEnd_eq_cyl x,
    traceBordism.contMDiff_inEnd.sumElim traceBordism.contMDiff_outEnd, ?_, by simp,
    surgeryMap, belt, isBeltSphere_belt,
    fun y hy => (contMDiffAt_surgeryMap hy).contMDiffWithinAt, injOn_surgeryMap,
    fun y hy => preservesAt_surgeryMap hy, image_surgeryMap.trans core_feet.symm,
    fun y hy hS => Subtype.ext ((val_outEnd y).trans (sidePoint_eq_cyl hy hS)),
    fun y hy p hp => Subtype.ext ((val_outEnd y).trans (sidePoint_eq_handle hy p hp))⟩
  · have e : (traceBordism.bendIn.outEnd ∘ Sum.swap : baseSphere.carrier ⊕ sphereCircle.carrier →
        Trace) = Sum.elim traceBordism.inEnd traceBordism.outEnd := funext fun x => by
      cases x <;> rfl
    exact Eq.mp (congrArg (fun f : baseSphere.carrier ⊕ sphereCircle.carrier → Trace =>
      Manifold.Orientation.IsBoundary (I := 𝓡 3) (J := 𝓡∂ 4)
        ((-baseSphere.orientation).sum sphereCircle.orientation) f traceOrientation) e) hb

/-- The points of the outgoing end at the top of the cylinder. -/
theorem outEnd_eq_cyl_iff (x : S3) (y : Space) :
    (traceBordism.outEnd y : Trace) = cyl (x, 1) ↔ IsPlace x y := by
  have hs := norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere, one_pow] at hs
  have hr : √(1 - x.1 3 ^ 2) = ‖(split x.1).2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (split x.1).2)]
    exact congrArg _ (sub_eq_iff_eq_add'.2 hs)
  have hc : cylVec (x, 1) = (√((1 + |balance x.1|) / 2))⁻¹ • x.1 := by
    show (√(radiusInv x.1 (1 - ((1 : unitInterval) : ℝ))))⁻¹ • x.1 = _
    rw [show (1 : ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp, radiusInv, radicand, sub_zero,
      one_mul, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
  have h1 : (traceBordism.outEnd y : Trace) = cyl (x, 1) ↔
      y.1.1 = (split (cylVec (x, 1))).2 ∧ (y.2 : ℂ) = circleVec 1 (split (cylVec (x, 1))).1 := by
    refine Subtype.ext_iff.trans ?_
    rw [val_outEnd, val_cyl]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ambient_ext ?_ ?_⟩
    · simpa using congrArg fib h
    · simpa [pos] using congrArg circ h
    · simpa [pos] using h.2
    · simpa using h.1
  have hb : |balance x.1| = |2 * x.1 3 ^ 2 - 1| := by
    congr 1
    rw [balance, show ‖(split x.1).2‖ ^ 2 = 1 - x.1 3 ^ 2 from (sub_eq_iff_eq_add'.2 hs).symm]
    show x.1 3 ^ 2 - _ = _
    ring
  have hw : x.1 3 ^ 2 + ‖(split x.1).2‖ ^ 2 = 1 := hs.symm
  rw [h1, hc, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, IsPlace, hr, hb]
  by_cases h : 2 * x.1 3 ^ 2 ≤ 1
  · have h0 : ‖(split x.1).2‖ ≠ 0 := fun h0 => by
      rw [h0] at hw
      linarith
    rw [abs_of_nonpos (by linarith), show (1 + -(2 * x.1 3 ^ 2 - 1)) / 2 = ‖(split x.1).2‖ ^ 2 by
      linarith, Real.sqrt_sq (norm_nonneg _), eq_inv_smul_iff₀ h0]
    have hz : circleVec 1 (‖(split x.1).2‖⁻¹ * (split x.1).1) =
        -(‖(split x.1).2‖ + x.1 3 * Complex.I) ^ 2 := by
      show circleVec 1 (‖(split x.1).2‖⁻¹ * x.1 3) = _
      have e : 1 + (‖(split x.1).2‖⁻¹ * x.1 3) ^ 2 = (‖(split x.1).2‖ ^ 2)⁻¹ := by
        field_simp
        linarith
      rw [circleVec, e]
      apply Complex.ext
      · simp [sq]
        field_simp
      · simp [sq]
        field_simp
        ring
    rw [hz]
    exact ⟨fun e => ⟨h, e.1, e.2⟩, fun e => e.2⟩
  · refine iff_of_false (fun e => ?_) fun e => h e.1
    have h2 := congrArg norm e.1
    rw [norm_eq_of_mem_sphere, norm_smul, abs_of_pos (by linarith), norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), show (1 + (2 * x.1 3 ^ 2 - 1)) / 2 = x.1 3 ^ 2 by
        ring, Real.sqrt_sq_eq_abs, eq_inv_mul_iff_mul_eq₀ (abs_ne_zero.2 fun h0 => h (by
          rw [h0]
          norm_num)), mul_one] at h2
    rw [← h2, sq_abs] at hw
    exact h (by linarith)

/-- **The cobordism of a one-handle on the three-sphere.** -/
theorem exists_isTraceWith :
    ∃ (S : Manifold.FramedSphere.Embedding baseSphere.orientation 0 3)
      (W : BordismB baseSphere.toClosedOrientedManifold sphereCircle.toClosedOrientedManifold)
      (c : baseSphere.carrier × unitInterval → W.carrier)
      (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → W.carrier),
      S.IsTraceWith sphereCircle.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h ∧
        ∀ x y, W.outEnd y = c (x, 1) ↔ IsPlace x y :=
  ⟨feet, traceBordism, cyl, handle, isTraceWith_feet, outEnd_eq_cyl_iff⟩

end FloerAnalysis.OneHandleTrace

end

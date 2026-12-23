/-
A smooth family that is the shift along a tube near its core and a straight push far from it.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.TubeCutoff

/-!
# Blending a straight push with the shift along a tube

For a tube `T` of a knot of `ℝ³`, a radius `a` and a smooth vector field `N`, the family
`Knot.Tube.ribbonPush T a N (x, s)` starts at `x`, is `x + s N x` off the tube of radius `a`
and is `T 0 (t, w + s)` at `x = T 0 (t, w)` with `‖w‖ ≤ a / 2`.

## Main results

* `Knot.Tube.shift_apply`, `Knot.Tube.ribbonPush_zero`,
  `Knot.Tube.ribbonPush_apply_of_norm_le`: values.
* `Knot.Tube.contDiff_ribbonPush`: smoothness.
* `Knot.Tube.fderiv_ribbonPush_apply`, `Knot.Tube.fderiv_ribbonPush_of_notMem`: the velocity at
  time `0`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot.Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The shift of the tube by real multiples of the unit of the disc coordinate; only its values
at the points of the tube matter. -/
def shift (T : Tube K) (z : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  T 0 (Function.invFun (T 0) z.1 + ((0 : ℝ), (z.2 : ℂ)))

/-- Two preimages of one point of the tube shift to one point. -/
theorem apply_add_eq (T : Tube K) {p q : ℝ × ℂ} (h : T 0 p = T 0 q) (b : ℂ) :
    T 0 (p + (0, b)) = T 0 (q + (0, b)) := by
  obtain ⟨-, h2, k, hk⟩ := T.apply_eq_iff.1 h
  refine T.apply_eq_iff.2 ⟨rfl, ?_, k, ?_⟩
  · exact congrArg (· + b) h2
  · simpa using hk

/-- The shift at a point of the tube. -/
theorem shift_apply (T : Tube K) (p : ℝ × ℂ) (s : ℝ) :
    T.shift (T 0 p, s) = T 0 (p + (0, (s : ℂ))) :=
  T.apply_add_eq (Function.invFun_eq ⟨p, rfl⟩) _

/-- The shift is smooth at the points of the tube. -/
theorem contDiffAt_shift (T : Tube K) (p : ℝ × ℂ) (s : ℝ) :
    ContDiffAt ℝ ∞ T.shift (T 0 p, s) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self 0) p) (T.mfderiv_self_bijective 0 p)
  have hg : ContDiffAt ℝ ∞ g (T 0 p) := contMDiffAt_iff_contDiffAt.1 hg2
  have h1 : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => g z.1 + ((0 : ℝ), (z.2 : ℂ))) (T 0 p, s) :=
    (hg.comp (T 0 p, s) contDiffAt_fst).add
      (contDiffAt_const.prodMk (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd))
  refine (((T.contDiff_apply 0).contDiffAt).comp (T 0 p, s) h1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hg3] with z hz
  obtain ⟨x, b⟩ := z
  show T.shift (x, b) = T 0 (g x + (0, (b : ℂ)))
  rw [← T.shift_apply (g x) b]
  exact congrArg (fun q => T.shift (q, b)) hz.symm

/-- The blend of the straight push along `N` with the shift of the tube, cut off at radius
`a`. -/
def ribbonPush (T : Tube K) (a : ℝ) (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  z.1 + ((1 - T.radialCutoff a z.1) * z.2) • N z.1 +
    T.radialCutoff a z.1 • (T.shift z - z.1)

/-- The family starts at the identity. -/
theorem ribbonPush_zero (T : Tube K) (a : ℝ)
    (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : T.ribbonPush a N (x, 0) = x := by
  by_cases hx : x ∈ range (T 0)
  · obtain ⟨p, rfl⟩ := hx
    simp [ribbonPush, T.shift_apply, Prod.mk_zero_zero]
  · simp [ribbonPush, T.radialCutoff_eq_zero fun h => hx (image_subset_range _ _ h)]

/-- Near the core the family is the shift. -/
theorem ribbonPush_apply_of_norm_le (T : Tube K) {a : ℝ} (ha : 0 < a)
    (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ a / 2)
    (s : ℝ) : T.ribbonPush a N (T 0 (t, w), s) = T 0 (t, w + s) := by
  simp [ribbonPush, T.radialCutoff_eq_one ha t hw, T.shift_apply]

/-- The family is smooth. -/
theorem contDiff_ribbonPush (T : Tube K) {a : ℝ} (ha : 0 < a)
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (T.ribbonPush a N) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x, s⟩
  have hχ : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => T.radialCutoff a z.1) (x, s) :=
    (T.contDiff_radialCutoff ha).contDiffAt.comp (x, s) contDiffAt_fst
  have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
      z.1 + ((1 - T.radialCutoff a z.1) * z.2) • N z.1) (x, s) :=
    contDiffAt_fst.add (((contDiffAt_const.sub hχ).mul contDiffAt_snd).smul
      (hN.contDiffAt.comp (x, s) contDiffAt_fst))
  by_cases hx : x ∈ range (T 0)
  · obtain ⟨p, rfl⟩ := hx
    exact h1.add (hχ.smul ((T.contDiffAt_shift p s).sub contDiffAt_fst))
  · refine h1.congr_of_eventuallyEq ?_
    have hC : IsClosed (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) a)) :=
      (T.isCompact_image_prod 0 (isCompact_closedBall _ _)).isClosed
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h))] with z hz
    simp [ribbonPush, T.radialCutoff_eq_zero hz]

/-- The partial derivative in the time at a point is the derivative along the time line. -/
theorem fderiv_apply_zero_one {H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {x v : EuclideanSpace ℝ (Fin 3)} (hH : DifferentiableAt ℝ H (x, 0))
    (hv : HasDerivAt (fun s => H (x, s)) v 0) : fderiv ℝ H (x, 0) (0, 1) = v :=
  (hH.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ)))).unique hv

/-- The velocity of the family at time `0` on the tube. -/
theorem fderiv_ribbonPush_apply (T : Tube K) {a : ℝ} (ha : 0 < a)
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hN : ContDiff ℝ ∞ N)
    (t : ℝ) (w : ℂ) :
    fderiv ℝ (T.ribbonPush a N) (T 0 (t, w), 0) (0, 1) =
      (1 - T.radialCutoff a (T 0 (t, w))) • N (T 0 (t, w)) +
        T.radialCutoff a (T 0 (t, w)) • fderiv ℝ (T 0) (t, w) (0, 1) := by
  set x := T 0 (t, w) with hx
  refine fderiv_apply_zero_one ((T.contDiff_ribbonPush ha hN).differentiable (by simp) _) ?_
  have hline : HasDerivAt (fun s : ℝ => ((t, w + s) : ℝ × ℂ)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w)
  have hT : HasDerivAt (fun s : ℝ => T 0 (t, w + s)) (fderiv ℝ (T 0) (t, w) (0, 1)) 0 := by
    have h : HasFDerivAt (T 0) (fderiv ℝ (T 0) (t, w)) (t, w + ((0 : ℝ) : ℂ)) := by
      simpa using ((T.contDiff_apply 0).differentiable (by simp) (t, w)).hasFDerivAt
    exact h.comp_hasDerivAt (f := fun s : ℝ => ((t, w + s) : ℝ × ℂ)) 0 hline
  have hfun : (fun s => T.ribbonPush a N (x, s)) = fun s : ℝ =>
      x + ((1 - T.radialCutoff a x) * s) • N x +
        T.radialCutoff a x • (T 0 (t, w + s) - x) := by
    funext s
    simp [ribbonPush, hx, T.shift_apply]
  rw [hfun]
  refine HasDerivAt.add ?_ ((hT.sub_const x).const_smul (T.radialCutoff a x))
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (1 - T.radialCutoff a x)).smul_const
    (N x)).const_add x

/-- The velocity of the family at time `0` off the tube. -/
theorem fderiv_ribbonPush_of_notMem (T : Tube K) {a : ℝ} (ha : 0 < a)
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hN : ContDiff ℝ ∞ N)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) a)) :
    fderiv ℝ (T.ribbonPush a N) (x, 0) (0, 1) = N x := by
  refine fderiv_apply_zero_one ((T.contDiff_ribbonPush ha hN).differentiable (by simp) _) ?_
  have hfun : (fun s => T.ribbonPush a N (x, s)) = fun s : ℝ => x + s • N x := by
    funext s
    simp [ribbonPush, T.radialCutoff_eq_zero hx]
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (N x)).const_add x

end Knot.Tube

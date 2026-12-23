/-
The handle of the cobordism of a one-handle on the three-sphere.
-/
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Cylinder

/-!
# The handle of the cobordism

The handle `D¹ × D³` is the part of the cobordism in `chart (-1)`.  It meets the cylinder in the
two balls over the ends of the interval, which lie at the top of the cylinder over the balls about
the two poles of the three-sphere.

## Main definitions

* `FloerAnalysis.OneHandleTrace.handle`: the handle.
* `FloerAnalysis.OneHandleTrace.footMap`: the balls about the poles, `(u, v) ↦ (u, v)` normalised.

## Main results

* `FloerAnalysis.OneHandleTrace.range_cyl_union_image_handle`: the two pieces cover the cobordism.
* `FloerAnalysis.OneHandleTrace.handle_eq_cyl`,
  `FloerAnalysis.OneHandleTrace.norm_eq_one_of_cyl_eq`: they meet in the two balls.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Schoenflies (sphereRetraction)

noncomputable section

namespace FloerAnalysis.OneHandleTrace

/-- The line. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The length of a point of the line. -/
theorem norm_line_sq (u : E1) : ‖u‖ ^ 2 = u 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

/-- The coordinates of the handle in `ℝ⁴`. -/
def handleVec : (E1 × E3) ≃L[ℝ] E4 :=
  (((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ E3)).trans split.symm

theorem handleVec_apply (q : E1 × E3) : handleVec q = split.symm (q.1 0, q.2) := rfl

@[simp] theorem split_handleVec (q : E1 × E3) : split (handleVec q) = (q.1 0, q.2) := by
  rw [handleVec_apply, split.apply_symm_apply]

/-- The domain of the handle. -/
abbrev handleBox : Set (E1 × E3) := closedBall 0 1 ×ˢ closedBall 0 1

/-- The points of the handle lie in the domain. -/
theorem chart_handleVec_mem {q : E1 × E3} (hq : q ∈ handleBox) :
    chart neg (handleVec q) ∈ domain := by
  have hu : q.1 0 ^ 2 ≤ 1 := by
    rw [← norm_line_sq]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hq.1)
  refine ⟨?_, by simpa using mem_closedBall_zero_iff.1 hq.2⟩
  have hz : 0 ≤ (circ (chart neg (handleVec q))).re := by
    simp only [circ_chart, split_handleVec, circleVec, neg]
    exact div_nonneg (by linarith) (by positivity)
  have hh := (re_mem (chart neg (handleVec q))).2
  have : 0 ≤ ‖fib (chart neg (handleVec q))‖ ^ 2 := sq_nonneg _
  unfold outerFun
  nlinarith

/-- The handle. -/
def handle (q : E1 × E3) : Trace := toTrace (chart neg (handleVec q))

/-- The handle in the ambient manifold. -/
theorem val_handle {q : E1 × E3} (hq : q ∈ handleBox) :
    (handle q : Ambient) = chart neg (handleVec q) :=
  val_toTrace (chart_handleVec_mem hq)

/-- The handle is injective. -/
theorem injOn_handle : InjOn handle handleBox := fun q hq q' hq' h =>
  handleVec.injective (injective_chart neg (by rw [← val_handle hq, h, val_handle hq']))

/-- The handle is smooth up to its boundary. -/
theorem contMDiffWithinAt_handle {q : E1 × E3} (hq : q ∈ handleBox) :
    ContMDiffWithinAt 𝓘(ℝ, E1 × E3) (𝓡∂ 4) ∞ handle handleBox q :=
  contMDiffWithinAt_toTrace (fun _ h => chart_handleVec_mem h) hq
    ((contMDiff_chart neg _).comp q handleVec.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt

/-- The handle is an immersion up to its boundary. -/
theorem injective_mfderivWithin_handle {q : E1 × E3} (hq : q ∈ handleBox) :
    Function.Injective (mfderivWithin 𝓘(ℝ, E1 × E3) (𝓡∂ 4) handle handleBox q) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E1 × E3) handleBox q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _))
        (by simp [interior_prod_eq, interior_closedBall]) q hq)
  have hh := (contMDiffWithinAt_handle hq).mdifferentiableWithinAt (by simp)
  have h1 : mfderivWithin 𝓘(ℝ, E1 × E3) (𝓡 4) (fun w => (handle w : Ambient)) handleBox q =
      (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (handle q)).comp
        (mfderivWithin 𝓘(ℝ, E1 × E3) (𝓡∂ 4) handle handleBox q) :=
    mfderiv_comp_mfderivWithin q ((contMDiff_val (handle q)).mdifferentiableAt (by simp)) hh hu
  have hL : MDifferentiableAt 𝓘(ℝ, E1 × E3) (𝓡 4) (⇑handleVec) q :=
    handleVec.differentiableAt.mdifferentiableAt
  have hcomp : MDifferentiableAt 𝓘(ℝ, E1 × E3) (𝓡 4) (chart neg ∘ handleVec) q :=
    ((contMDiff_chart neg _).mdifferentiableAt (by simp)).comp q hL
  have h2 : mfderivWithin 𝓘(ℝ, E1 × E3) (𝓡 4) (fun w => (handle w : Ambient)) handleBox q =
      mfderiv 𝓘(ℝ, E1 × E3) (𝓡 4) (chart neg ∘ handleVec) q := by
    rw [← mfderivWithin_eq_mfderiv hu hcomp]
    exact mfderivWithin_congr (fun w hw => val_handle hw) (val_handle hq)
  rw [h2, mfderiv_comp q ((contMDiff_chart neg _).mdifferentiableAt (by simp)) hL] at h1
  intro v v' hvv'
  have h3 : (mfderiv 𝓘(ℝ, E1 × E3) (𝓡 4) (⇑handleVec) q) v =
      (mfderiv 𝓘(ℝ, E1 × E3) (𝓡 4) (⇑handleVec) q) v' := by
    apply (bijective_mfderiv_chart neg (handleVec q)).1
    exact ((congrArg (fun L => L v) h1).trans (congrArg
      (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (handle q)) hvv')).trans
        (congrArg (fun L => L v') h1).symm
  rw [mfderiv_eq_fderiv, handleVec.fderiv] at h3
  exact handleVec.injective h3

/-- Every point of the boundary of `[-1, 1] × D³` is the point of the top of the cylinder over
its direction. -/
theorem cylVec_sphereRetraction {y : E4} (hy : ‖y‖ ^ 2 + |balance y| = 2) :
    cylVec (sphereRetraction 3 y, 1) = y := by
  have h0 : y ≠ 0 := fun h => by
    rw [h, balance, map_zero, Prod.fst_zero, Prod.snd_zero, norm_zero, norm_zero] at hy
    norm_num at hy
  have hp : 0 < ‖y‖ := norm_pos_iff.2 h0
  have hM : radiusInv (sphereRetraction 3 y).1 0 = (‖y‖ ^ 2)⁻¹ := by
    rw [radiusInv, radicand, sub_zero, one_mul, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
      Schoenflies.coe_sphereRetraction h0, balance_smul, abs_mul, abs_of_nonneg (sq_nonneg _),
      show |balance y| = 2 - ‖y‖ ^ 2 by linarith]
    field_simp
    ring
  show (√(radiusInv (sphereRetraction 3 y).1 (1 - ((1 : unitInterval) : ℝ))))⁻¹ •
    (sphereRetraction 3 y).1 = _
  rw [show (1 : ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp, hM, Real.sqrt_inv, Real.sqrt_sq hp.le,
    inv_inv, Schoenflies.coe_sphereRetraction h0, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- The balls about the poles of the three-sphere. -/
def footMap (q : sphere (0 : E1) 1 × E3) : S3 := sphereRetraction 3 (handleVec (q.1.1, q.2))

/-- The coordinate of a point of the zero-sphere has square one. -/
theorem sq_apply_zero (u : sphere (0 : E1) 1) : u.1 0 ^ 2 = 1 := by
  rw [← norm_line_sq, norm_eq_of_mem_sphere, one_pow]

/-- The length of a point over the zero-sphere. -/
theorem norm_handleVec_sq (u : sphere (0 : E1) 1) (v : E3) :
    ‖handleVec (u.1, v)‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [norm_sq_eq, split_handleVec, sq_apply_zero]

theorem handleVec_ne_zero (u : sphere (0 : E1) 1) (v : E3) : handleVec (u.1, v) ≠ 0 := fun h => by
  have h1 := norm_handleVec_sq u v
  rw [h, norm_zero] at h1
  nlinarith [sq_nonneg ‖v‖]

/-- The side of the handle is the top of the cylinder over the balls about the poles. -/
theorem handle_eq_cyl (u : sphere (0 : E1) 1) {v : E3} (hv : ‖v‖ ≤ 1) :
    handle (u.1, v) = cyl (footMap (u, v), 1) := by
  have hq : (u.1, v) ∈ handleBox := ⟨by simp, mem_closedBall_zero_iff.2 hv⟩
  have hv2 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hu := sq_apply_zero u
  have hu0 : u.1 0 ≠ 0 := fun h => by norm_num [h] at hu
  have hinv : (u.1 0)⁻¹ = u.1 0 := inv_eq_of_mul_eq_one_left (by rw [← sq, hu])
  apply Subtype.ext
  rw [val_handle hq, val_cyl, footMap, cylVec_sphereRetraction, handleVec_apply,
    ← chart_neg_inv hu0, hinv]
  rw [norm_handleVec_sq, balance, split_handleVec, hu, abs_of_nonneg (by linarith)]
  ring

/-- The cylinder meets the handle only in its side. -/
theorem norm_eq_one_of_cyl_eq {z : S3 × unitInterval} {q : E1 × E3} (hq : q ∈ handleBox)
    (h : cyl z = handle q) : ‖q.1‖ = 1 := by
  have hu : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.1
  have hh : (circ (chart pos (cylVec z))).re = (circ (chart neg (handleVec q))).re := by
    rw [← val_cyl, h, val_handle hq]
  simp only [circ_chart, circleVec, pos, neg, split_handleVec] at hh
  have ha := (bounds_cylVec z).2.1
  have h1 : -(1 * (1 - (split (cylVec z)).1 ^ 2)) / (1 + (split (cylVec z)).1 ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [hh, div_le_iff₀ (by positivity)] at h1
  have h2 := norm_line_sq q.1
  nlinarith [norm_nonneg q.1]

/-- The cylinder and the handle cover the cobordism. -/
theorem range_cyl_union_image_handle : range cyl ∪ handle '' handleBox = univ := by
  refine eq_univ_of_forall fun p => ?_
  have hb : ‖fib p.1‖ ≤ 1 := p.2.2
  have hA : ∀ σ : {σ : ℝ // σ ^ 2 = 1}, σ.1 * (circ p.1).re ≤ 0 →
      1 - σ.1 * (circ p.1).re ≠ 0 ∧ (split (chartInv σ p.1)).1 ^ 2 ≤ 1 := fun σ hσ => by
    have hne : 1 - σ.1 * (circ p.1).re ≠ 0 := by linarith
    have h := one_sub_mul_re σ (chartInv σ p.1)
    rw [chart_chartInv σ hne, eq_div_iff (by positivity)] at h
    exact ⟨hne, by nlinarith [sq_nonneg (split (chartInv σ p.1)).1]⟩
  have hB : ∀ σ, (split (chartInv σ p.1)).2 = fib p.1 := fun σ => by simp [chartInv]
  rcases le_or_gt (circ p.1).re 0 with hz | hz
  · left
    obtain ⟨hne, ha⟩ := hA pos (by simpa [pos] using hz)
    have hcy := chart_chartInv pos hne
    have hg : 0 ≤ outerFun (chart pos (chartInv pos p.1)) := hcy.symm ▸ p.2.1
    rw [outerFun_chart_pos] at hg
    have hS : 1 / 4 ≤ ‖chartInv pos p.1‖ ^ 2 := by
      have hc : 0 < 2 / (1 + (split (chartInv pos p.1)).1 ^ 2) := by positivity
      nlinarith
    obtain ⟨z, hzy⟩ := exists_cylVec_eq hS ha (by rw [hB]; exact pow_le_one₀ (norm_nonneg _) hb)
    exact ⟨z, Subtype.ext (by rw [val_cyl, hzy, hcy])⟩
  · right
    obtain ⟨hne, ha⟩ := hA neg (by simp only [neg]; linarith)
    set q := handleVec.symm (chartInv neg p.1) with hq
    have hqv : handleVec q = chartInv neg p.1 := handleVec.apply_symm_apply _
    have hs := split_handleVec q
    rw [hqv] at hs
    have hbox : q ∈ handleBox := by
      refine ⟨mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_),
        mem_closedBall_zero_iff.2 ?_⟩
      · rw [norm_line_sq]
        rwa [hs] at ha
      · rw [show q.2 = fib p.1 from (congrArg Prod.snd hs).symm.trans (hB neg)]
        exact hb
    exact ⟨q, hbox, Subtype.ext (by rw [val_handle hbox, hqv, chart_chartInv neg hne])⟩

end FloerAnalysis.OneHandleTrace

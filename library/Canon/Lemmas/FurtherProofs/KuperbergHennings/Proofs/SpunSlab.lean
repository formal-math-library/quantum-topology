/-
The slab about the page `0` of the closed 3-manifold of a disc with a cluster of holes.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlabChart
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunOrientation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The slab about a page

The disc with a cluster of `n` holes spins to a closed 3-manifold in `ℝ² × ℝ²`.  Over the cluster,
away from the holes, this manifold is the product of the page and a circle of radius `3 / 5`.  The
angle `0` belongs to the page `0`, so there the manifold is a slab about this page.

## Main definitions

* `FurtherProofs.KuperbergHennings.slabRegion n`: the part of the page.
* `FurtherProofs.KuperbergHennings.spunSlab n`: the chart of the slab.

## Main results

* `FurtherProofs.KuperbergHennings.isSlabChart_spunSlab`: it is a chart of a slab.
-/

open Set Filter Topology Manifold.SpunDomain
open scoped Manifold ContDiff
open FarFloer.Contact (spaceCoord)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The part of the plane about the slots `0, …, n - 1` and away from them over which the page with
`n` holes is a product. -/
def slabRegion (n : ℕ) : Set ℂ :=
  {q | ‖q - (n - 1) / 2‖ < 2 * (n + 1) ∧ ∀ k : Fin n, 7 / 4 < 400 * ‖q - k.val‖ ^ 2}

theorem isOpen_slabRegion (n : ℕ) : IsOpen (slabRegion n) := by
  simp only [slabRegion, ofPred_and, ofPred_forall]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop))

/-- The function of the page is constant over the region. -/
theorem discFun_of_mem_slabRegion {q : ℂ} (hq : q ∈ slabRegion n) :
    discFun n (shrink n q) = -(9 / 25) := by
  have h₁ := norm_expand_sub_middle (n := n) (shrink n q)
  rw [expand_shrink] at h₁
  rw [discFun, expand_shrink, Finset.sum_eq_zero fun k _ => holeBump_of_ge (hq.2 k).le,
    clusterCut_of_le]
  · ring
  · have := hq.1
    have h₀ : (0 : ℝ) ≤ n := by positivity
    nlinarith

/-- The coordinates of the points of the slab. -/
def slabVal (n : ℕ) (x : Space) : Ambient :=
  (toPlane (shrink n (spaceCoord x).1), !₂[√(9 / 25 - x 2 ^ 2), x 2])

theorem discFun_one (n : ℕ) : discFun n 1 = 0 := by
  rw [discFun_of_far] <;> norm_num

/-- **The slab about the page `0`**, with the height as third coordinate. -/
def spunSlab (n : ℕ) (x : Space) : (isDefining_discFun n).Carrier :=
  open Classical in
  if h : spinFun (fun p => discFun n (toPlane.symm p)) (slabVal n x) = 0 then
    (isDefining_discFun n).point _ h
  else (isDefining_discFun n).point (toPlane 1, 0) (by simp [spinFun, discFun_one])

theorem spinFun_slabVal {x : Space} (hx : x ∈ slabBox (slabRegion n) (1 / 2)) :
    spinFun (fun p => discFun n (toPlane.symm p)) (slabVal n x) = 0 := by
  have h := abs_lt.1 hx.2
  rw [spinFun, slabVal, toPlane.symm_apply_apply, discFun_of_mem_slabRegion hx.1,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [Real.sq_sqrt (by nlinarith)]
  ring

theorem val_spunSlab {x : Space} (hx : x ∈ slabBox (slabRegion n) (1 / 2)) :
    (isDefining_discFun n).val (spunSlab n x) = slabVal n x := by
  rw [spunSlab, dif_pos (spinFun_slabVal hx), IsDefining.val_point]

/-- The differential of the coordinates of the slab. -/
theorem hasFDerivAt_slabVal {x : Space} (hx : |x 2| < 1 / 2) :
    HasFDerivAt (slabVal n) ((((toPlane.toContinuousLinearEquiv : ℂ →L[ℝ] Plane).comp
      ((1 / (20 * (n + 1)) : ℝ) • ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight
        (!₂[-x 2 / √(9 / 25 - x 2 ^ 2), 1] : Plane))).comp
          (spaceCoord : Space →L[ℝ] ℂ × ℝ)) x := by
  have h := abs_lt.1 hx
  have h₀ : 9 / 25 - x 2 ^ 2 ≠ 0 := by nlinarith
  have h₂ : HasDerivAt (fun t : ℝ => (!₂[√(9 / 25 - t ^ 2), t] : Plane))
      !₂[-x 2 / √(9 / 25 - x 2 ^ 2), 1] (x 2) := by
    have h₁ : HasDerivAt (fun t : ℝ => ![√(9 / 25 - t ^ 2), t])
        ![-x 2 / √(9 / 25 - x 2 ^ 2), 1] (x 2) := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · refine (((hasDerivAt_pow 2 (x 2)).const_sub (9 / 25)).sqrt h₀).congr_deriv ?_
        change _ = -x 2 / √(9 / 25 - x 2 ^ 2)
        push_cast
        ring
      · exact hasDerivAt_id _
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![√(9 / 25 - x 2 ^ 2), x 2]).comp_hasDerivAt (x 2) h₁
  have h₃ : HasFDerivAt (shrink n) ((1 / (20 * (n + 1)) : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      (spaceCoord x).1 := by
    refine ((((hasFDerivAt_id (𝕜 := ℝ) (spaceCoord x).1).sub_const (((n : ℂ) - 1) / 2)).const_smul
      (1 / (20 * (n + 1)) : ℝ)).const_add (4 / 5)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => ?_)
    simp [shrink, div_eq_inv_mul]
  exact ((toPlane.toContinuousLinearEquiv.hasFDerivAt.comp _ (h₃.comp _ hasFDerivAt_fst)).prodMk
    (h₂.hasFDerivAt.comp (f := Prod.snd) (spaceCoord x) hasFDerivAt_snd)).comp x
      spaceCoord.hasFDerivAt

/-- Near a point of the slab the chart is given by its coordinates. -/
theorem eventually_val_spunSlab {x : Space} (hx : x ∈ slabBox (slabRegion n) (1 / 2)) :
    (fun y => (isDefining_discFun n).val (spunSlab n y)) =ᶠ[𝓝 x] slabVal n :=
  ((isOpen_slabBox (isOpen_slabRegion n) _).eventually_mem hx).mono fun _ => val_spunSlab

/-- The chart of the slab is smooth. -/
theorem contMDiffAt_spunSlab {x : Space} (hx : x ∈ slabBox (slabRegion n) (1 / 2)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (spunSlab n) x := by
  have h := abs_lt.1 hx.2
  refine (isDefining_discFun n).contMDiffAt_of_comp_val (ContDiffAt.contMDiffAt ?_)
  have h₁ : ContDiffAt ℝ ∞ (slabVal n) x := by
    refine (toPlane.contDiff.comp ((contDiff_shrink n).comp
      (contDiff_fst.comp spaceCoord.contDiff))).contDiffAt.prodMk
        (contDiffAt_euclidean.2 fun i => ?_)
    have h₂ : ContDiff ℝ ∞ fun x : Space => x 2 := contDiff_snd.comp spaceCoord.contDiff
    fin_cases i
    · exact (contDiffAt_const.sub (h₂.pow 2).contDiffAt).sqrt (by nlinarith)
    · exact h₂.contDiffAt
  exact h₁.congr_of_eventuallyEq (eventually_val_spunSlab hx)

/-- Over the region the gradient of the function of the page vanishes. -/
theorem normal_spunSlab {x : Space} (hx : x ∈ slabBox (slabRegion n) (1 / 2)) :
    (isDefining_discFun n).normal (spunSlab n x) = (0, (slabVal n x).2) := by
  have h : (fun p => discFun n (toPlane.symm p)) =ᶠ[𝓝 (slabVal n x).1] fun _ => -(9 / 25) := by
    have hc : Continuous fun p => expand n (toPlane.symm p) :=
      (contDiff_expand n).continuous.comp toPlane.symm.continuous
    refine (((isOpen_slabRegion n).preimage hc).eventually_mem ?_).mono fun p hp => ?_
    · simpa [slabVal] using hx.1
    · exact (congrArg _ (shrink_expand _)).symm.trans (discFun_of_mem_slabRegion hp)
  rw [IsDefining.normal, val_spunSlab hx, h.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]

/-- The chart of the slab preserves the orientation. -/
theorem preservesAt_spunSlab {x : Space} (hx : x ∈ slabBox (slabRegion n) (1 / 2)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (isDefining_discFun n).orientation
      (spunSlab n) x := by
  have h := abs_lt.1 hx.2
  have h₁ : 0 < √(9 / 25 - x 2 ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hf := (hasFDerivAt_slabVal (n := n) hx.2).congr_of_eventuallyEq (eventually_val_spunSlab hx)
  refine preservesAt_euclidean _ ((contMDiffAt_spunSlab hx).mdifferentiableAt (by simp))
    (w := ![(0, !₂[√(9 / 25 - x 2 ^ 2), x 2]), (!₂[1 / (20 * (n + 1)), 0], 0),
      (!₂[0, 1 / (20 * (n + 1))], 0), (0, !₂[-x 2 / √(9 / 25 - x 2 ^ 2), 1])])
    (normal_spunSlab hx).symm (fun i => ?_) ?_
  · have e (v : Space) : spaceCoord v = (⟨v 0, v 1⟩, v 2) := rfl
    rw [hf.fderiv]
    fin_cases i <;> refine Prod.ext ?_ ?_ <;> ext j <;> fin_cases j <;> simp [e]
  · have e : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
    convert (by positivity : 0 < (1 / (20 * (n + 1)) : ℝ) ^ 2 *
      (√(9 / 25 - x 2 ^ 2) + x 2 ^ 2 / √(9 / 25 - x 2 ^ 2))) using 1
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, e]
    ring

/-- **The slab about the page `0`**: the last coordinate of `ℝ² × ℝ²` is the height. -/
theorem isSlabChart_spunSlab (n : ℕ) : IsSlabChart (isDefining_discFun n).closedManifold
    (fun y => ((isDefining_discFun n).val y).2 1) (slabRegion n) (1 / 2) (spunSlab n) where
  isOpen := isOpen_slabRegion n
  apply_eq x hx := by
    rw [val_spunSlab hx]
    rfl
  injOn x hx y hy h := by
    have h₁ := congrArg (isDefining_discFun n).val h
    rw [val_spunSlab hx, val_spunSlab hy] at h₁
    have h₂ := congrArg (expand n) (toPlane.injective (congrArg Prod.fst h₁))
    rw [expand_shrink, expand_shrink] at h₂
    exact spaceCoord.injective (Prod.ext h₂ (congrArg (fun q : Ambient => q.2 1) h₁))
  isLocalDiffeomorphAt x hx := (preservesAt_spunSlab hx).isLocalDiffeomorphAt
    (BoundarylessManifold.isInteriorPoint' x)
    (((isOpen_slabBox (isOpen_slabRegion n) _).eventually_mem hx).mono fun _ =>
      contMDiffAt_spunSlab)
  preservesAt _ hx := preservesAt_spunSlab hx

end FurtherProofs.KuperbergHennings

/-
Cylinder functions over an open part of a bifold without singular points.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas

/-!
# Cylinder functions over open parts of a bifold

The solid tori of a cylinder function lie in the regular part of the bifold.  Over an open set which
contains them they give a cylinder function without singular points.  The discs are pushed into a
slightly larger one, so that all loops over the plane lie in the open set.

## Main definition

* `FurtherProofs.BifoldPart.datum`: the data over the open set.

## Main result

* `FurtherProofs.BifoldPart.exists_bump`: the loops over a larger disc lie in the open set.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb TopologicalSpace

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {O : Opens M}

/-- A function which is one on the unit disc and near it, such that the loops over its support lie
in the open set. -/
structure DiscBump (D : CylinderDatum A U w) (O : Opens M) extends
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) where
  one_lt : 1 < rIn
  loop_mem (k : Fin D.l) (t : ℝ) {y : EuclideanSpace ℝ (Fin 2)} : ‖y‖ < rOut → D.q k t y ∈ O

/-- **The loops over a larger disc** lie in an open set which contains the solid tori. -/
theorem exists_discBump (D : CylinderDatum A U w) (hD : ∀ k t y, ‖y‖ ≤ 1 → D.q k t y ∈ O) :
    Nonempty (DiscBump D O) := by
  have h1 : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ᶠ z in 𝓝 y,
      ∀ t ∈ Icc 0 (2 * Real.pi), ∀ k, D.q k t z ∈ O := fun y hy =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => eventually_all.2 fun k =>
      ((D.contMDiff_q k).continuous.comp continuous_swap).continuousAt.eventually
        (O.isOpen.mem_nhds (hD k t y (mem_closedBall_zero_iff.1 hy)))
  obtain ⟨δ, hδ, h2⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_thickening_subset_open isOpen_interior fun y hy => mem_interior_iff_mem_nhds.2 (h1 y hy)
  rw [thickening_closedBall hδ zero_le_one] at h2
  refine ⟨⟨⟨1 + δ / 2, 1 + δ, by positivity, by linarith⟩, by simpa using hδ, fun k t y hy => ?_⟩⟩
  obtain ⟨s, hs, h⟩ := (D.periodic_q k y).exists_mem_Ico₀ Real.two_pi_pos t
  rw [show D.q k t y = D.q k s y from h]
  exact interior_subset (h2 (mem_ball_zero_iff.2 (by rwa [add_comm]))) s (Ico_subset_Icc_self hs) k

namespace DiscBump

variable {D : CylinderDatum A U w} (χ : DiscBump D O)

/-- The plane pushed into the larger disc. -/
def push (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := χ.toContDiffBump y • y

theorem contDiff_push : ContDiff ℝ ∞ χ.push := χ.toContDiffBump.contDiff.smul contDiff_id

theorem push_eventuallyEq {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    χ.push =ᶠ[𝓝 y] id := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hy.trans_lt χ.one_lt))] with z hz
  rw [push, χ.toContDiffBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul, id]

theorem push_eq {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : χ.push y = y :=
  (χ.push_eventuallyEq hy).eq_of_nhds

theorem norm_push_lt (y : EuclideanSpace ℝ (Fin 2)) : ‖χ.push y‖ < χ.rOut := by
  rw [push, norm_smul, Real.norm_of_nonneg χ.toContDiffBump.nonneg]
  by_cases hy : ‖y‖ < χ.rOut
  · exact (mul_le_of_le_one_left (norm_nonneg y) χ.toContDiffBump.le_one).trans_lt hy
  · rw [χ.toContDiffBump.zero_of_le_dist (by simpa using hy), zero_mul]
    exact χ.rIn_pos.trans χ.rIn_lt_rOut

/-- The loops over the plane. -/
def loop (k : Fin D.l) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : O :=
  ⟨D.q k t (χ.push y), χ.loop_mem k t (χ.norm_push_lt y)⟩

theorem coe_loop (k : Fin D.l) (t : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    (χ.loop k t y : M) = D.q k t y :=
  congrArg (D.q k t) (χ.push_eq hy)

theorem contMDiff_loop (k : Fin D.l) : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => χ.loop k p.1 p.2 :=
  (ContMDiff.subtypeVal_comp_iff O _).1 ((D.contMDiff_q k).comp
    (contDiff_fst.prodMk (χ.contDiff_push.comp contDiff_snd)).contMDiff)

end DiscBump

/-- **The data of a cylinder function** over an open set without singular points. -/
def datum (hO : Disjoint (O : Set M) S) {D : CylinderDatum A U w} (χ : DiscBump D O) :
    CylinderDatum (atlas A O hO) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' w) where
  l := D.l
  q := χ.loop
  marked := D.marked
  h := D.h
  μ := D.μ
  contMDiff_q := χ.contMDiff_loop
  periodic_q k y t := Subtype.ext (D.periodic_q k (χ.push y) t)
  immersion_q k t y hy := by
    have h1 : (Subtype.val ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => χ.loop k p.1 p.2) =ᶠ[𝓝 (t, y)]
        fun p => D.q k p.1 p.2 := by
      filter_upwards [continuous_snd.continuousAt.eventually (χ.push_eventuallyEq hy)] with p hp
      exact congrArg (D.q k p.1) hp
    have h2 := D.immersion_q k t y hy
    rw [← h1.mfderiv_eq, mfderiv_comp (t, y)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((χ.contMDiff_loop k _).mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val] at h2
    exact h2
  regular_q _ _ _ _ := id
  marked_q k t y hk hy := by
    have h := D.marked_q k t y hk hy
    rw [← χ.coe_loop k t hy] at h
    exact h
  base_q k k' y hy := by
    refine Germ.coe_eq.2 ?_
    filter_upwards [Germ.coe_eq.1 (D.base_q k k' y hy), self_mem_nhdsWithin] with p hp hp'
    refine Subtype.ext ?_
    rw [χ.coe_loop k p.1 hp', χ.coe_loop k' p.1 hp']
    exact hp
  contDiff_h := D.contDiff_h
  invariant_h := D.invariant_h
  contDiff_μ := D.contDiff_μ
  nonneg_μ := D.nonneg_μ
  support_μ := D.support_μ
  integral_μ := D.integral_μ

end FurtherProofs.BifoldPart

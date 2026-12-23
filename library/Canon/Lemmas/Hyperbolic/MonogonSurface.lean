/-
The punctured monogon as a smooth surface with boundary, with one chart in the closed unit disc.
-/
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Lemmas.Surface.SpinStructureChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The punctured monogon as a surface

The punctured monogon is homeomorphic to the closed unit disc without its centre and without the
point `1` of its circle.  A point `(x, t)` of the fan is sent to `exp (2 π i (x + i h))`, where
`h` is the height `t - √(fract x * (1 - fract x))` of the point above the boundary of the fan.

## Main definitions

* `Hyperbolic.Pleated.discModel`: the closed unit disc as a model with corners in `ℂ`.
* `Hyperbolic.Pleated.monogonToDisc`: the open embedding of the punctured monogon in the disc;
  it makes the monogon a smooth surface with boundary with a global chart.
* `Hyperbolic.Pleated.monogonBaseVector`, `Hyperbolic.Pleated.monogonSpin`: a nonzero tangent
  vector over the base point and the spin structure of the chart.
-/

open Topology Surface Manifold Manifold.PuncturedTangentBundle Set
open scoped Real ContDiff

noncomputable section

namespace Hyperbolic

namespace Pleated

/-- The closed unit disc. -/
abbrev ClosedDisc : Type :=
  Metric.closedBall (0 : ℂ) 1

/-- The closed unit disc as a model with corners in the complex plane; the points outside the disc
are moved radially onto its circle. -/
def discModel : ModelWithCorners ℝ ℂ ClosedDisc where
  toFun := Subtype.val
  invFun z := ⟨((max 1 ‖z‖)⁻¹ : ℝ) • z, by
    have h1 : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1, mul_one]
    exact le_max_right _ _⟩
  source := univ
  target := Metric.closedBall 0 1
  map_source' z _ := z.2
  map_target' _ _ := mem_univ _
  left_inv' z _ := Subtype.ext (by
    have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    simp [max_eq_left h])
  right_inv' z hz := by
    have h : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    simp [max_eq_left h]
  source_eq := rfl
  convex_range' := by
    simp only [Subtype.range_coe]
    rw [dif_pos (inferInstance : IsRCLikeNormedField ℝ)]
    exact Convex.convex_isRCLikeNormedField (convex_closedBall (0 : ℂ) 1)
  nonempty_interior' := by
    rw [show range Subtype.val = Metric.closedBall (0 : ℂ) 1 from Subtype.range_coe]
    exact ⟨0, interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self one_pos)⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id

/-- The height of the boundary of the fan over the real number `x`. -/
def fanFloor (x : ℝ) : ℝ :=
  √(Int.fract x * (1 - Int.fract x))

/-- The boundary of the fan is a continuous curve. -/
theorem continuous_fanFloor : Continuous fanFloor := by
  have h : ContinuousOn (fun s : ℝ => √(s * (1 - s))) (Icc 0 1) := by fun_prop
  exact h.comp_fract'' (by norm_num)

/-- A point is in the fan when it is above the boundary curve and off the real axis. -/
theorem mem_fan_iff (x t : ℝ) : (x, t) ∈ fan ↔ 0 < t ∧ fanFloor x ≤ t := by
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have e : Int.fract x * (1 - Int.fract x) = (x - ⌊x⌋) * (⌊x⌋ + 1 - x) := by
    rw [Int.fract]; ring
  constructor
  · intro h
    refine ⟨h.1, Real.sqrt_le_iff.mpr ⟨h.1.le, ?_⟩⟩
    rw [e, sq]
    exact h.2 _
  · rintro ⟨ht, h⟩
    have h3 := (Real.sqrt_le_iff.mp h).2
    rw [e, sq] at h3
    exact mem_fan_of_mem_Icc ⌊x⌋ h1 h2.le ht h3

/-- The function `w ↦ exp (2 π i w)`. -/
def circleExp (w : ℂ) : ℂ :=
  Complex.exp (2 * π * Complex.I * w)

/-- The disc without the point `1`. -/
abbrev discWithoutOne : Set ℂ :=
  Metric.closedBall 0 1 \ {1}

/-- The function `w ↦ exp (2 π i w)` is open. -/
theorem isOpenMap_circleExp : IsOpenMap circleExp := by
  have h : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ h).isOpenMap

/-- The modulus of `exp (2 π i w)` is at most `1` exactly in the closed upper half-plane. -/
theorem circleExp_mem_closedBall_iff (w : ℂ) :
    circleExp w ∈ Metric.closedBall (0 : ℂ) 1 ↔ 0 ≤ w.im := by
  have e : (2 * π * Complex.I * w).re = -(2 * π * w.im) := by simp
  rw [mem_closedBall_zero_iff, circleExp, Complex.norm_exp, Real.exp_le_one_iff, e,
    neg_nonpos, mul_nonneg_iff_of_pos_left (by positivity)]

/-- Two numbers have the same `exp (2 π i w)` exactly when they differ by an integer. -/
theorem circleExp_eq_circleExp_iff (w w' : ℂ) :
    circleExp w = circleExp w' ↔ ∃ n : ℤ, w = w' + n := by
  have h : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [circleExp, circleExp, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun hn => mul_left_cancel₀ h ?_, ?_⟩
  · rw [hn]; ring
  · rintro rfl; ring

/-- The fan, straightened: the preimage of the disc without `1` under `w ↦ exp (2 π i w)`. -/
theorem mem_preimage_circleExp_iff (w : ℂ) :
    w ∈ circleExp ⁻¹' discWithoutOne ↔ 0 ≤ w.im ∧ ¬ ∃ n : ℤ, w = n := by
  have e : circleExp 0 = 1 := by simp [circleExp]
  rw [mem_preimage, discWithoutOne, Set.mem_sdiff, circleExp_mem_closedBall_iff,
    Set.mem_singleton_iff, ← e, circleExp_eq_circleExp_iff]
  simp

/-- The fan is homeomorphic to the closed upper half-plane without the integers. -/
def fanStraighten : fan ≃ₜ circleExp ⁻¹' discWithoutOne where
  toFun q := ⟨⟨q.1.1, q.1.2 - fanFloor q.1.1⟩, (mem_preimage_circleExp_iff _).mpr
    ⟨sub_nonneg.mpr ((mem_fan_iff _ _).mp q.2).2, by
      rintro ⟨n, hn⟩
      have hre : q.1.1 = n := by simpa using congrArg Complex.re hn
      have him : q.1.2 - fanFloor q.1.1 = 0 := by simpa using congrArg Complex.im hn
      have h0 : fanFloor q.1.1 = 0 := by simp [fanFloor, hre]
      have := q.2.1
      linarith⟩⟩
  invFun w := ⟨((w : ℂ).re, (w : ℂ).im + fanFloor (w : ℂ).re), by
    obtain ⟨h1, h2⟩ := (mem_preimage_circleExp_iff _).mp w.2
    have h3 : 0 ≤ fanFloor (w : ℂ).re := Real.sqrt_nonneg _
    refine (mem_fan_iff _ _).mpr ⟨?_, by linarith⟩
    by_contra hle
    have him : (w : ℂ).im = 0 := by linarith
    have h4 : fanFloor (w : ℂ).re = 0 := by linarith
    refine h2 ⟨⌊(w : ℂ).re⌋, Complex.ext ?_ (by simp [him])⟩
    have hf := Int.fract_lt_one (w : ℂ).re
    have hf0 := Int.fract_nonneg (w : ℂ).re
    have h5 : Int.fract (w : ℂ).re * (1 - Int.fract (w : ℂ).re) ≤ 0 := Real.sqrt_eq_zero'.mp h4
    have h6 : Int.fract (w : ℂ).re = 0 := by nlinarith
    have h7 := Int.self_sub_floor (w : ℂ).re
    simp only [Complex.intCast_re]
    linarith⟩
  left_inv q := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv w := Subtype.ext (Complex.ext rfl (add_sub_cancel_right _ _))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hf := continuous_fanFloor
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop) :
        Continuous fun q : fan => (q.1.1, q.1.2 - fanFloor q.1.1))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hf := continuous_fanFloor
    fun_prop

/-- The map of the fan into the disc. -/
def fanToDisc (q : fan) : ClosedDisc :=
  ⟨circleExp (fanStraighten q).1, (fanStraighten q).2.1⟩

/-- The map of the fan into the disc is continuous. -/
theorem continuous_fanToDisc : Continuous fanToDisc := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous circleExp := by
    unfold circleExp
    fun_prop
  exact h.comp (continuous_subtype_val.comp fanStraighten.continuous)

/-- The map of the fan into the disc is open. -/
theorem isOpenMap_fanToDisc : IsOpenMap fanToDisc := by
  have hemb : IsOpenEmbedding (Set.inclusion (sdiff_subset :
      discWithoutOne ⊆ Metric.closedBall (0 : ℂ) 1)) := by
    refine ⟨Topology.IsEmbedding.inclusion _, ?_⟩
    rw [Set.range_inclusion]
    have : {x : ClosedDisc | (x : ℂ) ∈ discWithoutOne} = {x : ClosedDisc | (x : ℂ) ≠ 1} := by
      ext x
      simp [discWithoutOne]
    rw [this]
    exact isOpen_ne_fun continuous_subtype_val continuous_const
  exact (hemb.isOpenMap.comp (isOpenMap_circleExp.restrictPreimage discWithoutOne)).comp
    fanStraighten.isOpenMap

/-- The real part of the straightening of a point of the fan. -/
theorem fanStraighten_re (q : fan) : (fanStraighten q : ℂ).re = q.1.1 :=
  rfl

/-- The imaginary part of the straightening of a point of the fan. -/
theorem fanStraighten_im (q : fan) : (fanStraighten q : ℂ).im = q.1.2 - fanFloor q.1.1 :=
  rfl

/-- Two points of the fan have the same image in the disc exactly when they lie over the same
point of the punctured monogon. -/
theorem fanToDisc_eq_iff (q₁ q₂ : fan) :
    fanToDisc q₁ = fanToDisc q₂ ↔ fanProj q₁ = fanProj q₂ := by
  rw [fanToDisc, fanToDisc, Subtype.mk.injEq, circleExp_eq_circleExp_iff, fanProj_eq_iff]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    have hre : q₁.1.1 = q₂.1.1 + n := (congrArg Complex.re h).trans
      ((Complex.add_re _ _).trans (congrArg (q₂.1.1 + ·) (Complex.intCast_re n)))
    have him : q₁.1.2 - fanFloor q₁.1.1 = q₂.1.2 - fanFloor q₂.1.1 :=
      (congrArg Complex.im h).trans ((Complex.add_im _ _).trans
        ((congrArg (_ + ·) (Complex.intCast_im n)).trans (add_zero _)))
    have e : fanFloor q₁.1.1 = fanFloor q₂.1.1 := by simp [fanFloor, hre]
    exact Subtype.ext (Prod.ext hre.symm (show q₂.1.2 = q₁.1.2 by linarith))
  · rintro rfl
    refine Complex.ext ?_ ?_
    · show q₂.1.1 + n = _
      rw [Complex.add_re, Complex.intCast_re]
      rfl
    · show q₂.1.2 - fanFloor (q₂.1.1 + n) = _
      rw [Complex.add_im, Complex.intCast_im, add_zero, fanFloor, Int.fract_add_intCast]
      rfl

/-- The map of the punctured monogon into the disc. -/
def monogonToDisc : C(IdealRealization monogonSide, ClosedDisc) :=
  IsQuotientMap.lift (f := fanProj) isQuotientMap_fanProjFun
    ⟨fanToDisc, continuous_fanToDisc⟩ fun q₁ q₂ h => (fanToDisc_eq_iff q₁ q₂).mpr h

/-- On a point of the fan the map of the monogon is the map of the fan. -/
theorem monogonToDisc_fanProj (q : fan) : monogonToDisc (fanProj q) = fanToDisc q :=
  congrFun (congrArg DFunLike.coe (IsQuotientMap.lift_comp (f := fanProj) isQuotientMap_fanProjFun
    ⟨fanToDisc, continuous_fanToDisc⟩ fun q₁ q₂ h => (fanToDisc_eq_iff q₁ q₂).mpr h)) q

/-- The punctured monogon is an open subspace of the disc. -/
theorem isOpenEmbedding_monogonToDisc : IsOpenEmbedding monogonToDisc := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap monogonToDisc.continuous ?_ ?_
  · intro a b h
    obtain ⟨q₁, rfl⟩ := isQuotientMap_fanProjFun.surjective a
    obtain ⟨q₂, rfl⟩ := isQuotientMap_fanProjFun.surjective b
    exact (fanToDisc_eq_iff q₁ q₂).mp
      ((monogonToDisc_fanProj q₁).symm.trans (h.trans (monogonToDisc_fanProj q₂)))
  · intro U hU
    have e : monogonToDisc '' U = fanToDisc '' (fanProj ⁻¹' U) := by
      rw [show fanToDisc = monogonToDisc ∘ fanProj from
          funext fun q => (monogonToDisc_fanProj q).symm, Set.image_comp,
        Set.image_preimage_eq (f := fanProj) U isQuotientMap_fanProjFun.surjective]
    rw [e]
    exact isOpenMap_fanToDisc _ (hU.preimage fanProj.continuous)

instance : Nonempty (IdealRealization monogonSide) :=
  ⟨fanProj fanBase⟩

/-- The punctured monogon has the chart `monogonToDisc`. -/
instance monogonChartedSpace : ChartedSpace ClosedDisc (IdealRealization monogonSide) :=
  isOpenEmbedding_monogonToDisc.singletonChartedSpace

/-- With its one chart the punctured monogon is a smooth surface with boundary. -/
instance (n : ℕ∞ω) : IsManifold discModel n (IdealRealization monogonSide) :=
  isOpenEmbedding_monogonToDisc.isManifold_singleton

/-- The chart of the punctured monogon is global. -/
instance : HasGlobalChart ClosedDisc (IdealRealization monogonSide) where
  chartAt_eq _ _ := rfl
  chartAt_source _ := rfl

instance : Fact (Module.finrank ℝ ℂ = 2) :=
  Complex.finrank_real_complex_fact

/-- A nonzero tangent vector over the base point of the punctured monogon. -/
def monogonBaseVector : PuncturedTangentBundle discModel (IdealRealization monogonSide) :=
  ⟨⟨fanProj fanBase, (1 : ℂ)⟩, one_ne_zero (α := ℂ)⟩

/-- The punctured monogon is connected: it is the image of a simply connected space. -/
instance connectedSpace_monogon : ConnectedSpace (IdealRealization monogonSide) :=
  have := simplyConnectedSpace_fan
  have : PathConnectedSpace (IdealRealization monogonSide) :=
    isQuotientMap_fanProjFun.surjective.pathConnectedSpace fanProj.continuous
  inferInstance

/-- The spin structure of the chart of the punctured monogon. -/
def monogonSpin : SpinStructureB discModel (IdealRealization monogonSide) monogonBaseVector where
  toMonoidHom := FundamentalGroup.windingSign
    (direction discModel (IdealRealization monogonSide)) monogonBaseVector
  map_fibreCircle _ _ _ _ hg := windingSign_direction_of_representsLoop_fibreCircle hg
  isOrientable := isOrientable_of_hasGlobalChart _ _

end Pleated

end Hyperbolic

end

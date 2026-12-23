/-
A planar surface with both kinds of boundary and residual fields of both kinds.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PlanarSurface
import Canon.Lemmas.FurtherNotions.BVBFV.KernelSign

/-!
# A surface with three boundary circles

The disc less two open discs, with the two inner circles in the `A`-representation and the outer one
in the `B`-representation.  A segment joins the inner circles, so there is a class of degree one
relative to them; the boundary derivative of the action does not vanish for some gauge fixing.

## Main results

* `FurtherNotions.BVBFV.MixedSurface.surface`: the polarised manifold.
* `FurtherNotions.BVBFV.MixedSurface.exists_derivation_ne_zero`
-/

open Module Manifold Set Filter BVBFV Lasagna.PlanarPants
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV.MixedSurface

open _root_.BVBFV.PlanarSurface

attribute [local instance] surfaceChartedSpace isManifold_surface edgeChartedSpace isManifold_edge

/-- The two inner circles of the boundary. -/
def innerCircles : Set Edge :=
  {y | ‖((y : Pants) : ℂ)‖ < 1 / 2}

/-- The points of the boundary as complex numbers. -/
theorem continuous_coe : Continuous fun y : Edge => ((y : Pants) : ℂ) :=
  continuous_subtype_val.comp continuous_subtype_val

/-- The set where a continuous function is less than a value which it avoids is open and closed. -/
theorem isClopen_lt_of_ne {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {a : ℝ}
    (h : ∀ x, f x ≠ a) : IsClopen {x | f x < a} := by
  refine ⟨?_, isOpen_lt hf continuous_const⟩
  have he : {x | f x < a} = {x | f x ≤ a} :=
    Set.ext fun x => show f x < a ↔ f x ≤ a from ⟨le_of_lt, fun hx => lt_of_le_of_ne hx (h x)⟩
  rw [he]
  exact isClosed_le hf continuous_const

/-- They are an open and closed part of the boundary. -/
theorem isClopen_innerCircles : IsClopen innerCircles := by
  refine isClopen_lt_of_ne continuous_coe.norm fun y hy => ?_
  rcases (mem_boundary_iff (y : Pants)).1 y.2 with h | h | h
  · norm_num [h] at hy
  · norm_num [h] at hy
  · have h1 := norm_sub_le (((y : Pants) : ℂ) + 3 / 8) (3 / 8)
    rw [add_sub_cancel_right, h, hy] at h1
    norm_num at h1

/-- The planar surface with its inner circles in the `A`-representation and its outer circle in the
`B`-representation. -/
def surface : PolarisedManifold 1 :=
  PlanarSurface.surface innerCircles isClopen_innerCircles

/-- The points of the surface on a segment between the inner circles. -/
def segment (t : Icc (-(5 / 16) : ℝ) (-(1 / 6))) : Pants :=
  ⟨(t : ℝ), mem_iff.2 (by
    obtain ⟨t, h1, h2⟩ := t
    have h3 : ((t : ℂ) + 3 / 8) = ((t + 3 / 8 : ℝ) : ℂ) := by push_cast; ring
    simp only [h3, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> linarith)⟩

/-- The end of the segment on the smaller circle. -/
def leftEnd : Edge :=
  ⟨segment ⟨-(5 / 16), by norm_num⟩, (mem_boundary_iff _).2 (Or.inr (Or.inr (by
    show ‖((-(5 / 16) : ℝ) : ℂ) + 3 / 8‖ = 1 / 16
    rw [show ((-(5 / 16) : ℝ) : ℂ) + 3 / 8 = ((1 / 16 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real]
    norm_num)))⟩

/-- The end of the segment on the other inner circle. -/
def rightEnd : Edge :=
  ⟨segment ⟨-(1 / 6), by norm_num⟩, (mem_boundary_iff _).2 (Or.inr (Or.inl (by
    show ‖((-(1 / 6) : ℝ) : ℂ)‖ = 1 / 6
    rw [Complex.norm_real]
    norm_num)))⟩

/-- It lies on an inner circle. -/
theorem leftEnd_mem : leftEnd ∈ innerCircles := by
  show ‖((-(5 / 16) : ℝ) : ℂ)‖ < 1 / 2
  rw [Complex.norm_real]
  norm_num

/-- The point `1` of the outer circle does not. -/
theorem point_notMem : point ∉ innerCircles := by
  show ¬ ‖(1 : ℂ)‖ < 1 / 2
  norm_num

/-- **There are residual fields of degree zero**: a closed one-form that vanishes along the inner
circles and is not the derivative of a function which vanishes there. -/
instance nontrivial_cohomologyA : Nontrivial (surface.cohomologyA 1) := by
  have hc : IsClopen {y : Edge | ‖((y : Pants) : ℂ) + 3 / 8‖ < 1 / 8} := by
    refine isClopen_lt_of_ne (continuous_coe.add continuous_const).norm fun y hy => ?_
    change ‖((y : Pants) : ℂ) + 3 / 8‖ = 1 / 8 at hy
    rcases (mem_boundary_iff (y : Pants)).1 y.2 with h | h | h
    · have h1 := norm_sub_le (((y : Pants) : ℂ) + 3 / 8) (3 / 8)
      rw [add_sub_cancel_right, h, hy] at h1
      norm_num at h1
    · have h1 := norm_sub_norm_le (3 / 8 : ℂ) (-((y : Pants) : ℂ))
      rw [sub_neg_eq_add, norm_neg, h, add_comm (3 / 8 : ℂ), hy] at h1
      norm_num at h1
    · norm_num [h] at hy
  have : PreconnectedSpace (Icc (-(5 / 16) : ℝ) (-(1 / 6))) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  refine nontrivial_cohomologyA_one (P := surface) hc (x := leftEnd) (y := rightEnd) ?_ ?_ ?_ ?_
    (isPreconnected_range (f := segment) ?_) (mem_range_self _) (mem_range_self _)
  · show ‖((-(5 / 16) : ℝ) : ℂ) + 3 / 8‖ < 1 / 8
    rw [show ((-(5 / 16) : ℝ) : ℂ) + 3 / 8 = ((1 / 16 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real]
    norm_num
  · show ¬ ‖((-(1 / 6) : ℝ) : ℂ) + 3 / 8‖ < 1 / 8
    rw [show ((-(1 / 6) : ℝ) : ℂ) + 3 / 8 = ((5 / 24 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real]
    norm_num
  · show ‖((-(5 / 16) : ℝ) : ℂ)‖ < 1 / 2
    rw [Complex.norm_real]
    norm_num
  · show ‖((-(1 / 6) : ℝ) : ℂ)‖ < 1 / 2
    rw [Complex.norm_real]
    norm_num
  · exact Continuous.subtype_mk (Complex.continuous_ofReal.comp continuous_subtype_val) _

/-- **Every point of the boundary has a function with non-zero derivative there.** -/
theorem exists_extDeriv_ne_zero (y : Edge) :
    ∃ γ : (y : Edge) → TangentSpace (𝓡 1) y [⋀^Fin 0]→L[ℝ] ℝ, IsSmoothForm (𝓡 1) γ ∧
      Manifold.extDeriv (𝓡 1) γ y ≠ 0 := by
  let w : TangentSpace (𝓡 1) y := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let v : ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun y : Edge => ((y : Pants) : ℂ)) y w
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun y : Edge => ((y : Pants) : ℂ)) y =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) y.1).comp
        (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : Edge → Pants) y) :=
    mfderiv_comp y ((contMDiff_val _).mdifferentiableAt (by simp))
      ((contMDiff_edge _).mdifferentiableAt (by simp))
  have hv : v ≠ 0 := by
    intro h
    simp only [v, hd] at h
    have h1 : mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : Edge → Pants) y w = 0 :=
      (bijective_mfderiv_val y.1).1 (h.trans (map_zero _).symm)
    have h2 : w = 0 := exists_orientation.choose_spec.2.2.2.1 y (h1.trans (map_zero _).symm)
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h2
    simp only [w, EuclideanSpace.single, PiLp.single_apply] at h3
    exact one_ne_zero (h3.trans rfl)
  let f : Edge → ℝ := fun y => innerSL ℝ v ((y : Pants) : ℂ)
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f := (innerSL ℝ v).contMDiff.comp contMDiff_plane
  refine ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0) (f y),
    (isSmoothForm_constOfIsEmpty_iff f).2 hf, fun h => hv ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)⟩
  refine Eq.trans ?_ (congrArg (fun a => a ![w]) h)
  rw [extDeriv_constOfIsEmpty_apply f y ((hf y).mdifferentiableAt (by simp)),
    show f = innerSL ℝ v ∘ fun y : Edge => ((y : Pants) : ℂ) from rfl,
    mfderiv_comp y (innerSL ℝ v).differentiableAt.mdifferentiableAt
      ((contMDiff_plane _).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

/-- **The boundary derivative of the action does not vanish** for some gauge fixing. -/
theorem exists_derivation_ne_zero :
    ∃ (G : GaugeFixing surface) (β : formsOn surface surface.bPart 0)
      (α : formsOn surface surface.aPart 0),
      derivation (boundaryDerivative surface) (effectiveAction G)
        [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] ≠ 0 := by
  obtain ⟨γ, hγ, hγ0⟩ := exists_extDeriv_ne_zero leftEnd
  obtain ⟨γ', hγ', hγ0'⟩ := exists_extDeriv_ne_zero point
  obtain ⟨θ, hθ⟩ := exists_formsOn_extDeriv_ne_zero (P := surface) surface.isClopen_aPart hγ
    leftEnd_mem hγ0
  obtain ⟨κ, hκ⟩ := exists_formsOn_extDeriv_ne_zero (P := surface) surface.isClopen_aPart.compl hγ'
    point_notMem hγ0'
  have : Nontrivial (surface.cohomologyA (0 + 1)) := nontrivial_cohomologyA
  exact exists_derivation_effectiveAction_ne_zero rfl θ hθ κ hκ

end FurtherNotions.BVBFV.MixedSurface

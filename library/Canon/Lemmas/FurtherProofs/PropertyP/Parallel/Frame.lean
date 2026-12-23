/-
Parallel frames of connections in coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion

/-!
# Parallel frames

A connection in coordinates is a one-form `α` on a vector space with values in the imaginary
quaternions.  Where it is flat along the slices `x + j s` it has a parallel frame: a function `g` to
the unit quaternions with `dg = -α g` in the directions of the slices.

## Main definitions

* `FurtherProofs.PropertyP.IsConnectionOn α W`: connections.
* `FurtherProofs.PropertyP.IsFrameAlong j α W g`: parallel frames.

## Main results

* `FurtherProofs.PropertyP.exists_isFrameAlong`: existence.
* `FurtherProofs.PropertyP.IsFrameAlong.eq_mul_of_isPreconnected`: two frames differ by a
  constant.
-/

open scoped ContDiff Quaternion Topology RealInnerProductSpace
open Set FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem formCurvature_add_left (α : F → F →L[ℝ] ℍ[ℝ]) (x v v' w : F) :
    formCurvature α x (v + v') w = formCurvature α x v w + formCurvature α x v' w := by
  simp only [formCurvature, map_add, add_apply, Ring.lie_def, add_mul, mul_add]
  abel

theorem formCurvature_smul_left (α : F → F →L[ℝ] ℍ[ℝ]) (x v w : F) (a : ℝ) :
    formCurvature α x (a • v) w = a • formCurvature α x v w := by
  simp only [formCurvature, map_smul, smul_apply, smul_add, smul_sub, Ring.lie_def,
    smul_mul_assoc, mul_smul_comm]

theorem formCurvature_swap (α : F → F →L[ℝ] ℍ[ℝ]) (x v w : F) :
    formCurvature α x w v = -formCurvature α x v w := by
  simp only [formCurvature, Ring.lie_def]
  abel

/-- There is no curvature along a line. -/
theorem formCurvature_smul_smul (α : F → F →L[ℝ] ℍ[ℝ]) (x v : F) (a b : ℝ) :
    formCurvature α x (a • v) (b • v) = 0 := by
  simp [formCurvature, smul_comm a b, Ring.lie_def]

/-- The form `α` is a smooth connection on `W`. -/
structure IsConnectionOn (α : F → F →L[ℝ] ℍ[ℝ]) (W : Set F) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ α W
  re (x v : F) : x ∈ W → (α x v).re = 0

/-- The function `g` is on `W` a smooth frame which is parallel along the slices. -/
structure IsFrameAlong (j : S →L[ℝ] F) (α : F → F →L[ℝ] ℍ[ℝ]) (W : Set F) (g : F → ℍ[ℝ]) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ g W
  norm_eq_one (x : F) : x ∈ W → ‖g x‖ = 1
  fderiv_eq (x : F) (s : S) : x ∈ W → fderiv ℝ g x (j s) = -(α x (j s) * g x)

variable {j : S →L[ℝ] F} {α : F → F →L[ℝ] ℍ[ℝ]} {W : Set F} {g g' : F → ℍ[ℝ]}

theorem IsFrameAlong.mono (h : IsFrameAlong j α W g) {V : Set F} (hV : V ⊆ W) :
    IsFrameAlong j α V g :=
  ⟨h.contDiffOn.mono hV, fun x hx => h.norm_eq_one x (hV hx), fun x s hx => h.fderiv_eq x s (hV hx)⟩

/-- The linear connection which belongs to `α`. -/
def leftConnection (j : S →L[ℝ] F) (α : F → F →L[ℝ] ℍ[ℝ]) (x : F) : S →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp ((α x).comp j)

theorem leftConnection_apply (x : F) (s : S) (y : ℍ[ℝ]) :
    leftConnection j α x s y = α x (j s) * y := rfl

theorem IsConnectionOn.contDiffOn_leftConnection (hα : IsConnectionOn α W) (j : S →L[ℝ] F) :
    ContDiffOn ℝ ∞ (leftConnection j α) W :=
  ((ContinuousLinearMap.compL ℝ S ℍ[ℝ] (ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (ContinuousLinearMap.mul ℝ ℍ[ℝ])).contDiff.comp
      ((ContinuousLinearMap.compL ℝ S F ℍ[ℝ]).flip j).contDiff).comp_contDiffOn hα.contDiffOn

/-- A connection without curvature along the slices is flat there. -/
theorem IsConnectionOn.isFlatAlong (hα : IsConnectionOn α W) (hW : IsOpen W)
    (h : ∀ x ∈ W, ∀ s s', formCurvature α x (j s) (j s') = 0) :
    IsFlatAlong j (leftConnection j α) W := by
  refine ⟨hα.contDiffOn_leftConnection j, fun x s s' v hx => ?_⟩
  have hd : DifferentiableAt ℝ α x :=
    (hα.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  let L : (F →L[ℝ] ℍ[ℝ]) →L[ℝ] S →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.compL ℝ S ℍ[ℝ] (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (ContinuousLinearMap.mul ℝ ℍ[ℝ])).comp
      ((ContinuousLinearMap.compL ℝ S F ℍ[ℝ]).flip j)
  have hf : ∀ u, fderiv ℝ (leftConnection j α) x u = L (fderiv ℝ α x u) := fun u => by
    have h1 : HasFDerivAt (leftConnection j α) (L.comp (fderiv ℝ α x)) x :=
      L.hasFDerivAt.comp x hd.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have h1 := congrArg (· * v) (h x hx s s')
  simp only [formCurvature, Ring.lie_def, zero_mul, add_mul, sub_mul] at h1
  rw [hf, hf]
  refine Eq.trans ?_ h1
  simp only [leftConnection_apply, mul_assoc]
  rfl

/-- Multiplication by an imaginary quaternion is skew. -/
theorem inner_mul_self_eq_zero {a : ℍ[ℝ]} (ha : a.re = 0) (q : ℍ[ℝ]) : ⟪a * q, q⟫ = 0 := by
  rw [Quaternion.inner_def, mul_assoc, Quaternion.self_mul_star]
  simp [ha]

theorem IsFrameAlong.isParallelAlong_mul_const (hg : IsFrameAlong j α W g) (hW : IsOpen W)
    (c : ℍ[ℝ]) : IsParallelAlong j (leftConnection j α) W fun x => g x * c := by
  refine ⟨hg.contDiffOn.mul contDiffOn_const, fun x s hx => ?_⟩
  have hd : DifferentiableAt ℝ g x :=
    (hg.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_mul_const' hd]
  simp [leftConnection_apply, hg.fderiv_eq x s hx, mul_assoc]

/-- **Two parallel frames** differ on a connected part of a slice by a constant on the right. -/
theorem IsFrameAlong.eq_mul_of_isPreconnected (hα : IsConnectionOn α W) (hW : IsOpen W)
    (hg : IsFrameAlong j α W g) (hg' : IsFrameAlong j α W g') {U : Set S} (hU : IsOpen U)
    (hc : IsPreconnected U) {x : F} (hUW : ∀ s ∈ U, x + j s ∈ W) {s₀ s : S} (hs₀ : s₀ ∈ U)
    (hs : s ∈ U) : g' (x + j s) = g (x + j s) * (star (g (x + j s₀)) * g' (x + j s₀)) := by
  have h1 : g (x + j s₀) * star (g (x + j s₀)) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      hg.norm_eq_one _ (hUW s₀ hs₀)]
    simp
  have h2 := hg'.isParallelAlong_mul_const hW 1
  simp only [mul_one] at h2
  exact h2.eq_of_isPreconnected (hg.isParallelAlong_mul_const hW _) hW
    (hα.contDiffOn_leftConnection j).continuousOn hU hc hUW hs₀
    (by rw [← mul_assoc, h1, one_mul]) hs

/-- **Existence of parallel frames.**  If the slices of the open set `W` are star-shaped about the
zeros of `σ`, a connection without curvature along them has a parallel frame with given values
there. -/
theorem exists_isFrameAlong [FiniteDimensional ℝ F] [FiniteDimensional ℝ S]
    (hα : IsConnectionOn α W) (hW : IsOpen W)
    (hflat : ∀ x ∈ W, ∀ s s', formCurvature α x (j s) (j s') = 0) {σ : F → S}
    (hσ : ∀ x s, σ (x + j s) = σ x + s) (hσs : ContDiff ℝ ∞ σ)
    (hstar : ∀ x ∈ W, ∀ τ ∈ Icc (0 : ℝ) 1, x - (1 - τ) • j (σ x) ∈ W) {h : F → ℍ[ℝ]}
    (hh : ContDiffOn ℝ ∞ h W) (h1 : ∀ x ∈ W, ‖h x‖ = 1) :
    ∃ g : F → ℍ[ℝ], IsFrameAlong j α W g ∧ ∀ x ∈ W, σ x = 0 → g x = h x := by
  obtain ⟨g, hg, hgh⟩ := exists_isParallelAlong (hα.isFlatAlong hW hflat) hW hσ hσs hstar hh
  refine ⟨g, ⟨hg.contDiffOn, fun x hx => ?_, fun x s hx => hg.fderiv_eq x s hx⟩, hgh⟩
  have hx0 : x - (1 - (0 : ℝ)) • j (σ x) ∈ W := hstar x hx 0 (left_mem_Icc.2 zero_le_one)
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun τ : ℝ => ⟪g (x - (1 - τ) • j (σ x)), g (x - (1 - τ) • j (σ x))⟫) 0 τ := fun τ hτ => by
    have hτ' := hstar x hx τ hτ
    have h2 := hasDerivAt_segment (j (σ x))
      ((hg.contDiffOn.contDiffAt (hW.mem_nhds hτ')).differentiableAt (by simp))
    rw [hg.fderiv_eq _ _ hτ', leftConnection_apply] at h2
    refine (h2.inner ℝ h2).congr_deriv ?_
    rw [inner_neg_left, inner_neg_right, real_inner_comm, inner_mul_self_eq_zero (hα.re _ _ hτ')]
    simp
  have h3 := constant_of_has_deriv_right_zero
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  have h4 : σ (x - (1 - (0 : ℝ)) • j (σ x)) = 0 := by
    have h5 := hσ x (-σ x)
    rw [map_neg, ← sub_eq_add_neg, add_neg_cancel] at h5
    simpa using h5
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hgh _ hx0 h4, h1 _ hx0] at h3
  rw [sub_self, zero_smul, sub_zero] at h3
  nlinarith [norm_nonneg (g x)]

/-- **Changes of coordinates.** -/
theorem IsFrameAlong.comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {φ : F' → F}
    {W' : Set F'} {α' : F' → F' →L[ℝ] ℍ[ℝ]}
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g) (hW : IsOpen W) (hW' : IsOpen W')
    (hφ : ContDiffOn ℝ ∞ φ W') (hφW : MapsTo φ W' W)
    (hα : ∀ x ∈ W', α' x = (α (φ x)).comp (fderiv ℝ φ x)) :
    IsFrameAlong (ContinuousLinearMap.id ℝ F') α' W' (g ∘ φ) := by
  refine ⟨hg.contDiffOn.comp hφ hφW, fun x hx => hg.norm_eq_one _ (hφW hx), fun x w hx => ?_⟩
  have h1 : DifferentiableAt ℝ g (φ x) :=
    (hg.contDiffOn.contDiffAt (hW.mem_nhds (hφW hx))).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ φ x :=
    (hφ.contDiffAt (hW'.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_comp x h1 h2, ContinuousLinearMap.comp_apply, hα x hx]
  exact hg.fderiv_eq _ _ (hφW hx)

/-- Products with a constant of norm one on the right. -/
theorem IsFrameAlong.mul_const (hg : IsFrameAlong j α W g) (hW : IsOpen W) {c : ℍ[ℝ]}
    (hc : ‖c‖ = 1) : IsFrameAlong j α W fun x => g x * c := by
  have h := hg.isParallelAlong_mul_const hW c
  exact ⟨h.contDiffOn, fun x hx => by rw [norm_mul, hg.norm_eq_one x hx, hc, one_mul], h.fderiv_eq⟩

/-- Products with a constant of norm one on the left are frames of the conjugate connection. -/
theorem IsFrameAlong.const_mul (hg : IsFrameAlong j α W g) (hW : IsOpen W) {c : ℍ[ℝ]}
    (hc : ‖c‖ = 1) {β : F → F →L[ℝ] ℍ[ℝ]} (hβ : ∀ x v, β x v = c * α x v * c⁻¹) :
    IsFrameAlong j β W fun x => c * g x := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  refine ⟨contDiffOn_const.mul hg.contDiffOn, fun x hx => by
    rw [norm_mul, hg.norm_eq_one x hx, hc, one_mul], fun x s hx => ?_⟩
  have h1 := (hg.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_const_mul h1, smul_apply, hg.fderiv_eq x s hx, hβ, smul_eq_mul, mul_neg,
    mul_assoc _ c⁻¹, inv_mul_cancel_left₀ hc0, mul_assoc]

end FurtherProofs.PropertyP

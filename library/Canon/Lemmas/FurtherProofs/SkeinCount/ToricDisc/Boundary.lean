/-
Frames along the boundary of the disc on a toric brane, and the two spin structures of the brane.
-/
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FurtherProofs.SkeinCount.AxisFrame
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Model
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Surface

/-!
# The boundary of the disc on the toric brane

The boundary of the disc runs once around the axis of three-space.  The frames that consist of its
direction, the vertical and the radial direction close up in one of two spin structures.

## Main definitions and results

* `SkeinCount.ToricDisc.exists_isTube`: three-space without the vertical axis is connected.
* `SkeinCount.ToricDisc.mfderiv_disc`, `SkeinCount.ToricDisc.exists_velocity_eq`: the derivative of
  the disc, and the direction of its boundary.
* `SkeinCount.ToricDisc.boundaryFrame`: the frames.
* `SkeinCount.ToricDisc.braneDeriv_axisVector`: their images under the brane.
* `SkeinCount.ToricDisc.exists_spinStructure_boundaryFrame`: the two spin structures.
-/

open Canon.Models.CayleyDisc Manifold Set SkeinsOnBranes
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- Three-space without the vertical axis is connected. -/
theorem exists_isTube :
    ∃ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)), IsTube U ∧ ConnectedSpace U := by
  refine ⟨⟨{x | horizontal x ≠ 0}, isOpen_ne.preimage horizontal.continuous⟩,
    ⟨fun _ hx => hx, fun x _ hx => norm_pos_iff.1 (hx ▸ zero_lt_one)⟩,
    isConnected_iff_connectedSpace.1 ?_⟩
  have h : {x | horizontal x ≠ 0} =
      (fun q : ℂ × ℝ => !₂[q.1.re, q.1.im, q.2]) '' ({0}ᶜ ×ˢ univ) := by
    ext x
    refine ⟨fun hx => ⟨(horizontal x, x 2), ⟨hx, trivial⟩, ?_⟩, ?_⟩
    · ext k
      fin_cases k <;> simp [horizontal_apply]
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      rwa [mem_ofPred_eq, horizontal_apply]
  have h1 : IsConnected ({0}ᶜ : Set ℂ) := isConnected_compl_singleton_of_one_lt_rank (by simp) 0
  exact (congrArg IsConnected h).mpr ((h1.prod isConnected_univ).image _ (by fun_prop))

/-- The derivative of the disc. -/
theorem mfderiv_disc (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) disc p v = (velocity p v, 0, 0) := by
  have h : HasFDerivAt (fun z : ℂ => (z, (0 : ℂ × ℂ)))
      ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ × ℂ)) (val p) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  refine (mfderiv_comp_val h.differentiableAt v).trans ?_
  rw [h.fderiv]
  rfl

/-- The boundary of the disc runs in the positive direction of the circle. -/
theorem exists_velocity_eq {p : Surface} (hp : ‖val p‖ = 1) : ∃ a > 0, ∀ r : ℝ,
    velocity p (EuclideanSpace.single 1 r) = (a * r : ℝ) * (Complex.I * val p) := by
  refine ⟨‖centre (Disc.index p) - val p‖ ^ 2 / 2, ?_, fun r => ?_⟩
  · have h := norm_pos_iff.2 (sub_ne_zero.2 (Disc.val_ne_centre p).symm)
    positivity
  · have h : planeCoord (EuclideanSpace.single 1 r) = r := by
      rw [planeCoord_apply]
      apply Complex.ext <;> simp
    rw [velocity_apply, Disc.scale_boundary _ hp, Disc.planeEquiv_apply, h]
    push_cast
    ring

/-- A tube misses the vertical axis. -/
theorem IsTube.ne_zero (hU : IsTube U) (x) (hx : x ∈ U) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  have h := hU.horizontal_ne_zero x hx
  rw [horizontal_apply, Ne, Complex.ext_iff, not_and_or] at h
  exact h

/-- The boundary of the disc, as a curve in three-space. -/
def boundaryCurve (hU : IsTube U) : C((𝓡∂ 2).boundary Surface, U) where
  toFun p := ⟨lift (val p.1), lift_mem hU ((mem_boundary_iff p.1).1 p.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    have h : Continuous fun p : (𝓡∂ 2).boundary Surface => val p.1 :=
      continuous_val.comp continuous_subtype_val
    fin_cases k
    exacts [Complex.continuous_re.comp h, Complex.continuous_im.comp h, continuous_const]

/-- The frames around the axis, along the boundary of the disc. -/
def boundaryFrame (hU : IsTube U) :
    C((𝓡∂ 2).boundary Surface, OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) :=
  (axisFrame hU.ne_zero).comp (boundaryCurve hU)

/-- The vectors of these frames, on the brane. -/
theorem braneDeriv_axisVector (hU : IsTube U) (p : (𝓡∂ 2).boundary Surface) (k : Fin 3) :
    braneDeriv (boundaryCurve hU p) (axisVector k (boundaryCurve hU p)) =
      ![(Complex.I * val p.1, 0, 0), (0, 1, conj (val p.1)),
        (0, Complex.I, -Complex.I * conj (val p.1))] k := by
  set z := val p.1 with hz
  have h1 : ‖z‖ = 1 := (mem_boundary_iff p.1).1 p.2
  have h2 : horizontal (boundaryCurve hU p).1 = z := horizontal_lift z
  have h3 : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  have h4 : ∀ k, horizontal (axisVector k (boundaryCurve hU p)) = ![Complex.I * z, 0, z] k :=
    fun k => by
      rw [horizontal_apply]
      fin_cases k <;> apply Complex.ext <;> simp [axisVector, axisMatrix, boundaryCurve, lift, hz]
  have h5 : ∀ k, axisVector k (boundaryCurve hU p) 2 = ![0, 1, 0] k := fun k => by
    fin_cases k <;> simp [axisVector, axisMatrix]
  rw [braneDeriv_apply rfl (h2 ▸ h1), h2, h4, h5]
  fin_cases k
  · have h6 : (conj z * (Complex.I * z)).re = 0 := by
      rw [mul_left_comm, h3, mul_one, Complex.I_re]
    simp [h6]
  · simp
  · simp [h3, mul_comm]

/-- **The spin structures of the brane.** The frames close up in one, and not in another one. -/
theorem exists_spinStructure_boundaryFrame (hU : IsTube U) [ConnectedSpace U]
    (p₀ : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) :
    ∃ s t : SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀,
      (∀ γ g, FundamentalGroup.RepresentsLoop g ((boundaryFrame hU).comp γ) → s.1 g = 1) ∧
        ∃ γ g, FundamentalGroup.RepresentsLoop g ((boundaryFrame hU).comp γ) ∧ t.1 g = -1 := by
  obtain ⟨s, t, h⟩ := exists_spinStructure_axisFrame hU.ne_zero p₀
  have : PathConnectedSpace (OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) :=
    ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  let γ : C(Circle, (𝓡∂ 2).boundary Surface) :=
    ⟨fun z => ⟨pointAt z z.norm_coe.le, (mem_boundary_iff _).2 z.norm_coe⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ ((boundaryFrame hU).comp γ)
  exact ⟨s, t, fun γ g hg => (h ((boundaryCurve hU).comp γ) g hg).1, γ, g, hg,
    (h ((boundaryCurve hU).comp γ) g hg).2 1 one_pos fun z => (one_smul ℝ _).symm⟩

end SkeinCount.ToricDisc

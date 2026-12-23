/-
The curvature of a connection in a frame of its adjoint bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms
import Canon.Lemmas.FurtherProofs.SingularForms.FrameChange

/-!
# The curvature in a frame

A change of frames which carries one connection to another one carries the curvature of the first to
that of the second.

## Main result

* `FurtherProofs.InstantonKnot.IsFrameChange.apply_formCurvature`
-/

open Set Filter Manifold
open FurtherProofs.PropertyP.Local (formCurvature)
open scoped ContDiff Quaternion Manifold Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α b : E → E →L[ℝ] ℍ[ℝ]}
  {O : Set E} {r : E → automorphisms}

/-- The derivative of a form in the direction of a vector. -/
private theorem hasDerivAt_apply {f : E → E →L[ℝ] ℍ[ℝ]} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {z : E} (hz : z ∈ O) (v w : E) :
    HasDerivAt (fun t : ℝ => f (z + t • v) w) (fderiv ℝ f z v w) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 := ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  simpa using (h2.comp_hasDerivAt_of_eq 0 h1 (by simp)).clm_apply (hasDerivAt_const 0 w)

/-- The curvature of an imaginary form is imaginary. -/
private theorem re_formCurvature (hO : IsOpen O) (hb : ContDiffOn ℝ ∞ b O)
    (hb0 : ∀ z ∈ O, ∀ v, (b z v).re = 0) {z : E} (hz : z ∈ O) (v w : E) :
    (formCurvature b z v w).re = 0 := by
  have h1 (v w : E) : (fderiv ℝ b z v w).re = 0 := by
    have h2 := hasDerivAt_apply hO hb hz v w
    have h3 : HasDerivAt (fun t : ℝ => ⟪1, b (z + t • v) w⟫) ⟪1, fderiv ℝ b z v w⟫ 0 :=
      (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt 0 h2
    have h4 : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
    have h5 := h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      ((h4.eventually (hO.mem_nhds hz)).mono fun t ht => by simp [Quaternion.inner_def, hb0 _ ht]))
    simpa [Quaternion.inner_def] using h5
  rw [formCurvature, Ring.lie_def]
  simp only [Quaternion.re_add, Quaternion.re_sub, h1, Quaternion.re_mul]
  ring

/-- **The curvature in a frame.** -/
theorem IsFrameChange.apply_formCurvature (hO : IsOpen O) (hb : ContDiffOn ℝ ∞ b O)
    (hα : ContDiffOn ℝ ∞ α O) (hb0 : ∀ z ∈ O, ∀ v, (b z v).re = 0)
    (hα0 : ∀ z ∈ O, ∀ v, (α z v).re = 0)
    (hr : ∀ z ∈ O, IsFrameChange (I := 𝓘(ℝ, E)) z (b z) (α z) r) {z : E} (hz : z ∈ O) (v w : E) :
    (r z).1 (formCurvature b z v w) = formCurvature α z v w := by
  set R : E → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun y => toClm (r y)
  have hR (y : E) (hy : y ∈ O) : ContDiffAt ℝ ∞ R y :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_toClm (hr y hy).contMDiffAt)
  have hR' (y : E) (hy : y ∈ O) (u : E) (q : ℍ[ℝ]) :
      fderiv ℝ (fun y => R y q) y u = R y ⁅b y u, q⁆ - ⁅α y u, R y q⁆ := by
    rw [← mfderiv_eq_fderiv]
    exact (hr y hy).mfderiv_apply q u
  have hf (q : ℍ[ℝ]) : ContDiffAt ℝ 2 (fun y => R y q) z :=
    ((hR z hz).clm_apply contDiffAt_const).of_le ENat.LEInfty.out
  have h1 (q : ℍ[ℝ]) (u w : E) : fderiv ℝ (fderiv ℝ fun y => R y q) z u w =
      R z ⁅b z u, ⁅b z w, q⁆⁆ - ⁅α z u, R z ⁅b z w, q⁆⁆ + R z ⁅fderiv ℝ b z u w, q⁆ -
        ⁅fderiv ℝ α z u w, R z q⁆ - ⁅α z w, R z ⁅b z u, q⁆ - ⁅α z u, R z q⁆⁆ := by
    have h2 : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ (fun y => R y q) (z + t • u) w)
        (fderiv ℝ (fderiv ℝ fun y => R y q) z u w) 0 := by
      have h4 := (((hf q).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt
      simpa using (h4.comp_hasDerivAt_of_eq 0 h2 (by simp)).clm_apply (hasDerivAt_const 0 w)
    have h4 : HasDerivAt (fun t : ℝ => R (z + t • u)) (fderiv ℝ R z u) 0 :=
      ((hR z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
    have h5 (p : ℍ[ℝ]) : fderiv ℝ R z u p = R z ⁅b z u, p⁆ - ⁅α z u, R z p⁆ := by
      rw [← hR' z hz, ((((hR z hz).differentiableAt (by simp)).hasFDerivAt).clm_apply
        (hasFDerivAt_const p z)).fderiv]
      simp
    have h6 := hasDerivAt_apply hO hb hz u w
    have h7 := hasDerivAt_apply hO hα hz u w
    have h8 : HasDerivAt (fun t : ℝ => R (z + t • u) (b (z + t • u) w * q - q * b (z + t • u) w) -
        (α (z + t • u) w * R (z + t • u) q - R (z + t • u) q * α (z + t • u) w)) _ 0 :=
      (h4.clm_apply ((h6.mul_const q).sub (h6.const_mul q))).sub
        ((h7.mul (h4.clm_apply (hasDerivAt_const 0 q))).sub
          ((h4.clm_apply (hasDerivAt_const 0 q)).mul h7))
    have h9 : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
    refine (h3.unique (h8.congr_of_eventuallyEq ((h9.eventually (hO.mem_nhds hz)).mono
      fun t ht => hR' _ ht w q))).trans ?_
    simp only [zero_smul, add_zero, map_zero, h5, Pi.sub_apply, Ring.lie_def, mul_sub, sub_mul,
      map_sub]
    abel
  have h2 (q : ℍ[ℝ]) : R z ⁅formCurvature b z v w, q⁆ = ⁅formCurvature α z v w, R z q⁆ := by
    have h3 := ((hf q).isSymmSndFDerivAt (by simp)).eq v w
    rw [h1, h1, ← sub_eq_zero] at h3
    rw [← sub_eq_zero, ← h3]
    simp only [formCurvature, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, map_sub, map_add,
      mul_assoc]
    abel
  refine sub_eq_zero.1 (QuaternionBundle.eq_zero_of_forall_lie ?_ fun p => ?_)
  · rw [Quaternion.re_sub, re_apply_of_map_mul (r z).2, re_formCurvature hO hb hb0 hz,
      re_formCurvature hO hα hα0 hz, sub_zero]
  · obtain ⟨q, rfl⟩ := (r z).1.surjective p
    have h3 : (r z).1 ⁅formCurvature b z v w, q⁆ = ⁅formCurvature α z v w, (r z).1 q⁆ := h2 q
    rw [Ring.lie_def, Ring.lie_def, map_sub, (r z).2, (r z).2] at h3
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h3, sub_self]

end FurtherProofs.InstantonKnot

/-
The curvature of a connection on a framed manifold as the commutator of covariant derivatives.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Commutator
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Covariant derivatives of second order

On a framed manifold the covariant exterior derivative of the covariant derivative of a function
with values in the quaternions is its bracket with the curvature.  The connection only has to be
differentiable at the point, and the function twice continuously differentiable there.

## Main result

* `FurtherProofs.InstantonKnot.covExtDeriv_covDeriv`
-/

open Set Manifold
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

/-- **The fields of a frame and their structure functions**, at a point. -/
theorem frameDeriv_frameDeriv_sub_of_contMDiffAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, V) 2 f x) (i j : ι) :
    frameDeriv e i (frameDeriv e j f) x - frameDeriv e j (frameDeriv e i f) x =
      ∑ k, structureFunction he i j k x • frameDeriv e k f x := by
  rw [← mfderiv_mlieBracket_apply_of_contMDiffAt
    (fun k => he.contMDiffAt isOpen_univ (mem_univ x) k) i j hf]
  unfold frameDeriv structureFunction
  conv_lhs => rw [he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e j)) (mem_univ x)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

/-- **The curvature as a commutator.** -/
theorem covExtDeriv_covDeriv {A : ι → M → ℍ[ℝ]} {f : M → ℍ[ℝ]} {x : M}
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x) (hf : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) 2 f x)
    (i j : ι) : PropertyP.covExtDeriv he A (PropertyP.covDeriv e A f) i j x =
      ⁅PropertyP.curvature he A i j x, f x⁆ := by
  have hc := frameDeriv_frameDeriv_sub_of_contMDiffAt he hf i j
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x := hf.mdifferentiableAt (by simp)
  have hd (i j : ι) : frameDeriv e i (PropertyP.covDeriv e A f j) x =
      frameDeriv e i (frameDeriv e j f) x + (⁅frameDeriv e i (A j) x, f x⁆ +
        ⁅A j x, frameDeriv e i f x⁆) := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameDeriv e j f) x :=
      mdifferentiableAt_frameDeriv (he.contMDiffAt isOpen_univ (mem_univ x) j) hf
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => A j y * f y) x :=
      ((hA j).hasMFDerivAt.mul' hf'.hasMFDerivAt).mdifferentiableAt
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => -(f y * A j y)) x :=
      (hf'.hasMFDerivAt.mul' (hA j).hasMFDerivAt).mdifferentiableAt.neg
    have h6 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => A j y * f y + -(f y * A j y)) x :=
      h2.add h3
    have h4 : frameDeriv e i (fun y => -(f y * A j y)) x =
        -frameDeriv e i (fun y => f y * A j y) x :=
      frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hf'.hasMFDerivAt.mul' (hA j).hasMFDerivAt).mdifferentiableAt
    have h5 : PropertyP.covDeriv e A f j =
        fun y => frameDeriv e j f y + (A j y * f y + -(f y * A j y)) := funext fun y => by
      rw [PropertyP.covDeriv, Ring.lie_def, sub_eq_add_neg]
    rw [h5, frameDeriv_fun_add e i h1 h6, frameDeriv_fun_add e i h2 h3, h4,
      frameDeriv_fun_mul e i (hA j) hf', frameDeriv_fun_mul e i hf' (hA j), Ring.lie_def,
      Ring.lie_def]
    abel
  have hs : ∑ k, structureFunction he i j k x • PropertyP.covDeriv e A f k x =
      (frameDeriv e i (frameDeriv e j f) x - frameDeriv e j (frameDeriv e i f) x) +
        ⁅∑ k, structureFunction he i j k x • A k x, f x⁆ := by
    simp only [hc, PropertyP.covDeriv, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm]
  rw [PropertyP.covExtDeriv, PropertyP.extDeriv, hs, hd, hd, PropertyP.curvature,
    PropertyP.extDeriv]
  simp only [PropertyP.covDeriv, Ring.lie_def]
  noncomm_ring

end FurtherProofs.InstantonKnot

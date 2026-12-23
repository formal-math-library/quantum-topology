/-
The tube round a circle of a link, without the circle, as a torus times a line.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Lemmas.Skein.HeightOrientation
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold3.OrientedSurgery

/-!
# The tube of a link as a shell

The tube round a circle of a link, without the circle, is a torus times a line: the angle along the
circle, the angle round it and minus the logarithm of the distance.  The line may be embedded in
itself.  These coordinates preserve the orientation.

## Main definition and results

* `FurtherProofs.TightWeb.shell`
* `FurtherProofs.TightWeb.contMDiff_shell`, `FurtherProofs.TightWeb.preserves_shell`
-/

open Function Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {n : ℕ} {L : Knot.Link (𝓡 3) N n} {T : Knot.Tube L} {κ κ' : ℝ → ℝ}

/-- A torus times a line in the tube round a circle of the link.  The logarithms of the distances
from the circle are the negatives of the values of `κ`. -/
def shell (T : Knot.Tube L) (κ : ℝ → ℝ) (i : Fin n) (x : (Circle × Circle) × ℝ) : N :=
  T i ((x.1.1 : ℂ).arg, Real.exp (-κ x.2) * x.1.2)

/-- The shell in terms of the angle along the circle of the link. -/
theorem shell_exp (i : Fin n) (t : ℝ) (z : Circle) (s : ℝ) :
    shell T κ i ((Circle.exp t, z), s) = T i (t, Real.exp (-κ s) * z) :=
  T.apply_arg_exp i t _

/-- Points of the shells with the same image. -/
theorem eq_of_shell_eq {i k : Fin n} {x y : (Circle × Circle) × ℝ}
    (h : shell T κ i x = shell T κ' k y) : i = k ∧ x.1 = y.1 ∧ κ x.2 = κ' y.2 := by
  obtain ⟨rfl, h1, m, hm⟩ := T.injective h
  have h2 : Real.exp (-κ x.2) = Real.exp (-κ' y.2) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Circle.norm_coe, mul_one] using congrArg norm h1
  have h3 := neg_injective (Real.exp_injective h2)
  rw [h3] at h1
  refine ⟨rfl, Prod.ext ?_ (Circle.ext (mul_left_cancel₀ (by simp) h1)), h3⟩
  rw [← Circle.exp_arg x.1.1, ← Circle.exp_arg y.1.1]
  exact Circle.exp_eq_exp.2 ⟨m, sub_eq_iff_eq_add'.1 hm⟩

/-- The shell of all distances is the tube without the circle of the link. -/
theorem shell_log (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    shell T id i ((Circle.exp t, Circle.exp w.arg), -Real.log ‖w‖) = T i (t, w) := by
  rw [shell_exp, id, neg_neg, Real.exp_log (norm_pos_iff.2 hw), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

/-- The covering of the torus times a line. -/
private def cover (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  (Prod.map Circle.exp Circle.exp (p 0, p 1), p 2)

private theorem contMDiff_cover :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ cover := by
  have h (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  exact ((contMDiff_circleExp.comp (h 0)).prodMk (contMDiff_circleExp.comp (h 1))).prodMk (h 2)

private theorem preserves_cover : (Manifold.Orientation.euclidean 3).Preserves
    (Surface.torusOrientation.prod Manifold3.realLine) cover :=
  Skein.preserves_planeChart (fun q => Manifold.mdifferentiableAt_torusCover q)
    Surface.preserves_torusCover

private theorem surjective_cover : Surjective cover := fun ⟨⟨a, b⟩, s⟩ =>
  ⟨!₂[(a : ℂ).arg, (b : ℂ).arg, s], by simp [cover]⟩

/-- The logarithm of the parameters of the tube. -/
private def frame : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod
    ((Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (1 : Fin 3)) -
      Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3)))

private theorem det_frame_pos : 0 < Manifold3.realComplexBasis.det fun i : Fin 3 =>
    frame ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, frame]

private theorem preservesAt_frame (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) frame x := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) Manifold3.finrank_real_prod_complex
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
      Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (Manifold3.realComplexBasis : Basis (Fin 3) ℝ (ℝ × ℂ)) ?_
    Manifold3.stdOrientationRealComplex_eq ?_
  · exact (Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
  · rw [mfderiv_eq_fderiv, frame.hasFDerivAt.fderiv]
    exact det_frame_pos

private theorem shell_comp_cover (i : Fin n) :
    shell T id i ∘ cover = T i ∘ Manifold3.expCoord ∘ frame := by
  funext p
  rw [comp_apply, cover, Prod.map_apply, shell_exp]
  refine congrArg (fun w => T i (p 0, w)) ?_
  simp [frame, sub_eq_add_neg, Complex.exp_add, Circle.coe_exp, mul_comm]

private theorem contDiff_expCoord_comp_frame : ContDiff ℝ ∞ (Manifold3.expCoord ∘ frame) :=
  (contDiff_fst.prodMk (Complex.contDiff_exp.comp contDiff_snd)).comp frame.contDiff

private theorem contMDiff_shell_id (i : Fin n) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (shell T id i) := by
  refine ((preserves_cover.isLocalDiffeomorph contMDiff_cover).contMDiff_comp_iff
    surjective_cover).1 ?_
  rw [shell_comp_cover]
  exact (T.contMDiff_self i).comp contDiff_expCoord_comp_frame.contMDiff

/-- The shells are smooth. -/
theorem contMDiff_shell (hκ : ContDiff ℝ ∞ κ) (i : Fin n) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (shell T κ i) :=
  (contMDiff_shell_id i).comp (contMDiff_id.prodMap hκ.contMDiff)

variable [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

private theorem preserves_shell_id (hT : T.PreservesOrientation o) (i : Fin n) :
    (Surface.torusOrientation.prod Manifold3.realLine).Preserves o (shell T id i) := by
  intro x
  obtain ⟨p, rfl⟩ := surjective_cover x
  refine .of_comp_right (preserves_cover p) ?_ ((contMDiff_shell_id i).mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp))
  rw [shell_comp_cover]
  exact .comp (hT i _) (.comp (Manifold3.preservesAt_expCoord _) (preservesAt_frame p)
    (Manifold3.hasFDerivAt_expCoord _).differentiableAt.mdifferentiableAt
    frame.differentiableAt.mdifferentiableAt)
    ((T.contMDiff_self i).mdifferentiableAt (by simp))
    (contDiff_expCoord_comp_frame.contMDiff.mdifferentiableAt (by simp))

/-- The shells preserve the orientation. -/
theorem preserves_shell (hT : T.PreservesOrientation o) (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ s, 0 < deriv κ s) (i : Fin n) :
    (Surface.torusOrientation.prod Manifold3.realLine).Preserves o (shell T κ i) := fun x =>
  .comp (g := shell T id i) (f := Prod.map id κ) (preserves_shell_id hT i _)
    (Skein.Height.preserves_prodMap_id _ _ (hκ.differentiable (by simp)) hκ' x)
    ((contMDiff_shell_id i).mdifferentiableAt (by simp))
    ((contMDiff_id.prodMap hκ.contMDiff).mdifferentiableAt (n := ∞) (by simp))

end FurtherProofs.TightWeb

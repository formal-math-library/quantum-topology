/-
One-forms on framed manifolds in coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# One-forms in coordinates

A one-form on a framed manifold, given by its components, is pulled back along a map from a vector
space.  The exterior derivative of the pull-back is the pull-back of the exterior derivative.

## Main result

* `FurtherProofs.InstantonKnot.exists_formPullback`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A one-form in coordinates** and its exterior derivative. -/
theorem exists_formPullback (he : IsLocalFrameOn I E ∞ e univ) {U : Set P} (hU : IsOpen U)
    {p : P → M} (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p U) {B : ι → M → W}
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, W) ∞ (B i)) :
    ∃ A : P → P →L[ℝ] W, ContDiffOn ℝ ∞ A U ∧
      (∀ x v, A x v = ∑ i, he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v) • B i (p x)) ∧
      ∀ x ∈ U, ∀ v w, fderiv ℝ A x v w - fderiv ℝ A x w v =
        ∑ i, ∑ j, (he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v) *
          he.coeff j (p x) (mfderiv 𝓘(ℝ, P) I p x w)) •
            (frameDeriv e i (B j) (p x) - frameDeriv e j (B i) (p x) -
              ∑ k, structureFunction he i j k (p x) • B k (p x)) := by
  let β : P → P [⋀^Fin 1]→L[ℝ] W := Manifold.pullback 𝓘(ℝ, P) I p (Manifold.ofFrame he B)
  let A : P → P →L[ℝ] W := fun x => (Manifold.ofFrameMap he B (p x)).toContinuousLinearMap.comp
    (show P →L[ℝ] E from mfderiv 𝓘(ℝ, P) I p x)
  have hβ (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ β x := by
    have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, P)) (x := x)
      ((hU.eventually_mem hx).mono fun y hy => hp.contMDiffAt (hU.mem_nhds hy))
      ((Manifold.isSmoothForm_ofFrame he hB).contDiffWithinAt (p x))
    rw [Manifold.formInChart_modelSpace] at h
    exact contDiffWithinAt_univ.1 (by simpa [chartAt_self_eq] using h)
  have hA : ContDiffOn ℝ ∞ A U := fun x hx =>
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P) (F := W)
      (0 : Fin 1)).symm.contDiff.contDiffAt.comp _ (hβ x hx)).contDiffWithinAt
  refine ⟨A, hA, fun x v => rfl, fun x hx v w => ?_⟩
  have hd : DifferentiableAt ℝ A x := (hA.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hder : ∀ u z, fderiv ℝ A x u z = fderiv ℝ (fun y => β y ![z]) x u := fun u z => by
    have h : HasFDerivAt (fun y => A y z) _ x := hd.hasFDerivAt.clm_apply (hasFDerivAt_const z x)
    exact Eq.symm ((DFunLike.congr_fun h.fderiv u).trans (by simp))
  have h2 : Manifold.extDeriv 𝓘(ℝ, P) β x = _ := Manifold.extDeriv_pullback_apply
    ((hU.eventually_mem hx).mono fun y hy => hp.contMDiffAt (hU.mem_nhds hy))
    ((Manifold.isSmoothForm_ofFrame he hB).differentiableWithinAt (p x))
  have h3 : Manifold.extDeriv 𝓘(ℝ, P) β x ![v, w] =
      Manifold.extDeriv I (Manifold.ofFrame he B) (p x)
        ![mfderiv 𝓘(ℝ, P) I p x v, mfderiv 𝓘(ℝ, P) I p x w] := by
    rw [h2]
    refine congrArg (Manifold.extDeriv I (Manifold.ofFrame he B) (p x)) ?_
    funext k
    fin_cases k <;> rfl
  rw [hder, hder, ← Manifold.extDeriv_oneForm_apply ((hβ x hx).differentiableAt (by simp)) v w, h3,
    PropertyP.twoForm_eq_sum he]
  simp only [Manifold.extDeriv_ofFrame_apply he hB]

end FurtherProofs.InstantonKnot

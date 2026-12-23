/-
The pairing with a form read in a section, in positive orthonormal frames.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Frames
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PairingFrame
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.VolumeIntegral
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner

/-!
# The pairing with a form read in a section

A product of covectors evaluates a family of forms on its vectors.  So if the components of a
kernel at a point of a section are the two-forms of operators in a positive orthonormal frame,
the pairing with a form on such a frame is the sum over the components of inner products with
the coefficients of the components of the form, in that frame; and it does not depend on the
positive orthonormal frame of the pairing.

## Main results

* `Gauge.AxelrodSinger.inner_vecProd_pointCoeff`;
* `Gauge.AxelrodSinger.kernelPairing_eq_of_isPosOrthoFrame`,
  `Gauge.AxelrodSinger.kernelPairing_positiveFrameMap_change`;
* `Gauge.AxelrodSinger.kernelPairing_positiveFrameMap`.
-/

open Module Manifold FormCoeff
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A product of covectors evaluates the coefficients of forms at a point.** -/
theorem inner_vecProd_pointCoeff {x : M} (w : FormsAt 3 x)
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) x) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    ⟪vecProd v, pointCoeff T w⟫ = w k fun j => T (v j) := by
  refine Eq.trans ?_ (inner_vecProd_degreeCoeff v ((w k).compContinuousLinearMap T))
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.card = k
  · rw [pointCoeff_apply, formCoeff_apply h, degreeCoeff_apply, dif_pos h]
  · rw [vecProd_apply_of_card_ne v h]
    simp

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {o : Manifold.Orientation (𝓡 3) M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {P : PrincipalBundle G M} {k : ℕ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}

/-- **The pairing on a positive orthonormal frame does not depend on the frame.** -/
theorem kernelPairing_eq_of_isPosOrthoFrame {y : M}
    {L₁ L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (h₁ : IsPosOrthoFrame g o y L₁) (h₂ : IsPosOrthoFrame g o y L₂) (p q : P.E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ p q ξ v (fun j => L₁ (EuclideanSpace.single j 1)) =
      kernelPairing L ψ p q ξ v (fun j => L₂ (EuclideanSpace.single j 1)) := by
  let A : E₃ →L[ℝ] E₃ := L₂
  obtain ⟨N, hN, hdet⟩ := h₂.exists_det_eq_one h₁
  rw [← hN]
  show kernelPairing L ψ p q ξ v (fun j =>
      A.toLinearMap (N.toLinearMap (EuclideanSpace.single j (1 : ℝ))))
    = kernelPairing L ψ p q ξ v fun j => A.toLinearMap (EuclideanSpace.single j (1 : ℝ))
  rw [kernelPairing_map_frame L ψ p q ξ v (fun j => N.toLinearMap (EuclideanSpace.single j (1 : ℝ)))
      A.toLinearMap, kernelPairing_map_frame L ψ p q ξ v _ N.toLinearMap,
    kernelPairing_map_frame L ψ p q ξ v (fun j => EuclideanSpace.single j (1 : ℝ)) A.toLinearMap]
  rw [show LinearMap.det N.toLinearMap = 1 from hdet, one_mul]

/-- The pairing on the frames of two charts is the same. -/
theorem kernelPairing_positiveFrameMap_change {c d y : M}
    (hc : y ∈ (extChartAt (𝓡 3) c).source) (hd : y ∈ (extChartAt (𝓡 3) d).source) (p q : P.E)
    (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ p q ξ v (fun j => positiveFrameMap g o c y (EuclideanSpace.single j 1)) =
      kernelPairing L ψ p q ξ v
        (fun j => positiveFrameMap g o d y (EuclideanSpace.single j 1)) :=
  kernelPairing_eq_of_isPosOrthoFrame (isPosOrthoFrame_positiveFrameMap hc)
    (isPosOrthoFrame_positiveFrameMap hd) p q ξ v

section Frames

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}

/-- **The pairing with a form read in a section is a sum of inner products with the coefficients
of its components.** -/
theorem kernelPairing_positiveFrameMap (F : AdjointFrames Θ B) {c y : M}
    (hy : y ∈ (extChartAt (𝓡 3) c).source) (t : M → P.E) (p : P.E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (S₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (A : Fin (finrank ℝ E) → Coeff 3 →L[ℝ] Coeff 3)
    (hA : ∀ i u, L p (t y) u ξ (F.basis i) = pairForm (A i) fun j =>
      (S₁ (u j).1, (positiveFrameMap g o c y).inverse (u j).2)) :
    kernelPairing L ψ p (t y) ξ v
        (fun j => positiveFrameMap g o c y (EuclideanSpace.single j 1)) =
      ∑ i, ⟪A i (vecProd fun j => S₁ (v j)), pointCoeff (positiveFrameMap g o c y)
        (formSingle (k + 1) (fun y => (F.coordinate i).compContinuousAlternatingMap
          (sectionForm ψ t y)) y)⟫ := by
  let T₂ : E₃ →L[ℝ] E₃ := positiveFrameMap g o c y
  have hinv : (positiveFrameMap g o c y).IsInvertible :=
    (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hy).isInvertible
  let S₂ : E₃ →L[ℝ] E₃ := (positiveFrameMap g o c y).inverse
  have hST : S₂.comp T₂ = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun a => hinv.inverse_apply_eq.2 rfl
  refine (Gauge.kernelPairing_eq_sum_inner F.basis S₁ S₂ T₂ hST A ψ p (t y) ξ v hA).trans
    (Finset.sum_congr rfl fun i _ => congrArg (fun b => ⟪A i _, b⟫) ?_)
  rw [degreeCoeff_eq_formCoeff, pointCoeff_apply]
  refine congrArg formCoeff (funext fun q => ?_)
  rcases eq_or_ne q (k + 1) with rfl | hq
  · rw [Pi.single_eq_same, formSingle, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne (M := fun q => E₃ [⋀^Fin q]→L[ℝ] ℝ) hq, formSingle,
      Pi.single_eq_of_ne (M := fun q => TangentSpace (𝓡 3) y [⋀^Fin q]→L[ℝ] ℝ) hq]
    ext u
    rfl

end Frames

end Gauge.AxelrodSinger

end

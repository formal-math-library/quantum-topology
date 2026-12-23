/-
The twisted operators in orthonormal parallel frames.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Codifferential
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Tuple

/-!
# The twisted derivative and codifferential in frames

The coordinates of the twisted derivative and of the twisted codifferential of a smooth form
with values in the adjoint bundle are the derivative and the codifferential, component by
component, of its coordinates.

## Main results

* `Gauge.AxelrodSinger.AdjointFrames.twistOp_totalD_toTuple`: the derivative.
* `Gauge.AxelrodSinger.AdjointFrames.twistOp_totalCodiff_toTuple`: the codifferential.
-/

open MulOpposite Set Filter Module Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}

namespace AdjointFrames

variable (F : AdjointFrames Θ B) {k : ℕ}

/-- A local operator on the coordinates of a form, computed in the section of each point. -/
theorem twistOp_toTuple {L : (∀ x : M, FormsAt 3 x) → ∀ x : M, FormsAt 3 x}
    (hL : IsLocalOperator L) {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (he : IsEquivariantFamily I η) (x : M) (a : Fin (finrank ℝ E)) :
    F.flatFrames.twistOp L (F.toTuple η) x a = L (formSingle k
      fun y => (F.coordinate a).compContinuousAlternatingMap (sectionForm η (F.sec x) y)) x :=
  hL.congr (((F.isParallel x).1.eventually_mem (F.mem x)).mono fun _ hy => F.act_toTuple he hy a)

/-- **The coordinates of the twisted derivative.** -/
theorem twistOp_totalD_toTuple {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) :
    F.flatFrames.twistOp totalD (F.toTuple η) = F.toTuple (twistedDeriv Θ η) := by
  funext x a
  rw [F.twistOp_toTuple isLocalOperator_totalD hη.1, totalD_formSingle]
  show Pi.single (k + 1) _ = Pi.single (k + 1) _
  refine congrArg _ ((Manifold.extDeriv_comp_apply (F.coordinate a)
    ((isSmoothFormOn_sectionForm hη (F.isParallel x) x (F.mem x)).differentiableWithinAt
      (by simp))).trans ?_)
  exact congrArg _ (twistedDeriv_apply hη (F.isParallel x) (F.mem x)).symm

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

/-- The codifferential of a coordinate of a form, at the point of its section. -/
theorem codiff_coordinate {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) (x : M) (a : Fin (finrank ℝ E)) :
    codiff g o k
        (fun y => (F.coordinate a).compContinuousAlternatingMap (sectionForm η (F.sec x) y)) x =
      (F.coordinate a).compContinuousAlternatingMap
        (sectionForm (twistedCodiff g o Θ η) (F.sec x) x) := by
  have hs := F.isParallel x
  have hst := isAdjointForm_starAdjoint g o hη (2 - k) (Θ := Θ)
  have hd : extDeriv (𝓡 3) (fun y => (F.coordinate a).compContinuousAlternatingMap
      (hodgeStar g o (2 - k) (sectionForm η (F.sec x)) y)) x =
      (F.coordinate a).compContinuousAlternatingMap
        (sectionForm (twistedDeriv Θ (starAdjoint g o (2 - k) η)) (F.sec x) x) := by
    have hev : ∀ᶠ y in 𝓝 x, (fun y => (F.coordinate a).compContinuousAlternatingMap
        (hodgeStar g o (2 - k) (sectionForm η (F.sec x)) y)) y =
        (F.coordinate a).compContinuousAlternatingMap
          (sectionForm (starAdjoint g o (2 - k) η) (F.sec x) y) :=
      (hs.1.eventually_mem (F.mem x)).mono fun y hy =>
        congrArg _ (sectionForm_starAdjoint g o (2 - k) η (hs.2.2 y hy).1).symm
    rw [extDeriv_congr_of_eventuallyEq hev, Manifold.extDeriv_comp_apply (F.coordinate a)
      ((isSmoothFormOn_sectionForm hst hs x (F.mem x)).differentiableWithinAt (by simp))]
    exact congrArg _ (twistedDeriv_apply hst hs (F.mem x)).symm
  unfold Manifold.codiff
  rw [show 3 - (k + 1) = 2 - k by omega, Pi.smul_apply,
    show hodgeStar g o (2 - k) (fun y => (F.coordinate a).compContinuousAlternatingMap
        (sectionForm η (F.sec x) y)) = fun y => (F.coordinate a).compContinuousAlternatingMap
        (hodgeStar g o (2 - k) (sectionForm η (F.sec x)) y) from
      funext fun y => hodgeStar_comp_apply (g := g) (o := o) _ _ _ y,
    hodgeStar_congr_point (ζ := fun y => (F.coordinate a).compContinuousAlternatingMap
        (sectionForm (twistedDeriv Θ (starAdjoint g o (2 - k) η)) (F.sec x) y)) k hd,
    hodgeStar_comp_apply, ← sectionForm_starAdjoint g o k _ (hs.2.2 x (F.mem x)).1,
    show (-1 : ℝ) ^ (3 * k + 1) = (-1) ^ (k + 1) by
      rw [show 3 * k + 1 = k + 1 + 2 * k by omega, pow_add, pow_mul]
      simp]
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (map_smul (F.coordinate a) _ _).symm

/-- **The coordinates of the twisted codifferential.** -/
theorem twistOp_totalCodiff_toTuple {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) :
    F.flatFrames.twistOp (totalCodiff g o) (F.toTuple η) = F.toTuple (twistedCodiff g o Θ η) := by
  funext x a
  rw [F.twistOp_toTuple isLocalOperator_totalCodiff hη.1, totalCodiff_formSingle_succ]
  exact congrArg (Pi.single (M := fun q => TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ) k)
    (F.codiff_coordinate g o hη x a)

/-- The codifferential of a form of degree zero vanishes in coordinates. -/
theorem twistOp_totalCodiff_toTuple_zero
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    F.flatFrames.twistOp (totalCodiff g o) (F.toTuple η) = 0 := by
  funext x a
  rw [F.twistOp_toTuple isLocalOperator_totalCodiff hη.1, totalCodiff_formSingle_zero]
  rfl

end AdjointFrames

end Gauge.AxelrodSinger

end

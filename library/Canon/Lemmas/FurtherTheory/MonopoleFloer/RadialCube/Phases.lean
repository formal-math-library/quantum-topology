/-
Constant gauge transformations of the linearised equations at irreducible points on the flat
three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Extended
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Phases
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexPaths

/-!
# Phases at irreducible critical points

## Main result

* `RadialCube.isFraming_gaugePath`: phases carry the framings that orient a critical point along.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten
open FurtherProofs.MonopoleKnot hiding phase norm_phase
open SingularInstanton (Border)
open FurtherTheory.TorusCube hiding isFraming_gaugePath

noncomputable section

namespace FurtherTheory.RadialCube

/-- What a positive radius adds to the gauge fixing of a variation. -/
private def fixingTerm (r : ℝ) (p : ℍ[ℝ]) (x : Extended (FlatTorus 3)) : Extended (FlatTorus 3) :=
  (fun y => -(r ^ 2 * ⟪p * unitI, x.2.2 y⟫), 0)

/-- What it adds to the deformed operators. -/
private def deformedTerm (r : ℝ) (p : ℍ[ℝ]) (s : ℝ) (x : Extended (FlatTorus 3)) :
    Extended (FlatTorus 3) :=
  (1 - s / 2) • fixingTerm r p x - (s / 2) • extendedI isLocalFrameOn_torus (torusFrame 0)
    (fixingTerm r p (extendedI isLocalFrameOn_torus (torusFrame 0) x))

variable {β κ r s : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]} {z : ℂ}

/-- The deformed operators. -/
private theorem deformedHessian_radialCube (hr : 0 ≤ r) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) {x : Extended (FlatTorus 3)} (hx : IsSmoothExtended x)
    (σ : ℝ) : deformedHessian isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) σ
        (cubePoint m r p) x =
      deformedHessian isLocalFrameOn_torus (torusFrame 0)
        (cubePerturbation 0 (β + 3 * κ * r ^ 2)) σ (cubePoint m 0 p) x + deformedTerm r p σ x := by
  rw [deformedHessian, deformedHessian, extendedHessian_radialCube hr hp hs hx.2,
    extendedHessian_radialCube hr hp hs (isSmoothExtended_extendedI hx).2,
    isLinearMap_extendedI.map_add, deformedTerm]
  simp only [smul_add, fixingTerm]
  abel

/-- The action of phases on paths. -/
private theorem gaugePath_apply (z : ℂ) (v : ExtendedPath (FlatTorus 3)) (t : ℝ) :
    gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (fun _ => z) v t =
      ((v t).1, (v t).2.1, fun y => (v t).2.2 y * phase z) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp [gaugePath, spinorSMul, direction_torus, phase, unitI]

/-- Phases do not change the new terms. -/
private theorem deformedTerm_mul_phase (hz : ‖z‖ = 1) (σ : ℝ) (x : Extended (FlatTorus 3)) :
    deformedTerm r (p * phase z) σ (x.1, x.2.1, fun y => x.2.2 y * phase z) =
      deformedTerm r p σ x := by
  have h (x : Extended (FlatTorus 3)) :
      fixingTerm r (p * phase z) (x.1, x.2.1, fun y => x.2.2 y * phase z) = fixingTerm r p x := by
    simp only [fixingTerm, mul_assoc p, phase_mul_unitI]
    simp only [← mul_assoc, inner_mul_phase hz]
  have h1 : extendedI isLocalFrameOn_torus (torusFrame 0)
      (x.1, x.2.1, fun y => x.2.2 y * phase z) =
        ((extendedI isLocalFrameOn_torus (torusFrame 0) x).1,
          (extendedI isLocalFrameOn_torus (torusFrame 0) x).2.1,
            fun y => (extendedI isLocalFrameOn_torus (torusFrame 0) x).2.2 y * phase z) := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
    simp only [extendedI, spinorSMul_I_torus, neg_mul, mul_assoc, phase_mul_unitI]
  rw [deformedTerm, deformedTerm, h1, h, h]

/-- The new terms have no spinor. -/
private theorem deformedTerm_spinor (σ : ℝ) (x : Extended (FlatTorus 3)) :
    (deformedTerm r p σ x).2.2 = 0 := by
  funext y
  simp [deformedTerm, fixingTerm, extendedI, spinorSMul_I_torus]

/-- **Phases carry the operators at a critical point** to those at the image. -/
private theorem pathOperator_gaugePath_radialCube (hr : 0 ≤ r) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (hz : ‖z‖ = 1) (σ : ℝ → ℝ) {v : ExtendedPath (FlatTorus 3)}
    (hv : v ∈ weightedPaths (FlatTorus 3)) :
    pathOperator isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)
        (fun _ => cubePoint m r (p * phase z)) σ (gaugePath (e := torusFrame (d := 3))
          isLocalFrameOn_torus (torusFrame 0) (fun _ => z) v) =
      gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (fun _ => z)
        (pathOperator isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)
          (fun _ => cubePoint m r p) σ v) := by
  have hpz : ‖p * phase z‖ = 1 := by rw [norm_mul, hp, norm_phase, hz, one_mul]
  have hsz : unitI * (p * phase z) * unitI = s • (p * phase z) := by
    rw [unitI_mul_mul_phase, hs, smul_mul_assoc]
  have key {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (hs : unitI * q * unitI = s • q)
      {v : ExtendedPath (FlatTorus 3)} (hv : v ∈ weightedPaths (FlatTorus 3)) (t : ℝ) :
      pathOperator isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)
          (fun _ => cubePoint m r q) σ v t =
        pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation 0 (β + 3 * κ * r ^ 2))
          (fun _ => cubePoint m 0 q) σ v t + deformedTerm r q (σ t) (v t) := by
    have ht : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : FlatTorus 3 => (t, y) :=
      contMDiff_const.prodMk contMDiff_id
    rw [pathOperator, deformedHessian_radialCube hr hq hs
      ⟨hv.1.comp ht, hv.2.1.1.comp ht, hv.2.1.2.comp ht⟩, ← add_assoc]
    rfl
  have hgv := gaugePath_mem_slowPaths (e := torusFrame (d := 3)) (he := isLocalFrameOn_torus)
    (contMDiff_direction _ _ (contMDiff_torusFrame 0) (torusFrame_ne_zero 0))
    (torusFrame_ne_zero 0) (const_mem_gaugeGroup hz) (δ := 0) hv
  funext t
  rw [key hpz hsz hgv, pathOperator_gaugePath (m := fun _ => m) (fun _ => hp) hz σ hv,
    gaugePath_apply, gaugePath_apply, gaugePath_apply, key hp hs hv, deformedTerm_mul_phase hz]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp [deformedTerm_spinor]

/-- **Phases carry the framings** that orient a critical point along. -/
theorem isFraming_gaugePath (hr : 0 ≤ r) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
    (hz : ‖z‖ = 1) {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (hb : b.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)
      (cubePoint m r p)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3))) :
    letI G := gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
    (b.transport (G fun _ => z) (G fun _ => z⁻¹)).IsFraming (endOperator isLocalFrameOn_torus
      (torusFrame 0) (radialCube β κ) (cubePoint m r (p * phase z)))
        (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  obtain ⟨φ, h1, -⟩ := exists_linearEquiv_gaugePath (e := torusFrame (d := 3))
    (he := isLocalFrameOn_torus) (torusFrame_ne_zero 0) (const_mem_gaugeGroup hz)
  refine isFraming_gaugePath_of_iff (contMDiff_direction _ _ (contMDiff_torusFrame 0)
    (torusFrame_ne_zero 0)) (torusFrame_ne_zero 0) (const_mem_gaugeGroup hz) (fun v w => ?_) hb
  rw [endOperator, pathOperator_gaugePath_radialCube hr hp hs hz _ v.2, ← h1]
  exact φ.injective.eq_iff

end FurtherTheory.RadialCube

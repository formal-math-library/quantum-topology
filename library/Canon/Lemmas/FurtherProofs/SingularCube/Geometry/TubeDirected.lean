/-
Links in space on the curves of a system of tubes at rest that run in the direction of its vector
field.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeSpace
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeTangent

/-!
# Directed curves at rest

A curve in space that runs on a curve of a system of tubes at rest and whose vertical projection has
the direction of the vector field is directed by the complex structure.

## Main results

* `TubeSystem.exists_mulVec_deriv_eq`: the velocity on the 3-sphere is a positive multiple of the
  vector field.
* `TubeSystem.exists_spaceComplex_eq`: in space-time the upward vector is carried to a positive
  multiple of the velocity.
-/

open Set Filter Topology SingularInstanton Matrix Metric
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {T : TubeSystem ι κ} {τ : ι → ℝ}

/-- **The velocity of a directed curve** is on the 3-sphere a positive multiple of the vector
field. -/
theorem exists_mulVec_deriv_eq (hr : ∀ j x, (T.curve j).rate τ x = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) {j : κ}
    (h : ∀ s, (T.curve j).zeta τ (γ s) = 0) {a : ℝ} (ha : 0 < a)
    (hd : Diagram.vertProj (deriv γ s) =
      a • Diagram.vertProj ((T.curve j).velocity τ (Diagram.vertProj (γ s)))) :
    ∃ r > (0 : ℝ), (sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv (γ s))))⁻¹.mulVec
      (deriv γ s).ofLp = r • T.unitVector τ (toQuaternion (Knot.stereoInv (γ s))) := by
  have hp : T.chart (toQuaternion (Knot.stereoInv (γ s))) = γ s :=
    chart_stereoInv (j := j) (τ := τ) (by simpa [h] using T.size_pos)
  have hS := isUnit_iff_ne_zero.2
    (det_sphereFrame_pos (T.radius + 1) (toQuaternion (Knot.stereoInv (γ s)))).ne'
  have h0 : 2 * ‖(T.curve j).zeta τ (T.chart (toQuaternion (Knot.stereoInv (γ s))))‖ ^ 2 ≤
      T.size := by simpa [hp, h] using T.size_pos.le
  -- the velocity is tangent to the curve
  have h1 : (T.curve j).zetaDeriv τ (γ s) 0 (deriv γ s) = 0 := by
    have e1 : HasDerivAt (fun u => ((0 : ℝ), γ u)) (0, deriv γ s) s :=
      (hasDerivAt_const s 0).prodMk hγ.hasDerivAt
    have e2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (T.curve j).zeta τ q.2 :=
      (T.contDiff_zeta j).comp (contDiff_const.prodMk contDiff_snd)
    have e3 := HasFDerivAt.comp_hasDerivAt
      (l := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (T.curve j).zeta τ q.2) s
      (e2.differentiable (by simp) (0, γ s)).hasFDerivAt e1
    exact (fderiv_zeta (isMotion_const hr) j 0 (γ s) (deriv γ s) 0).symm.trans
      (e3.unique ((hasDerivAt_const s 0).congr_of_eventuallyEq (.of_forall h)))
  have h2 := eq_smul_unitVector (hr j) h0
    (c := (sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv (γ s))))⁻¹.mulVec
      (deriv γ s).ofLp) (by
        rw [zetaForm, hp, ← h1]
        simp only [cons_val_zero, cons_val_succ, mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec])
  refine ⟨_, ?_, h2⟩
  obtain ⟨h3, h4⟩ := direction_of_le (hr j) h0
  rw [frame, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one, h3]
  have hN := norm_pos_iff.2 (field_ne_zero (T := T) τ (γ s))
  rw [hp] at h4 ⊢
  have h5 : (deriv γ s) 0 = a * fderiv ℝ ((T.curve j).equation τ) (Diagram.vertProj (γ s))
    (EuclideanSpace.single 1 1) := congrFun (congrArg WithLp.ofLp hd) 0
  have h6 : (deriv γ s) 1 = a * -fderiv ℝ ((T.curve j).equation τ) (Diagram.vertProj (γ s))
    (EuclideanSpace.single 0 1) := congrFun (congrArg WithLp.ofLp hd) 1
  refine (mul_pos ha hN).trans_eq ?_
  simp [dotProduct, Fin.sum_univ_three, slopeFrame, mulVec, h5, h6]
  field_simp
  linear_combination h4

/-- The complex structure on the upward vector. -/
theorem spaceComplex_time (p : EuclideanSpace ℝ (Fin 3)) : T.spaceComplex τ p (0, 1) =
    (WithLp.toLp 2 ((sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv p))).mulVec
      (T.unitVector τ (toQuaternion (Knot.stereoInv p)))), 0) := by
  have h1 (A : Matrix (Fin 3) (Fin 3) ℝ) : (productGram A).mulVec (vecCons 1 0) = vecCons 1 0 := by
    rw [productGram_mulVec]
    congr 1
    exact mulVec_zero A
  refine timeFirst.injective ?_
  have h2 : timeFirst ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) = vecCons 1 0 := rfl
  have h3 (x : ℍ[ℝ]) : (T.complex τ x).mulVec (vecCons 1 0) = vecCons 0 (T.unitVector τ x) := by
    have e : (fun k : Fin 3 => vecCons (1 : ℝ) (0 : Fin 3 → ℝ) k.succ) = 0 := rfl
    rw [complex, frameStructure_mulVec, e, mulVec_zero]
    simp [unitVector]
  rw [timeFirst_spaceComplex, h2, spaceMatrix, ← mulVec_mulVec, h1, ← mulVec_mulVec, h3,
    productGram_mulVec]
  rfl

/-- **The upward vector** is carried to a positive multiple of the velocity of a directed curve. -/
theorem exists_spaceComplex_eq (hr : ∀ j x, (T.curve j).rate τ x = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) {j : κ}
    (h : ∀ s, (T.curve j).zeta τ (γ s) = 0) {a : ℝ} (ha : 0 < a)
    (hd : Diagram.vertProj (deriv γ s) =
      a • Diagram.vertProj ((T.curve j).velocity τ (Diagram.vertProj (γ s)))) :
    ∃ r > (0 : ℝ), T.spaceComplex τ (γ s) (0, 1) = (r • deriv γ s, 0) := by
  obtain ⟨r, hr0, h1⟩ := exists_mulVec_deriv_eq hr hγ h ha hd
  refine ⟨r⁻¹, inv_pos.2 hr0, ?_⟩
  have h2 : T.unitVector τ (toQuaternion (Knot.stereoInv (γ s))) = r⁻¹ •
      (sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv (γ s))))⁻¹.mulVec
        (deriv γ s).ofLp := by
    rw [h1, inv_smul_smul₀ hr0.ne']
  rw [spaceComplex_time, h2, mulVec_smul, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_sphereFrame_pos _ _).ne'), one_mulVec]
  rfl

end FurtherProofs.SingularCube.TubeSystem

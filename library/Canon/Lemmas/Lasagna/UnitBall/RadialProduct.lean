/-
The differential of the map that puts products in the shell of the 4-ball.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames

/-!
# Products of links of space in the shell

The map `(x, t) ↦ (1 + t)/2 • x` puts the product of a link of space with an interval in the shell
of the 4-ball, with `x` seen in the sphere.  We compute its differential and the orientation of the
product at its outer end.

## Main results

* `Lasagna.RadialProduct.fderiv_radial`: the differential.
* `Lasagna.RadialProduct.upwards_velocity_mem_coneFrames`: (upwards, velocity) is positive.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace Lasagna.RadialProduct

/-- The differential of the map into the shell. -/
theorem fderiv_radial (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))) (x, t) (u, s) =
      (s / 2) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) + ((1 + t) / 2) •
        fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u := by
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (1 + q.2) / 2)
      ((2⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) (x, t) := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((hasFDerivAt_snd (p := (x, t))).const_add (1 : ℝ)).const_mul (2⁻¹ : ℝ)
  have h2 := (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt.comp (x, t)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (p := (x, t)))
  have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))) _ (x, t) := h1.smul h2
  rw [h.fderiv]
  simp [div_eq_inv_mul, add_comm]

/-- The vector of `ℝ⁴` of a multiple of the velocity of a link seen in the sphere. -/
theorem sphereVec_toSphere {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t a : ℝ) :
    sphereVec ⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩ =
      a • fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) (L i t)
        (deriv (L i) t) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hval : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (L.toSphere i t) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t :=
    (L.toSphere.contMDiff' i).mdifferentiableAt (by simp)
  have hc := mfderiv_comp t hval hL
  have hd := (contDiff_coe_stereoInv.differentiable (by simp) (L i t)).hasFDerivAt.comp_hasDerivAt t
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  show mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (L.toSphere i t)
    (a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)) = _
  rw [map_smul, ← hd.deriv, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact congrArg (a • ·) (DFunLike.congr_fun hc (1 : ℝ)).symm

/-- At the outer end of the product of a link with `[r, 1]` the pair (upwards, velocity) is
positive, the reverse of the orientation of the product cobordism. -/
theorem upwards_velocity_mem_coneFrames {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {K : SphereLink} (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v =
      ⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩})
    {r : ℝ} (hr : r ≤ 1) (i : Fin n) (t : ℝ) :
    let f := fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))
    ((⟨f (L i t, 1), fderiv ℝ f (L i t, 1) (0, 2)⟩,
      ⟨f (L i t, 1), fderiv ℝ f (L i t, 1) (deriv (L i) t, 0)⟩) :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ K.coneFrames r ∧
      Knot.wedge ((LinkCobordism.cylinder L).coframe (L i t, 1)) ((0 : EuclideanSpace ℝ (Fin 3)),
        (2 : ℝ)) (deriv (L i) t, 0) < 0 := by
  refine ⟨⟨⟨L.toSphere i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩,
      hK ▸ ⟨i, t, 1, one_pos, rfl⟩, 1, ⟨hr, le_rfl⟩, 1, 0, 0, 1, by norm_num, ?frame⟩, ?wedge⟩
  case frame =>
    rw [fderiv_radial, fderiv_radial, sphereVec_toSphere]
    simp only [map_zero, smul_zero, add_zero, zero_smul, zero_add, one_smul,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
    norm_num
    exact ⟨Bundle.TotalSpace.ext (by norm_num) HEq.rfl,
      Bundle.TotalSpace.ext (by norm_num) HEq.rfl⟩
  case wedge =>
    show Knot.wedge (collarCoframe (L.velocityAt (L i t))) _ _ < 0
    have := L.deriv_ne_zero i t
    simp [L.velocityAt_apply, Knot.wedge, collarCoframe]
    positivity

end Lasagna.RadialProduct

end

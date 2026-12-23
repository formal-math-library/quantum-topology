/-
The dimensions of the moduli spaces over the edges of the cube on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossPath
import Canon.Lemmas.MonopoleFloer.Reducible.Split

/-!
# The full dimensions over the edges

The trajectories over an edge of the cube along which the rate changes from negative to positive lie
on the boundary of a moduli space of dimension two.  Over the other edges the dimension is one.

## Main results

* `TorusCube.isSplitAlong`: the vector field splits along paths of constant data.
* `TorusCube.hasDimension_crossPath_two`, `TorusCube.hasDimension_crossPath_one`: the dimensions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β : ℝ}

section Path

variable {m : ℝ → Fin 3 → ℝ} {p : ℝ → ℍ[ℝ]} (hF : IsCubePath ν β m (fun _ => 0) p)
include hF

/-- The rate along a path of constant data. -/
theorem rate_cubePath (t : ℝ) : rate isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    (cubePoint (m t) 0 (p t)) = ⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β := by
  rw [rate_cube (c := cubePoint (m t) 0 (p t)) contMDiff_const]
  show turnedRate (fun _ => p t) + (ν ⬝ᵥ (∫ _, m t ∂haar 3) + β) * ∫ _, ‖p t‖ ^ 2 ∂haar 3 = _
  simp [turnedRate_const, hF.norm_eq_one, add_assoc]

/-- **The vector field splits** along paths of constant data on the boundary. -/
theorem isSplitAlong : IsSplitAlong isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    fun t => cubePoint (m t) 0 (p t) where
  radius_eq_zero _ := rfl
  contDiff_rate := by
    simp only [rate_cubePath hF, dotProduct]
    have hp := hF.contDiff.2.2
    exact ((hp.inner ℝ ((contDiff_const.mul hp).mul contDiff_const)).add (ContDiff.sum fun k _ =>
      contDiff_const.mul (contDiff_pi.1 hF.contDiff.1 k))).add contDiff_const
  hessian_eq t v hv := by
    have hc := isConfiguration_cubePoint (m := m t) le_rfl (hF.norm_eq_one t)
    have hv' : IsTangent (torusFrame (d := 3)) (cubePoint (m t) 0 (p t)) (v.1, 0, v.2.2) := hv
    rw [hessian_cube hc hv, hessian_cube hc hv', rate_cubePath hF]
    refine Prod.ext (add_zero _).symm (Prod.ext ?_ (add_zero _).symm)
    simp [cubePoint, turnedRate_const]

end Path

section Edge

variable {m : Fin 3 → ℝ} {k : Fin 3} {p : ℍ[ℝ]} {s : ℝ} (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p)
include hm hp hs

/-- The rate along an edge of the cube. -/
private theorem tendsto_rate_crossPath {l : Filter ℝ} {c : ℝ} (h : Tendsto crossForm l (𝓝 c)) :
    Tendsto (fun t => rate isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (crossPath m k p t)) l (𝓝 (s + ν ⬝ᵥ Function.update m k c + β)) := by
  have h0 (t : ℝ) := rate_cubePath (isCubePath_crossForm (ν := ν) (β := β) hm hp hs (k := k)) t
  simp only [hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one] at h0
  simp only [crossPath, h0, dotProduct]
  exact (tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.1 (tendsto_update m k h) j).const_mul _)).add_const β

/-- **The dimension over an edge along which the rate becomes positive** is two. -/
theorem hasDimension_crossPath_two (h : s + ν ⬝ᵥ Function.update m k (-1) + β < 0)
    (h' : 0 < s + ν ⬝ᵥ Function.update m k 1 + β) :
    HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (crossPath m k p) 2 :=
  ((isSplitAlong (isCubePath_crossForm hm hp hs)).hasDimension_add_one_iff
    (tendsToPoint_cubePoint (tendsto_update m k tendsto_crossForm.1) tendsto_const_nhds
      tendsto_const_nhds)
    (tendsToPoint_cubePoint (tendsto_update m k tendsto_crossForm.2) tendsto_const_nhds
      tendsto_const_nhds) h (tendsto_rate_crossPath hm hp hs tendsto_crossForm.1) h'
    (tendsto_rate_crossPath hm hp hs tendsto_crossForm.2)).2
      (hasReducibleDimension_crossPath hm hp hs)

/-- **The dimension over the other edges** is one. -/
theorem hasDimension_crossPath_one (h : 0 < s + ν ⬝ᵥ Function.update m k (-1) + β ∨
      s + ν ⬝ᵥ Function.update m k 1 + β < 0) :
    HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (crossPath m k p) 1 :=
  ((isSplitAlong (isCubePath_crossForm hm hp hs)).hasDimension_iff
    (h.imp (fun h => ⟨_, h, tendsto_rate_crossPath hm hp hs tendsto_crossForm.1⟩)
      fun h => ⟨_, h, tendsto_rate_crossPath hm hp hs tendsto_crossForm.2⟩)).2
      (hasReducibleDimension_crossPath hm hp hs)

end Edge

end FurtherTheory.TorusCube

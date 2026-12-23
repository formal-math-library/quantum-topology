/-
Values of the balls, bands and spin lifts of the webs' instanton homology.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.SphereModel

/-!
# Values on balls at infinity and on lifts of rotations

* `GaugeAnalysis.WebsProbes.not_isBallRadius_one`: the radius `1` is not allowed for a web through
  `(1, 0, 0)`, which lies on the boundary of that ball.
* `GaugeAnalysis.WebsProbes.mid_mem_hopfBand`, `mid_notMem_link`: the middle of the segment lies in the
  band and off the Hopf link.
* `GaugeAnalysis.WebsProbes.liftsRotation_rotation`: `cos (t / 2) + i sin (t / 2)` lies over the
  rotation by `t` about the first axis, and `not_liftsRotation_quarter`: its conjugate does not
  for a quarter turn.
-/

noncomputable section

namespace GaugeAnalysis.WebsProbes

open Set Metric InstantonWeb InstantonWeb.FlatModel
open scoped Quaternion

/-- The coordinates at infinity are injective. -/
theorem fromInfinity_injective : Function.Injective fromInfinity := by
  intro x y h
  have e : ∀ k, (fromInfinity x : EuclideanSpace ℝ (Fin 4)) k =
      (fromInfinity y : EuclideanSpace ℝ (Fin 4)) k := fun k => by rw [h]
  have hx : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have hy : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have h3 := e 3
  simp [fromInfinity] at h3
  rw [div_eq_div_iff hx.ne' hy.ne'] at h3
  have hn : 1 + ‖x‖ ^ 2 = 1 + ‖y‖ ^ 2 := by linarith
  have hk : ∀ k : Fin 3, x k = y k := by
    intro k
    fin_cases k
    · have := e 0; simp [fromInfinity, hn] at this
      field_simp at this
      simpa using this
    · have := e 1; simp [fromInfinity, hn] at this
      field_simp at this
      simpa using this
    · have := e 2; simp [fromInfinity, hn] at this
      field_simp at this
      simpa using this
  exact FlatModel.coord_ext hk

/-- A ball of radius one at infinity reaches the point `(1, 0, 0)`, so it is allowed for no web
through that point. -/
theorem not_isBallRadius_one {K : Web} (hK : pt 1 0 0 ∈ K.carrier) : ¬ IsBallRadius K 1 := by
  rintro ⟨-, hd⟩
  have hn : ‖(pt 1 0 0 : Space)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Set.disjoint_left.1 hd ⟨_, hK, rfl⟩ ⟨pt 1 0 0, by simp [hn], ?_⟩
  refine Subtype.ext (FlatModel.coord_ext fun k => ?_)
  fin_cases k <;> simp [toSphere, fromInfinity, hn]

/-- The middle of the segment of the standard Hopf link of size `r`. -/
theorem mid_mem_hopfBand (ρ : ℝ → ℝ) (t : ℝ) (hρ : 0 < ρ t) :
    (t, fromInfinity (pt (-(ρ t / 4)) 0 0)) ∈ hopfBand ρ :=
  ⟨_, ⟨by simp, by simp, by simp only [pt]; simp; linarith, by simp only [pt]; simp; linarith⟩, rfl⟩

/-- That point is on neither circle. -/
theorem mid_notMem_link {r : ℝ} (hr : 0 < r) :
    fromInfinity (pt (-(r / 4)) 0 0) ∉ fromInfinity '' hopfLink r := by
  rintro ⟨x, hx, he⟩
  obtain rfl := fromInfinity_injective he
  rcases hx with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [pt] at h <;> nlinarith

/-- The unit quaternion `cos (t / 2) + i sin (t / 2)`. -/
def turnLift (t : ℝ) : ℍ[ℝ] := ⟨Real.cos (t / 2), Real.sin (t / 2), 0, 0⟩

/-- The rotation by `t` about the first axis has the lift `cos (t / 2) + i sin (t / 2)`. -/
theorem liftsRotation_rotation (t : ℝ) : LiftsRotation (turnLift t) (rotation t) := by
  have h0 : (turnLift t).re = Real.cos (t / 2) := rfl
  have h1 : (turnLift t).imI = Real.sin (t / 2) := rfl
  have h2 : (turnLift t).imJ = 0 := rfl
  have h3 : (turnLift t).imK = 0 := rfl
  refine ⟨?_, fun v => ?_⟩
  · have hn : ‖turnLift t‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [h0, h1, h2, h3, Real.cos_sq_add_sin_sq]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn
  · have hs : t = t / 2 + t / 2 := by ring
    ext <;>
      simp [im_re, im_imI, im_imJ, im_imK, h0, h1, h2, h3, rotation, ofMatrix_apply,
        Fin.sum_univ_three] <;>
      (try rw [hs, Real.cos_add, Real.sin_add, ← hs]) <;>
      first
        | ring1
        | linear_combination (norm := ring1) -(v 0) * Real.sin_sq_add_cos_sq (t / 2)

/-- The inverse of that lift is no lift of a quarter turn, so conjugation is by `q` from the
left. -/
theorem not_liftsRotation_quarter :
    ¬ LiftsRotation (star (turnLift (Real.pi / 2))) (rotation (Real.pi / 2)) := by
  rintro ⟨-, h⟩
  have := congrArg (fun q : ℍ[ℝ] => q.imK) (h (pt 0 1 0))
  have h0 : (turnLift (Real.pi / 2)).re = Real.sqrt 2 / 2 := by
    show Real.cos _ = _
    rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num, Real.cos_pi_div_four]
  have h1 : (turnLift (Real.pi / 2)).imI = Real.sqrt 2 / 2 := by
    show Real.sin _ = _
    rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num, Real.sin_pi_div_four]
  have h2 : (turnLift (Real.pi / 2)).imJ = 0 := rfl
  have h3 : (turnLift (Real.pi / 2)).imK = 0 := rfl
  simp [im_re, im_imI, im_imJ, im_imK, h0, h1, h2, h3, rotation, ofMatrix_apply,
    Fin.sum_univ_three] at this
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end GaugeAnalysis.WebsProbes

end

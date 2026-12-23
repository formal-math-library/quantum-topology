/-
A ball of space under an axis.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ColumnChart
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture

/-!
# A ball of space under an axis

The ball `FurtherProofs.SingularCube.bridge` lies under the second axis and meets it near its two
ends, in the picture `0` of the two smoothings of a crossing.

## Main results

* `FurtherProofs.SingularCube.bridge_mem_iff`: the axis in the ball is the picture `0`.
* `FurtherProofs.SingularCube.bridge_ne`: the ball does not meet the unit disk across the axis.
* `FurtherProofs.SingularCube.IsColumnChart.comp_bridge`: the ball in a chart over the plane.
-/

open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- A map of space to itself that carries the picture `0`, continued by rays, to the second axis
without the origin. -/
def bridge (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 - q 1 * q 2 / pictureHeight (q 2), Real.exp (3 * (2 - q 2)) * q 1,
    Real.exp (3 * (2 - q 2)) ^ 2 * (q 1 ^ 2 - pictureHeight (q 2) ^ 2)]

private theorem contDiff_bridge : ContDiff ℝ ∞ bridge := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    fun i => contDiff_euclidean.1 contDiff_id i
  have hh := contDiff_pictureHeight.comp (hk 2)
  have he : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.exp (3 * (2 - p 2)) :=
    (contDiff_const.mul (contDiff_const.sub (hk 2))).exp
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hk 0).sub (((hk 1).mul (hk 2)).div hh fun q => (pictureHeight_pos _).ne')
  · exact he.mul (hk 1)
  · exact (he.pow 2).mul (((hk 1).pow 2).sub (hh.pow 2))

/-- The height of the arcs is steep enough for the stretching. -/
private theorem deriv_pictureHeight_lt (u : ℝ) : deriv pictureHeight u < 3 * pictureHeight u := by
  nlinarith [pictureHeight_pos u, one_le_four_mul_sq_pictureHeight u,
    (abs_le.1 (abs_deriv_pictureHeight_le u)).2]

/-- The height of the arcs, stretched upwards, decreases. -/
theorem strictAnti_stretch :
    StrictAnti fun u : ℝ => Real.exp (3 * (2 - u)) * pictureHeight u := by
  refine strictAnti_of_deriv_neg fun u => ?_
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (3 * (2 - u))) (Real.exp (3 * (2 - u)) * -3) u :=
    ((((hasDerivAt_id u).const_sub 2).const_mul 3).exp).congr_deriv (by simp)
  have h5 := (h1.mul (contDiff_pictureHeight.differentiable (by simp) u).hasDerivAt).deriv
  refine h5.trans_lt ?_
  linarith [mul_lt_mul_of_pos_left (deriv_pictureHeight_lt u) (Real.exp_pos (3 * (2 - u)))]

/-- The map is one-to-one. -/
theorem injective_bridge : Function.Injective bridge := by
  intro p q h
  have h0 : p 0 - p 1 * p 2 / pictureHeight (p 2) = q 0 - q 1 * q 2 / pictureHeight (q 2) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : Real.exp (3 * (2 - p 2)) * p 1 = Real.exp (3 * (2 - q 2)) * q 1 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : Real.exp (3 * (2 - p 2)) ^ 2 * (p 1 ^ 2 - pictureHeight (p 2) ^ 2) =
      Real.exp (3 * (2 - q 2)) ^ 2 * (q 1 ^ 2 - pictureHeight (q 2) ^ 2) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have h3 : p 2 = q 2 := strictAnti_stretch.injective <|
    (sq_eq_sq₀ (mul_pos (Real.exp_pos _) (pictureHeight_pos _)).le
      (mul_pos (Real.exp_pos _) (pictureHeight_pos _)).le).1 (by
        linear_combination (Real.exp (3 * (2 - p 2)) * p 1 + Real.exp (3 * (2 - q 2)) * q 1) * h1 -
          h2)
  rw [h3] at h1 h0
  have h4 : p 1 = q 1 := mul_left_cancel₀ (Real.exp_pos _).ne' h1
  rw [h4] at h0
  ext k
  fin_cases k
  · exact sub_left_injective h0
  · exact h4
  · exact h3

/-- The map carries the lines parallel to the first axis to such lines. -/
theorem bridge_add (q : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    bridge (q + h • EuclideanSpace.single 0 1) = bridge q + h • EuclideanSpace.single 0 1 := by
  ext k
  fin_cases k <;> simp [bridge]
  ring

/-- The axis in the ball is the picture `0`. -/
theorem bridge_mem_iff (q : EuclideanSpace ℝ (Fin 3)) :
    bridge q 0 = 0 ∧ bridge q 2 = 0 ↔ (Knot.saddleTurn 0).symm q ∈ longArcs := by
  have hh := pictureHeight_pos (q 2)
  have h1 : bridge q 2 = 0 ↔ q 1 = pictureHeight (q 2) ∨ q 1 = -pictureHeight (q 2) := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← sub_eq_zero (a := q 1 ^ 2)]
    exact mul_eq_zero_iff_left (pow_pos (Real.exp_pos _) 2).ne'
  have h2 : bridge q 0 = 0 ↔ q 0 * pictureHeight (q 2) = q 1 * q 2 := by
    rw [← eq_div_iff hh.ne', ← sub_eq_zero (a := q 0)]
    rfl
  rw [mem_longArcs_iff, h1, h2]
  change _ ↔ q 2 = q 0 ∧ q 1 = pictureHeight (q 0) ∨ q 2 = -q 0 ∧ q 1 = -pictureHeight (q 0)
  constructor
  · rintro ⟨h3, h4 | h4⟩ <;> rw [h4] at h3
    · have h5 : q 0 = q 2 := mul_left_cancel₀ hh.ne' (by linarith)
      exact Or.inl ⟨h5.symm, by rw [h5, h4]⟩
    · have h5 : q 0 = -q 2 := mul_left_cancel₀ hh.ne' (by linarith)
      exact Or.inr ⟨by rw [h5, neg_neg], by rw [h5, pictureHeight_neg, h4]⟩
  · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · rw [h3, h4]
      exact ⟨by ring, Or.inl rfl⟩
    · rw [h3, h4, pictureHeight_neg]
      exact ⟨by ring, Or.inr rfl⟩

/-- The ball does not meet the unit disk across the axis. -/
theorem bridge_ne {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 2) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    bridge q ≠ !₂[w.im, 0, w.re] := by
  intro h
  have h1 : Real.exp (3 * (2 - q 2)) * q 1 = 0 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : Real.exp (3 * (2 - q 2)) ^ 2 * (q 1 ^ 2 - pictureHeight (q 2) ^ 2) = w.re :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  rw [(mul_eq_zero_iff_left (Real.exp_pos _).ne').1 h1] at h2
  have h3 : q 2 ≤ 2 := (le_abs_self _).trans ((PiLp.norm_apply_le q 2).trans hq)
  have h4 := strictAnti_stretch.antitone h3
  have h5 : (√3)⁻¹ ≤ |(2 : ℝ)| := by
    rw [abs_two]
    exact (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))).trans one_le_two
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, pictureHeight_eq_abs h5, abs_two] at h4
  nlinarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1]

/-- The differential of the map. -/
private theorem fderiv_bridge (q v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ bridge q v =
    !₂[v 0 - ((v 1 * q 2 + q 1 * v 2) * pictureHeight (q 2) -
        q 1 * q 2 * (deriv pictureHeight (q 2) * v 2)) / pictureHeight (q 2) ^ 2,
      Real.exp (3 * (2 - q 2)) * (v 1 - 3 * v 2 * q 1),
      Real.exp (3 * (2 - q 2)) ^ 2 * (2 * q 1 * v 1 - 2 * pictureHeight (q 2) *
        deriv pictureHeight (q 2) * v 2 - 6 * v 2 * (q 1 ^ 2 - pictureHeight (q 2) ^ 2))] := by
  have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h0 : HasDerivAt (fun r : ℝ => bridge (q + r • v)) (fderiv ℝ bridge q v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (contDiff_bridge.differentiable (by simp) q).hasFDerivAt hl
      (by simp)
  have hk : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)} {w}, HasDerivAt f w 0 → ∀ i : Fin 3,
      HasDerivAt (fun r => f r i) (w i) 0 := fun hf i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hf
  have hh : HasDerivAt (fun r : ℝ => pictureHeight ((q + r • v) 2))
      (deriv pictureHeight (q 2) * v 2) 0 :=
    HasDerivAt.comp_of_eq (h₂ := pictureHeight) 0
      (contDiff_pictureHeight.differentiable (by simp) (q 2)).hasDerivAt (hk hl 2) (by simp)
  have he : HasDerivAt (fun r : ℝ => Real.exp (3 * (2 - (q + r • v) 2)))
      (Real.exp (3 * (2 - q 2)) * (3 * -v 2)) 0 := by
    simpa using (((hk hl 2).const_sub 2).const_mul 3).exp
  ext i
  refine (hk h0 i).unique ?_
  fin_cases i
  · refine ((hk hl 0).sub
      (((hk hl 1).mul (hk hl 2)).div hh (pictureHeight_pos _).ne')).congr_deriv ?_
    simp
  · refine (he.mul (hk hl 1)).congr_deriv ?_
    simp
    ring
  · refine ((he.pow 2).mul (((hk hl 1).pow 2).sub (hh.pow 2))).congr_deriv ?_
    simp
    ring

/-- The map is an oriented coordinate ball. -/
theorem isOrientedBall_bridge :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) bridge := by
  refine ⟨contDiff_bridge.contMDiff, fun q => ?_, injective_bridge.injOn⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, fderiv_bridge]
  have h1 := pictureHeight_pos (q 2)
  have h2 : 0 < Real.exp (3 * (2 - q 2)) ^ 3 * (2 * pictureHeight (q 2) *
      (3 * pictureHeight (q 2) - deriv pictureHeight (q 2))) :=
    mul_pos (pow_pos (Real.exp_pos _) 3) (mul_pos (by positivity)
      (sub_pos.2 (deriv_pictureHeight_lt _)))
  refine h2.trans_eq ?_
  simp
  ring

/-- The ball in a chart over the plane. -/
theorem IsColumnChart.comp_bridge {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsColumnChart ψ) : IsColumnChart (ψ ∘ bridge) := by
  obtain ⟨h1, h2, -⟩ := isOrientedBall_bridge
  obtain ⟨h3, h4, -⟩ := hψ.isOrientedBall
  obtain ⟨a, ha, hs⟩ := hψ.exists_shift
  have hinj := hψ.injective.comp injective_bridge
  refine ⟨⟨h3.comp h1, fun q => (h4 _).comp (h2 q) (h3.mdifferentiable (by simp) _)
    (h1.mdifferentiable (by simp) _), hinj.injOn⟩, hinj, a, ha, fun q h => ?_⟩
  rw [Function.comp_apply, bridge_add, hs, Function.comp_apply]

end FurtherProofs.SingularCube

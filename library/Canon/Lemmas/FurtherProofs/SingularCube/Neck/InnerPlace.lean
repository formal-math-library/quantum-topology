/-
The inner part of the place where the changes of a crossing happen.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ArcTube
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host

/-!
# The inner part of a place

The changes of a crossing happen in a solid torus with a ball at the end of a tongue.  This place is
compact.  Its inner part is open and connected, and contains the core of the solid torus and the
ball.

## Main definition

* `FurtherProofs.SingularCube.innerPlace ε`

## Main result

* `FurtherProofs.SingularCube.isCompact_place`: the place is compact.
-/

open scoped Manifold ContDiff
open Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

/-- **The inner part of the place** of the changes of a crossing: a thinner solid torus, and the
tongue with a part of the ball. -/
def innerPlace (ε : ℝ) : Set (Circle × ℂ) :=
  {x | ‖x.2‖ < 9 / 10} ∪ tonguePoint ε '' {p | p 0 ^ 2 + p 2 ^ 2 < 2 ∧ p 1 < 2}

variable {ε : ℝ}

private theorem continuous_tonguePoint : Continuous (tonguePoint ε) := by
  rw [← funext (tonguePoint_smul ε)]
  exact contMDiff_tonguePoint.continuous.comp (continuous_const_smul ε)

/-- **The place** of the changes of a crossing is compact. -/
theorem isCompact_place (hε : 0 < ε) (m : ℝ) : IsCompact (place ε m) := by
  have hc (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  refine .union ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun x hx =>
      ⟨mem_univ _, mem_closedBall_zero_iff.2 hx⟩)
    (.image ((isCompact_closedBall 0 (|m| + 1 / (2 * ε) + 1)).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).union ((isClosed_le (hc 1)
        continuous_const).inter ((isClosed_le continuous_const ((hc 1).const_mul _)).inter
          (isClosed_le (((hc 0).pow 2).add ((hc 2).pow 2)) ((hc 1).abs.const_add m)))))
            fun p hp => mem_closedBall_zero_iff.2 ?_) continuous_tonguePoint)
  have h0 : 0 < 1 / (2 * ε) := by positivity
  obtain h | ⟨h1, h2, h3⟩ : ‖p‖ ≤ m ∨ p 1 ≤ 0 ∧ -1 ≤ 2 * ε * p 1 ∧
    p 0 ^ 2 + p 2 ^ 2 ≤ m + |p 1| := hp
  · linarith [le_abs_self m]
  · have h4 : |p 1| ≤ 1 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity), abs_of_nonpos h1]
      linarith
    refine (sq_le_sq₀ (norm_nonneg p) (by positivity)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (p 1), abs_nonneg (p 1), abs_nonneg m, le_abs_self m, sq_abs m]

theorem isOpen_innerPlace (hε : ε ≠ 0) : IsOpen (innerPlace ε) := by
  have h : IsOpenMap (tonguePoint ε) := by
    rw [← funext (tonguePoint_smul ε)]
    exact SingularInstanton.ArcLink.isLocalDiffeomorph_tonguePoint.isOpenMap.comp
      (isOpenMap_smul₀ hε)
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 2 ^ 2 < 2 ∧ p 1 < 2} :=
    .and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
  exact (isOpen_lt (by fun_prop) continuous_const).union (h _ h1)

theorem isPreconnected_innerPlace (hε : 0 < ε) : IsPreconnected (innerPlace ε) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have h1 : IsPreconnected {x : Circle × ℂ | ‖x.2‖ < 9 / 10} := by
    have h := isPreconnected_univ.prod (s := (univ : Set Circle))
      (convex_ball (0 : ℂ) (9 / 10)).isPreconnected
    convert h using 1
    ext x
    simp
  have h2 : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 2 ^ 2 < 2 ∧ p 1 < 2} := by
    intro p hp q hq a b ha hb hab
    have h (i : Fin 3) : (a • p + b • q) i = a * p i + b * q i := rfl
    have h1 := convex_Ioi (0 : ℝ) (mem_Ioi.2 (sub_pos.2 hp.1)) (mem_Ioi.2 (sub_pos.2 hq.1)) ha hb
      hab
    refine ⟨?_, (h 1).trans_lt (convex_Iio (2 : ℝ) hp.2 hq.2 ha hb hab)⟩
    rw [h, h]
    simp only [smul_eq_mul, mem_Ioi] at h1
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 0 - q 0)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 2 - q 2))]
  refine h1.union' ?_ (h2.isPreconnected.image _ continuous_tonguePoint.continuousOn)
  refine ⟨tonguePoint ε !₂[0, -ε⁻¹, 0], ?_, mem_image_of_mem _ ⟨by simp, ?_⟩⟩
  · have h4 := norm_tonguePoint (ε • !₂[0, -ε⁻¹, 0])
    rw [tonguePoint_smul] at h4
    have h5 : 1 / 2 + (ε • !₂[0, -ε⁻¹, 0]) 1 = -(1 / 2 : ℝ) := by
      simp [hε.ne']
      norm_num
    rw [h5, Real.exp_neg] at h4
    refine h4.trans_lt (inv_lt_of_inv_lt₀ (by norm_num) ?_)
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  · exact (neg_neg_of_pos (inv_pos.2 hε)).trans two_pos

theorem setOf_snd_eq_zero_subset_innerPlace : {x | x.2 = 0} ⊆ innerPlace ε := fun x hx =>
  .inl (by simp [show x.2 = 0 from hx])

theorem image_closedBall_subset_innerPlace : tonguePoint ε '' closedBall 0 1 ⊆ innerPlace ε := by
  rintro _ ⟨p, hp, rfl⟩
  have h := EuclideanSpace.real_norm_sq_eq p
  rw [Fin.sum_univ_three] at h
  have hp := mem_closedBall_zero_iff.1 hp
  exact .inr ⟨p, ⟨by nlinarith [norm_nonneg p], by nlinarith [norm_nonneg p]⟩, rfl⟩

end FurtherProofs.SingularCube

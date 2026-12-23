/-
The standard sphere with three holes in the coordinate of the Riemann sphere.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.FurtherTheory.SMoveTorus.Disc

/-!
# The body and the seam of the standard sphere with three holes

* `BordismPresentation.ModularFunctor.model_mem_body_iff`: the points of the surface.
* `BordismPresentation.ModularFunctor.seam_iff`: the pairs of points glued when the second and
  third circles are glued are the reflected points.
-/

open Set Function Metric OnePoint
open scoped ComplexConjugate
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface} (P : StandardSphere S 3)

/-- The norms of the distances to the three centres. -/
theorem norm_sub_natCast (k : Fin 3) (z : ℂ) :
    (k = 0 ∧ ‖z - (2 * (k : ℕ) : ℂ)‖ = ‖z‖) ∨ (k = 1 ∧ ‖z - (2 * (k : ℕ) : ℂ)‖ = ‖z - 2‖) ∨
      (k = 2 ∧ ‖z - (2 * (k : ℕ) : ℂ)‖ = ‖z - 4‖) := by
  fin_cases k <;> norm_num [Fin.ext_iff]

/-- The points of the surface. -/
theorem model_mem_body_iff (x : OnePoint ℂ) :
    P.model x ∈ S.body ↔
      x ∈ twoHoled ∧ x ∉ (fun z : ℂ => (z : OnePoint ℂ)) '' ball 0 (1 / 2) := by
  have h : P.model x ∈ S.body ↔ ∀ k : Fin 3, ∀ z : ℂ, ‖z - (2 * (k : ℕ) : ℂ)‖ < 1 / 2 →
      x ≠ (z : OnePoint ℂ) := by
    simp only [body, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    constructor
    · intro h k z hz he
      have hw : 2 * (z - (2 * (k : ℕ) : ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
      refine h (P.order k) _ hw ?_
      rw [P.disc_eq k _ (ball_subset_closedBall hw), he]
      congr 2
      ring
    · intro h j w hw he
      obtain ⟨k, rfl⟩ := P.order.surjective j
      rw [P.disc_eq k w (ball_subset_closedBall hw)] at he
      refine h k (2 * (k : ℕ) + w / 2) ?_ (P.model.injective he).symm
      rw [add_sub_cancel_left, norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.1 hw]
  rw [h]
  simp only [twoHoled, mem_compl_iff, mem_image, mem_union, mem_ball, dist_eq_norm, not_exists,
    not_and, sub_zero]
  constructor
  · intro h
    refine ⟨fun z hz e => ?_, fun z hz e => h 0 z (by simpa using hz) e.symm⟩
    rcases hz with hz | hz
    · exact h 1 z (by simpa using hz) e.symm
    · exact h 2 z (by norm_num at hz ⊢; exact hz) e.symm
  · rintro ⟨h1, h2⟩ k z hz e
    rcases norm_sub_natCast k z with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hz
    exacts [h2 z hz e.symm, h1 z (Or.inl hz) e.symm, h1 z (Or.inr hz) e.symm]

variable {P}

/-- The glued pairs of points are the reflected ones. -/
theorem seam_iff {x y : OnePoint ℂ} :
    S.Seam (P.order 1) (P.order 2) (P.model x) (P.model y) ↔ IsReflected x y := by
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    rw [P.disc_eq 1 w (sphere_subset_closedBall hw)] at h1
    rw [P.disc_eq 2 _ (sphere_subset_closedBall (by simpa using hw))] at h2
    refine ⟨2 + w / 2, ?_, ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_div, mem_sphere_zero_iff_norm.1 hw, Complex.norm_ofNat]
    · rw [P.model.injective h1]
      norm_num
    · rw [P.model.injective h2]
      congr 1
      simp only [map_add, map_div₀, map_ofNat]
      norm_num
      ring
  · rintro ⟨z, hz, rfl, rfl⟩
    have hw : 2 * (z - 2) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, hz, Complex.norm_ofNat]
      norm_num
    refine ⟨2 * (z - 2), hw, ?_, ?_⟩
    · rw [P.disc_eq 1 _ (sphere_subset_closedBall hw)]
      congr 2
      norm_num
    · rw [P.disc_eq 2 _ (sphere_subset_closedBall (by
        rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_conj]
        exact mem_sphere_zero_iff_norm.1 hw))]
      congr 2
      simp only [map_mul, map_sub, map_ofNat]
      norm_num
      ring

end BordismPresentation.ModularFunctor

end

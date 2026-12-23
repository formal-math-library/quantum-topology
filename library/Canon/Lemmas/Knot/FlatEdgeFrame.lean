/-
Turning a flat edge of a surface into a given frame.
-/
import Canon.Lemmas.Knot.TwistFamily
import Canon.Lemmas.Knot.StandardCurves

/-!
# Turning a flat edge into a given frame

A flat edge of a surface at a point `c`, with edge direction `T` and inward direction `W`, can
be turned, by a family of diffeomorphisms of `ℝ³` supported in a ball about `c`, into a flat
edge at `c` with any given orthonormal edge and inward directions `T'`, `W'`.  The turn is
made of three moves, as with Euler angles: an in-plane twist that makes the edge direction
orthogonal to the normal of the target plane, a roll about the edge that brings the surface
into the target plane, and an in-plane twist inside the target plane.

## Main statements

* `Knot.Link.mapDiffeo_trans`: the image of a link under a composition of two diffeomorphisms.
* `Knot.IsFlatEdge.exists_frame`: a flat edge can be given any orthonormal frame.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Knot

variable {n : ℕ}

/-! ### Images of links -/

/-- The image of a link under a composition of two diffeomorphisms. -/
theorem Link.mapDiffeo_trans (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (Φ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    L.mapDiffeo (Φ.trans Ψ) = (L.mapDiffeo Φ).mapDiffeo Ψ := by
  ext i t
  rfl

/-! ### Angles and frames -/

/-- Every pair of real numbers is orthogonal to some point of the unit circle. -/
theorem exists_cos_mul_add_sin_mul_eq_zero (a b : ℝ) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = 0 := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, by rw [ha, hb]; ring⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.2 hpos
    have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    obtain ⟨θ, hc, hs⟩ := exists_cos_eq_sin_eq
      (x := b / Real.sqrt (a ^ 2 + b ^ 2)) (y := -a / Real.sqrt (a ^ 2 + b ^ 2)) (by
        rw [div_pow, div_pow, hsq]
        field_simp
        ring)
    refine ⟨θ, ?_⟩
    rw [hc, hs]
    field_simp
    ring

/-- Two orthogonal unit vectors of `ℝ³` are the first two vectors of an orthonormal basis. -/
theorem exists_orthonormalBasis_of_pair {T W : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1)
    (hW : ‖W‖ = 1) (hTW : inner ℝ T W = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), b 0 = T ∧ b 1 = W := by
  have hWT : inner ℝ W T = 0 := by rw [real_inner_comm]; exact hTW
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![T, W, 0]) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact hT
      · exact hW
    · rintro ⟨i, hi⟩ ⟨k, hk⟩ hik
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
      · exact absurd rfl hik
      · exact hTW
      · exact hWT
      · exact absurd rfl hik
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp), hb 1 (by simp)⟩

/-! ### The frame of a flat edge -/

/-- **A flat edge can be given any frame.**  Let the surface `F` have a flat edge at `c`, with
edge direction `T` and inward direction `W`, in the ball of radius `ρ`.  For all orthogonal unit
vectors `T'`, `W'` there is a smooth family of diffeomorphisms of `ℝ³`, ending at a
diffeomorphism that is the identity off the ball, after which the surface has a flat edge at
`c` with edge direction `T'` and inward direction `W'`, in the ball of radius `ρ / 8`; and in
the ball of radius `ρ / 4` the new surface lies in the plane through `c` spanned by `T'` and
`W'`. -/
theorem IsFlatEdge.exists_frame {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n} {c T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}
    (h : IsFlatEdge L F j c T W ρ) {T' W' : EuclideanSpace ℝ (Fin 3)} (hT' : ‖T'‖ = 1)
    (hW' : ‖W'‖ = 1) (hTW' : inner ℝ T' W' = 0) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      IsDiffeoFamily ψ ∧ (∀ x ∉ ball c ρ, ψ 1 x = x) ∧
      IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) j c T' W' (ρ / 8) ∧
      ∀ m : EuclideanSpace ℝ (Fin 3), inner ℝ m T' = 0 → inner ℝ m W' = 0 →
        ψ 1 '' F ∩ ball c (ρ / 4) ⊆ {x | inner ℝ m (x - c) = 0} := by
  have hρ := h.pos
  have hT'T' : inner ℝ T' T' = 1 := by rw [real_inner_self_eq_norm_sq, hT', one_pow]
  have hW'W' : inner ℝ W' W' = 1 := by rw [real_inner_self_eq_norm_sq, hW', one_pow]
  have hW'T' : inner ℝ W' T' = 0 := by rw [real_inner_comm]; exact hTW'
  obtain ⟨b', hb'0, hb'1⟩ := exists_orthonormalBasis_of_pair hT' hW' hTW'
  -- first move: an in-plane twist making the edge direction orthogonal to the target normal
  obtain ⟨α, hα⟩ := exists_cos_mul_add_sin_mul_eq_zero (inner ℝ T (b' 2)) (inner ℝ W (b' 2))
  obtain ⟨ψ₁, hψ₁, hfix₁, h₁, -⟩ := h.exists_inPlane_twist α
  set T₁ : EuclideanSpace ℝ (Fin 3) := Real.cos α • T + Real.sin α • W with hT₁
  set W₁ : EuclideanSpace ℝ (Fin 3) := -Real.sin α • T + Real.cos α • W with hW₁
  have hT₁n : inner ℝ (b' 2) T₁ = 0 := by
    rw [hT₁, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm T (b' 2), real_inner_comm W (b' 2)]
    exact hα
  -- the coordinates of the new edge direction in the target plane
  set x : ℝ := inner ℝ T' T₁ with hx
  set y : ℝ := inner ℝ W' T₁ with hy
  have hT₁xy : T₁ = x • T' + y • W' := by
    have hsum := b'.sum_repr' T₁
    rw [Fin.sum_univ_three, hb'0, hb'1, hT₁n, zero_smul, add_zero] at hsum
    exact hsum.symm
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h1 : inner ℝ T₁ T₁ = 1 := by rw [real_inner_self_eq_norm_sq, h₁.norm_T, one_pow]
    nth_rewrite 2 [hT₁xy] at h1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm T' T₁, real_inner_comm W' T₁] at h1
    linarith
  set W₂ : EuclideanSpace ℝ (Fin 3) := -y • T' + x • W' with hW₂
  have hW₂W₂ : inner ℝ W₂ W₂ = 1 := by
    rw [hW₂, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hT'T', hW'W', hTW',
      hW'T']
    linarith
  have hT₁W₂ : inner ℝ T₁ W₂ = 0 := by
    rw [hT₁xy, hW₂, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hT'T', hW'W', hTW',
      hW'T']
    ring
  -- second move: a roll about the edge bringing the inward direction to `W₂`
  obtain ⟨b₁, hb₁0, hb₁1⟩ := exists_orthonormalBasis_of_pair h₁.norm_T h₁.norm_W h₁.inner_TW
  set p : ℝ := inner ℝ W₁ W₂ with hp
  set q : ℝ := inner ℝ (b₁ 2) W₂ with hq
  have hW₂pq : W₂ = p • W₁ + q • b₁ 2 := by
    have hsum := b₁.sum_repr' W₂
    rw [Fin.sum_univ_three, hb₁0, hb₁1, hT₁W₂, zero_smul, zero_add] at hsum
    exact hsum.symm
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have h1 := hW₂W₂
    nth_rewrite 2 [hW₂pq] at h1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm W₁ W₂, real_inner_comm (b₁ 2) W₂] at h1
    linarith
  have hp1 : -1 ≤ p := by nlinarith [sq_nonneg q]
  have hp2 : p ≤ 1 := by nlinarith [sq_nonneg q]
  have hn₁ : ‖b₁ 2‖ = 1 := b₁.orthonormal.1 2
  have hn₁T : inner ℝ (b₁ 2) T₁ = 0 := by
    rw [← hb₁0]
    exact b₁.orthonormal.2 (by decide)
  have hn₁W : inner ℝ (b₁ 2) W₁ = 0 := by
    rw [← hb₁1]
    exact b₁.orthonormal.2 (by decide)
  obtain ⟨m, hm, hmT, hmW, hsm⟩ : ∃ m : EuclideanSpace ℝ (Fin 3), ‖m‖ = 1 ∧
      inner ℝ m T₁ = 0 ∧ inner ℝ m W₁ = 0 ∧ Real.sin (Real.arccos p) • m = q • b₁ 2 := by
    have hs : Real.sin (Real.arccos p) = |q| := by
      rw [Real.sin_arccos, show 1 - p ^ 2 = q ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_total 0 q with hq0 | hq0
    · exact ⟨b₁ 2, hn₁, hn₁T, hn₁W, by rw [hs, abs_of_nonneg hq0]⟩
    · refine ⟨-b₁ 2, by rw [norm_neg, hn₁], by rw [inner_neg_left, hn₁T, neg_zero],
        by rw [inner_neg_left, hn₁W, neg_zero], ?_⟩
      rw [hs, abs_of_nonpos hq0, smul_neg, neg_smul, neg_neg]
  obtain ⟨ψ₂, hψ₂, hfix₂, h₂, -⟩ :=
    h₁.exists_roll hm hmT hmW (Real.arccos_nonneg p) (Real.arccos_le_pi p)
  have hroll : Real.cos (Real.arccos p) • W₁ + Real.sin (Real.arccos p) • m = W₂ := by
    rw [Real.cos_arccos hp1 hp2, hsm, hW₂pq]
  rw [hroll] at h₂
  -- third move: an in-plane twist inside the target plane
  obtain ⟨γ, hcγ, hsγ⟩ := exists_cos_eq_sin_eq (x := x) (y := -y) (by rw [neg_sq]; exact hxy)
  obtain ⟨ψ₃, hψ₃, hfix₃, h₃, hplane⟩ := h₂.exists_inPlane_twist γ
  have hTfin : Real.cos γ • T₁ + Real.sin γ • W₂ = T' := by
    have e : x • (x • T' + y • W') + -y • (-y • T' + x • W') = (x ^ 2 + y ^ 2) • T' := by
      module
    rw [hcγ, hsγ, hT₁xy, hW₂, e, hxy, one_smul]
  have hWfin : -Real.sin γ • T₁ + Real.cos γ • W₂ = W' := by
    have e : - -y • (x • T' + y • W') + x • (-y • T' + x • W') = (x ^ 2 + y ^ 2) • W' := by
      module
    rw [hcγ, hsγ, hT₁xy, hW₂, e, hxy, one_smul]
  rw [hTfin, hWfin] at h₃
  -- the composition of the three moves
  have himg : ⇑(((ψ₁ 1).trans (ψ₂ 1)).trans (ψ₃ 1)) '' F = ψ₃ 1 '' (ψ₂ 1 '' (ψ₁ 1 '' F)) := by
    rw [image_image, image_image]
    rfl
  refine ⟨fun u => ((ψ₁ u).trans (ψ₂ u)).trans (ψ₃ u), (hψ₁.trans hψ₂).trans hψ₃,
    fun x hx => ?_, ?_, fun m' hm'T hm'W => ?_⟩
  · change ψ₃ 1 (ψ₂ 1 (ψ₁ 1 x)) = x
    have hx₂ : x ∉ ball c (ρ / 2) := fun hx' => hx (ball_subset_ball (by linarith) hx')
    have hx₃ : x ∉ ball c (ρ / 2 / 2) := fun hx' => hx (ball_subset_ball (by linarith) hx')
    rw [hfix₁ x hx, hfix₂ x hx₂, hfix₃ x hx₃]
  · rw [Link.mapDiffeo_trans, Link.mapDiffeo_trans, himg, show ρ / 8 = ρ / 2 / 2 / 2 by ring]
    exact h₃
  · rw [himg, show ρ / 4 = ρ / 2 / 2 by ring]
    refine hplane m' ?_ ?_
    · rw [hT₁xy, inner_add_right, real_inner_smul_right, real_inner_smul_right, hm'T, hm'W]
      ring
    · rw [hW₂, inner_add_right, real_inner_smul_right, real_inner_smul_right, hm'T, hm'W]
      ring

end Knot

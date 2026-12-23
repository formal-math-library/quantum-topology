/-
Twists of a flat edge: the in-plane twist and the roll about the edge.
-/
import Canon.Lemmas.Knot.RigidFamily

/-!
# Twists of a flat edge

Let the set `F` be a half-plane and the link `L` its edge in a ball about the point `c`
(`Knot.IsFlatEdge`).  A *twist* about `c` turns every sphere about `c` in a fixed plane through
`c` by an angle which depends smoothly on the radius: the full angle on the ball of half the
radius, the angle zero outside the ball.

## Main definitions and results

* `Knot.planeTwist`: the twist about a point in the plane of two orthonormal vectors, by an angle
  which is a smooth function of the square of the distance to the point.
* `Knot.exists_planeTwist_family`: a smooth family of twists with support in a ball.
* `Knot.IsFlatEdge.mapDiffeo_of_linear`: a flat edge under a diffeomorphism which is a linear
  isometry about the centre near the centre.
* `Knot.IsFlatEdge.exists_inPlane_twist`: the edge direction is turned in the plane of the
  half-plane.
* `Knot.IsFlatEdge.exists_roll`: the half-plane is rolled about its edge.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

open InnerProductGeometry

/-! ### Plane rotations and twists about a point -/

/-- A plane rotation does not change the inner product with a vector orthogonal to the plane. -/
theorem inner_planeRotation_of_inner_eq_zero {p q m : EuclideanSpace ℝ (Fin 3)}
    (hp : inner ℝ m p = 0)
    (hq : inner ℝ m q = 0) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ m (planeRotation p q θ x) = inner ℝ m x := by
  rw [planeRotation_apply]
  simp [inner_add_right, inner_sub_right, inner_smul_right, hp, hq]

/-- The component of a rotated vector along the second vector of the plane of the rotation. -/
theorem inner_right_planeRotation {p q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ = 1)
    (hpq : inner ℝ p q = 0) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : inner ℝ q (planeRotation p q θ x) =
      Real.sin θ * inner ℝ p x + Real.cos θ * inner ℝ q x := by
  have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hqp : inner ℝ q p = 0 := by rw [real_inner_comm, hpq]
  rw [planeRotation_apply]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, hqq, hqp]
  ring

/-- Rotating a smoothly moving point by a smoothly varying angle gives a smoothly moving
point. -/
theorem contDiff_planeRotation_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p q : EuclideanSpace ℝ (Fin 3)) {f : X → ℝ} {g : X → EuclideanSpace ℝ (Fin 3)}
        (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => planeRotation p q (f x) (g x) := by
  have h := (contDiff_planeRotation p q (n := ∞)).comp (hf.prodMk hg)
  exact h

/-- The twist about the point `c` in the plane of the orthonormal vectors `p`, `q`: each sphere
about `c` is turned in this plane by an angle which is a smooth function `θ` of the square of its
radius. -/
def planeTwist {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℝ p q = 0) (c : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ
        (Fin 3) where
  toFun x := c + planeRotation p q (θ (‖x - c‖ ^ 2)) (x - c)
  invFun x := c + planeRotation p q (-θ (‖x - c‖ ^ 2)) (x - c)
  left_inv x := by
    show c + planeRotation p q (-θ (‖c + planeRotation p q (θ (‖x - c‖ ^ 2)) (x - c) - c‖ ^ 2))
      (c + planeRotation p q (θ (‖x - c‖ ^ 2)) (x - c) - c) = x
    rw [add_sub_cancel_left, norm_planeRotation hp hq hpq, planeRotation_comp hp hq hpq,
      neg_add_cancel, planeRotation_zero]
    simp
  right_inv x := by
    show c + planeRotation p q (θ (‖c + planeRotation p q (-θ (‖x - c‖ ^ 2)) (x - c) - c‖ ^ 2))
      (c + planeRotation p q (-θ (‖x - c‖ ^ 2)) (x - c) - c) = x
    rw [add_sub_cancel_left, norm_planeRotation hp hq hpq, planeRotation_comp hp hq hpq,
      add_neg_cancel, planeRotation_zero]
    simp
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x - c := contDiff_id.sub
        contDiff_const
    exact contDiff_const.add (contDiff_planeRotation_comp p q (hθ.comp (h0.norm_sq ℝ)) h0)
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x - c := contDiff_id.sub
        contDiff_const
    exact contDiff_const.add (contDiff_planeRotation_comp p q (hθ.comp (h0.norm_sq ℝ)).neg h0)

/-- The value of a twist at a point. -/
theorem planeTwist_apply {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℝ p q = 0)
    (c : EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (x : EuclideanSpace ℝ (Fin 3))
        :
    planeTwist hp hq hpq c θ hθ x = c + planeRotation p q (θ (‖x - c‖ ^ 2)) (x - c) :=
  rfl

/-- A smooth family of twists about `c` in the plane of the orthonormal vectors `p`, `q` which
ends at a twist supported in the ball of radius `ρ`: it turns every sphere about `c` by an angle
between `0` and `α`, and the ball of radius `ρ / 2` by the angle `α`. -/
theorem exists_planeTwist_family {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℝ p q = 0) (c : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3), IsDiffeoFamily ψ ∧
        (∀ x ∉ ball c ρ, ψ 1 x = x) ∧
      (∀ x, ∃ s ∈ Icc (0 : ℝ) 1, ψ 1 x = c + planeRotation p q (α * s) (x - c)) ∧
      ∀ x ∈ ball c (ρ / 2), ψ 1 x = c + planeRotation p q α (x - c) := by
  have hd : 0 < ρ ^ 2 - (ρ / 2) ^ 2 := by nlinarith
  have hχ : ContDiff ℝ ∞ fun σ : ℝ =>
      Real.smoothTransition ((ρ ^ 2 - σ) / (ρ ^ 2 - (ρ / 2) ^ 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hθ : ∀ u : ℝ, ContDiff ℝ ∞ fun σ : ℝ =>
      u * α * Real.smoothTransition ((ρ ^ 2 - σ) / (ρ ^ 2 - (ρ / 2) ^ 2)) :=
    fun u => contDiff_const.mul hχ
  refine ⟨fun u => planeTwist hp hq hpq c _ (hθ u), ⟨?_, ?_⟩, fun x hx => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · show ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => c + planeRotation p q (z.1 * α *
      Real.smoothTransition ((ρ ^ 2 - ‖z.2 - c‖ ^ 2) / (ρ ^ 2 - (ρ / 2) ^ 2))) (z.2 - c)
    have h0 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 - c := contDiff_snd.sub
        contDiff_const
    exact contDiff_const.add (contDiff_planeRotation_comp p q
      ((contDiff_fst.mul contDiff_const).mul (hχ.comp (h0.norm_sq ℝ))) h0)
  · refine Diffeomorph.ext fun x => ?_
    rw [planeTwist_apply, zero_mul, zero_mul, planeRotation_zero]
    simp
  · have h1 : ρ ≤ ‖x - c‖ := by
      rw [mem_ball, dist_eq_norm, not_lt] at hx
      exact hx
    have h2 : Real.smoothTransition ((ρ ^ 2 - ‖x - c‖ ^ 2) / (ρ ^ 2 - (ρ / 2) ^ 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le)
    rw [planeTwist_apply, h2, mul_zero, planeRotation_zero]
    simp
  · exact ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, by
      rw [planeTwist_apply, one_mul]⟩
  · have h1 : ‖x - c‖ < ρ / 2 := by rwa [mem_ball, dist_eq_norm] at hx
    have h2 : Real.smoothTransition ((ρ ^ 2 - ‖x - c‖ ^ 2) / (ρ ^ 2 - (ρ / 2) ^ 2)) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ hd]
      nlinarith [norm_nonneg (x - c)]
    rw [planeTwist_apply, h2, one_mul, mul_one]

/-! ### The image of a flat edge -/

/-- The image of a set under a map `Φ` which keeps the distance to `c` and agrees with `f` in the
ball of radius `r` about `c`: if the set is `M` in a larger ball, and `f` carries the part of `M`
in the ball of radius `r` onto the part of `M'` in this ball, then the image is `M'` in the ball
of radius `r`. -/
theorem image_inter_ball_eq {Φ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {r ρ : ℝ} (hr : r ≤ ρ)
    (hnorm : ∀ x, ‖Φ x - c‖ = ‖x - c‖) (hf : ∀ x ∈ ball c r, Φ x = f x)
        {S M M' : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : S ∩ ball c ρ = M ∩ ball c ρ) (h1 : ∀ x ∈ M ∩ ball c r, f x ∈ M')
    (h2 : ∀ y ∈ M' ∩ ball c r, ∃ x ∈ M ∩ ball c r, f x = y) :
    Φ '' S ∩ ball c r = M' ∩ ball c r := by
  have hball : ∀ x, Φ x ∈ ball c r ↔ x ∈ ball c r := fun x => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, hnorm]
  have hsub : ball c r ⊆ ball c ρ := ball_subset_ball hr
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxb : x ∈ ball c r := (hball x).1 hy
    have hxM : x ∈ M := ((Set.ext_iff.1 hS x).1 ⟨hx, hsub hxb⟩).1
    refine ⟨?_, hy⟩
    rw [hf x hxb]
    exact h1 x ⟨hxM, hxb⟩
  · rintro ⟨hyM, hy⟩
    obtain ⟨x, ⟨hxM, hxb⟩, rfl⟩ := h2 y ⟨hyM, hy⟩
    have hxS : x ∈ S := ((Set.ext_iff.1 hS x).2 ⟨hxM, hsub hxb⟩).1
    exact ⟨⟨x, hxS, hf x hxb⟩, hy⟩

/-- A flat edge is carried to a flat edge of half the radius by a diffeomorphism which keeps the
distance to the centre and which, in the ball of half the radius, is a linear isometry `R` about
the centre: the new frame is the image of the old one under `R`. -/
theorem IsFlatEdge.mapDiffeo_of_linear {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}
    {c T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (h : IsFlatEdge L F j c T W ρ)
        (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)))
        (hnorm : ∀ x, ‖Φ x - c‖ = ‖x - c‖)
    (hR : ∀ x ∈ ball c (ρ / 2), Φ x = c + R (x - c))
    (hRi : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y) :
    IsFlatEdge (L.mapDiffeo Φ) (Φ '' F) j c (R T) (R W) (ρ / 2) := by
  have hρ := h.pos
  have hRn : ∀ x, ‖R x‖ = ‖x‖ := fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hRi]
  have hfb : ∀ x, c + R (x - c) ∈ ball c (ρ / 2) ↔ x ∈ ball c (ρ / 2) := fun x => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, hRn]
  refine ⟨half_pos hρ, by rw [hRn, h.norm_T], by rw [hRn, h.norm_W], by rw [hRi, h.inner_TW],
    ?_, ?_, ?_⟩
  · refine image_inter_ball_eq (by linarith) hnorm hR h.surface ?_ ?_
    · rintro x ⟨⟨a, b, ha, rfl⟩, -⟩
      refine ⟨a, b, ha, ?_⟩
      have e : c + a • W + b • T - c = a • W + b • T := by abel
      rw [e, map_add, map_smul, map_smul, add_assoc]
    · rintro y ⟨⟨a, b, ha, rfl⟩, hy⟩
      have e : c + a • W + b • T - c = a • W + b • T := by abel
      have e' : c + R (c + a • W + b • T - c) = c + a • R W + b • R T := by
        rw [e, map_add, map_smul, map_smul, add_assoc]
      refine ⟨c + a • W + b • T, ⟨⟨a, b, ha, rfl⟩, ?_⟩, e'⟩
      rw [← hfb, e']
      exact hy
  · rw [Link.carrier_mapDiffeo]
    refine image_inter_ball_eq (by linarith) hnorm hR h.carrier ?_ ?_
    · rintro x ⟨⟨b, rfl⟩, -⟩
      exact ⟨b, by rw [add_sub_cancel_left, map_smul]⟩
    · rintro y ⟨⟨b, rfl⟩, hy⟩
      have e' : c + R (c + b • T - c) = c + b • R T := by rw [add_sub_cancel_left, map_smul]
      refine ⟨c + b • T, ⟨⟨b, rfl⟩, ?_⟩, e'⟩
      rw [← hfb, e']
      exact hy
  · obtain ⟨t₀, κ, hκ, hc, hd⟩ := h.through
    have hcb : c ∈ ball c (ρ / 2) := mem_ball_self (half_pos hρ)
    refine ⟨t₀, κ, hκ, ?_, ?_⟩
    · show Φ (L j t₀) = c
      rw [hc, hR c hcb, sub_self, map_zero, add_zero]
    · have hLd : DifferentiableAt ℝ (L j) t₀ :=
        ((contMDiff_iff_contDiff.1 (L.contMDiff j)).differentiable (by simp)).differentiableAt
      have hL : HasDerivAt (L j) (κ • T) t₀ := by
        rw [← hd]
        exact hLd.hasDerivAt
      have hev : ∀ᶠ t in nhds t₀, L j t ∈ ball c (ρ / 2) :=
        hLd.continuousAt.preimage_mem_nhds (by rw [hc]; exact ball_mem_nhds c (half_pos hρ))
      have heq : (L.mapDiffeo Φ) j =ᶠ[nhds t₀] fun t => c + R (L j t - c) := by
        filter_upwards [hev] with t ht
        exact hR _ ht
      have hd' : HasDerivAt (fun t => c + R (L j t - c)) (R (κ • T)) t₀ := by
        have h1 := R.hasFDerivAt.comp_hasDerivAt t₀ (hL.sub_const c)
        exact h1.const_add c
      rw [heq.deriv_eq, hd'.deriv, map_smul]

/-! ### Twists of a flat edge -/

/-- In-plane twist: the edge direction is turned by the angle `α` in the plane of the
half-plane; in the ball the surface stays in that plane. -/
theorem IsFlatEdge.exists_inPlane_twist {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}
    {c T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (h : IsFlatEdge L F j c T W ρ) (α : ℝ) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3), IsDiffeoFamily ψ ∧
        (∀ x ∉ ball c ρ, ψ 1 x = x) ∧
      IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) j c (Real.cos α • T + Real.sin α • W)
        (-Real.sin α • T + Real.cos α • W) (ρ / 2) ∧
      ∀ m : EuclideanSpace ℝ (Fin 3), inner ℝ m T = 0 → inner ℝ m W = 0 →
        ψ 1 '' F ∩ ball c ρ ⊆ {x | inner ℝ m (x - c) = 0} := by
  obtain ⟨ψ, hψ, hout, hang, hin⟩ :=
    exists_planeTwist_family h.norm_T h.norm_W h.inner_TW c h.pos α
  have hnorm : ∀ x, ‖ψ 1 x - c‖ = ‖x - c‖ := fun x => by
    obtain ⟨s, -, hs⟩ := hang x
    rw [hs, add_sub_cancel_left, norm_planeRotation h.norm_T h.norm_W h.inner_TW]
  refine ⟨ψ, hψ, hout, ?_, ?_⟩
  · have h3 := h.mapDiffeo_of_linear (ψ 1) (planeRotation T W α) hnorm hin
      (inner_planeRotation h.norm_T h.norm_W h.inner_TW α)
    rw [planeRotation_left h.norm_T h.inner_TW, planeRotation_right h.norm_W h.inner_TW] at h3
    exact h3
  · rintro m hmT hmW y ⟨⟨x, hxF, rfl⟩, hyb⟩
    have hxb : x ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm] at hyb ⊢
      rwa [hnorm] at hyb
    obtain ⟨a, b, -, rfl⟩ : x ∈ halfPlane c T W := ((Set.ext_iff.1 h.surface x).1 ⟨hxF, hxb⟩).1
    obtain ⟨s, -, hs⟩ := hang (c + a • W + b • T)
    have e : c + a • W + b • T - c = a • W + b • T := by abel
    show inner ℝ m (ψ 1 (c + a • W + b • T) - c) = 0
    rw [hs, add_sub_cancel_left, inner_planeRotation_of_inner_eq_zero hmT hmW, e, inner_add_right,
      inner_smul_right, inner_smul_right, hmT, hmW, mul_zero, mul_zero, add_zero]

/-- Roll about the edge: the inward direction is turned by the angle `β ∈ [0, π]` towards the
unit normal `m`; in the ball the surface stays in the half-space on the side of `m`. -/
theorem IsFlatEdge.exists_roll {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}
    {c T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (h : IsFlatEdge L F j c T W ρ)
        {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1)
    (hmT : inner ℝ m T = 0) (hmW : inner ℝ m W = 0) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3), IsDiffeoFamily ψ ∧
        (∀ x ∉ ball c ρ, ψ 1 x = x) ∧
      IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) j c T (Real.cos β • W + Real.sin β • m)
        (ρ / 2) ∧
      ψ 1 '' F ∩ ball c ρ ⊆ {x | 0 ≤ inner ℝ m (x - c)} := by
  have hWm : inner ℝ W m = 0 := by rw [real_inner_comm, hmW]
  have hWT : inner ℝ W T = 0 := by rw [real_inner_comm, h.inner_TW]
  have hWW : inner ℝ W W = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_W, one_pow]
  obtain ⟨ψ, hψ, hout, hang, hin⟩ := exists_planeTwist_family h.norm_W hm hWm c h.pos β
  have hnorm : ∀ x, ‖ψ 1 x - c‖ = ‖x - c‖ := fun x => by
    obtain ⟨s, -, hs⟩ := hang x
    rw [hs, add_sub_cancel_left, norm_planeRotation h.norm_W hm hWm]
  refine ⟨ψ, hψ, hout, ?_, ?_⟩
  · have h3 := h.mapDiffeo_of_linear (ψ 1) (planeRotation W m β) hnorm hin
      (inner_planeRotation h.norm_W hm hWm β)
    rw [planeRotation_of_inner_eq_zero hWT hmT, planeRotation_left h.norm_W hWm] at h3
    exact h3
  · rintro y ⟨⟨x, hxF, rfl⟩, hyb⟩
    have hxb : x ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm] at hyb ⊢
      rwa [hnorm] at hyb
    obtain ⟨a, b, ha, rfl⟩ : x ∈ halfPlane c T W := ((Set.ext_iff.1 h.surface x).1 ⟨hxF, hxb⟩).1
    obtain ⟨s, hs01, hs⟩ := hang (c + a • W + b • T)
    have e : c + a • W + b • T - c = a • W + b • T := by abel
    have hsin : 0 ≤ Real.sin (β * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hβ0 hs01.1)
        (le_trans (mul_le_of_le_one_right hβ0 hs01.2) hβ)
    show 0 ≤ inner ℝ m (ψ 1 (c + a • W + b • T) - c)
    rw [hs, add_sub_cancel_left, inner_right_planeRotation hm hWm, e, inner_add_right,
      inner_smul_right, inner_smul_right, hWW, hWT, inner_add_right, inner_smul_right,
      inner_smul_right, hmW, hmT, mul_one, mul_zero, mul_zero, add_zero, add_zero, mul_zero,
      add_zero]
    exact mul_nonneg hsin ha

end Knot

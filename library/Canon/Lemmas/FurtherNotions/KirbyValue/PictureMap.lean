/-
Maps of space carry pictures of framed links to pictures.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Cube
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition

/-!
# Maps of pictures

Smooth maps of space are read in the cube in which pictures are drawn.  When a map carries the
points of one picture to those of another, then the ribbons of the second picture are the images of
those of the first.

## Main definitions

* `FurtherNotions.RelativeHandlebody.inCube h h' θ`: the map `θ` of space, read in the cube.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.picture_fst_eq_map`: the ribbons of a picture are the
  images of those of another one.
-/

open Set Function RibbonGraphB CategoryTheory
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {h h' : ℝ} {θ θ' : Space → Space}

/-- The map `θ` of space, read in the cube: before it the cube shows a slab of height `h`, and
after it a slab of height `h'`. -/
def inCube (h h' : ℝ) (θ : Space → Space) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toCube h' (θ (fromCube h q))

/-- Read in the cube, a map of space carries the picture of a point to the picture of its image. -/
theorem inCube_toCube (hh : 0 < h) (h' : ℝ) (θ : Space → Space) (p : Space) :
    inCube h h' θ (toCube h p) = toCube h' (θ p) := by
  rw [inCube, fromCube_toCube hh]

/-- Read in the cube, a smooth map of space is differentiable. -/
theorem differentiableAt_inCube (h h' : ℝ) (hθ : ContDiff ℝ ∞ θ) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ column) : DifferentiableAt ℝ (inCube h h' θ) q :=
  (((contDiff_toCube h').comp hθ).contDiffAt.comp q
    ((contDiffOn_fromCube h).contDiffAt (isOpen_column.mem_nhds hq))).differentiableAt (by simp)

/-- The differential of a map of space, read in the cube. -/
theorem fderiv_inCube (hh : 0 < h) (h' : ℝ) (hθ : ContDiff ℝ ∞ θ) (p w : Space) :
    fderiv ℝ (inCube h h' θ) (toCube h p) (fderiv ℝ (toCube h) p w) =
      fderiv ℝ (toCube h') (θ p) (fderiv ℝ θ p w) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h3 := fderiv_comp p (differentiableAt_inCube h h' hθ (toCube_mem_column h p))
    ((contDiff_toCube h).differentiable hn p)
  rw [show inCube h h' θ ∘ toCube h = toCube h' ∘ θ from funext (inCube_toCube hh h' θ),
    fderiv_comp p ((contDiff_toCube h').differentiable hn _) (hθ.differentiable hn p)] at h3
  exact (DFunLike.congr_fun h3 w).symm

/-- Read in the cube, an injective map of space is injective. -/
theorem injOn_inCube (hh : 0 < h) (hh' : 0 < h') (hθ : Injective θ) :
    InjOn (inCube h h' θ) column := fun q hq q' hq' e => by
  have e' := congrArg (fromCube h') e
  rw [inCube, inCube, fromCube_toCube hh', fromCube_toCube hh'] at e'
  rw [← toCube_fromCube hh hq, hθ e', toCube_fromCube hh hq']

/-- Read in the cube, a smooth map of space with a smooth left inverse has injective
differentials. -/
theorem injective_fderiv_inCube (hh : 0 < h) (hh' : 0 < h') (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ContDiff ℝ ∞ θ') (hl : LeftInverse θ' θ) {q : ℝ × ℝ × ℝ} (hq : q ∈ column) :
    Injective (fderiv ℝ (inCube h h' θ) q) := by
  have e : inCube h' h θ' ∘ inCube h h' θ =ᶠ[𝓝 q] id := by
    filter_upwards [isOpen_column.mem_nhds hq] with x hx
    rw [comp_apply, inCube, inCube, fromCube_toCube hh', hl, toCube_fromCube hh hx, id]
  have h1 := fderiv_comp q (differentiableAt_inCube h' h hθ' (toCube_mem_column h' _))
    (differentiableAt_inCube h h' hθ hq)
  rw [e.fderiv_eq, fderiv_id] at h1
  exact LeftInverse.injective fun v => (DFunLike.congr_fun h1 v).symm

/-- The square of a coupon lies in the ball bounded by its sphere. -/
theorem norm_couponSquare_le {r : ℝ} (hr : 0 ≤ r) (e : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ‖couponSquare r e q‖ ≤ r := by
  have h1 : (2 * q.2 - 1) ^ 2 ≤ 1 := by nlinarith [hq.2.1, hq.2.2]
  have h2 := Real.sin_sq_add_cos_sq ((2 * q.1 - 1) * (Real.pi / 4))
  have h3 := mul_le_mul_of_nonneg_right h1
    (sq_nonneg (r * Real.cos ((2 * q.1 - 1) * (Real.pi / 4))))
  refine (sq_le_sq₀ (norm_nonneg _) hr).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  cases e <;> simp only [couponSquare, mirror] <;> simp <;> linear_combination h3 + r ^ 2 * h2

namespace OneHandlebody

/-- **Maps of pictures.**  A smooth map of space carries the points of one picture to those of
another.  Then the ribbons of the second picture are the images of those of the first. -/
theorem picture_fst_eq_map {s t : ℕ} {V V' : OneHandlebody s t} {ρ ρ' : AttachingMap → Bool → ℝ}
    {n n' : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n' → ℝ × ℝ → V'.region.Front}
    {C : Type*} [Category C] (X : C) (u u' : AttachingMap → Bool → Arrow C) (hθ : ContDiff ℝ ∞ θ)
    (h1 : ∀ {p τ ν}, V.IsPicturePoint ρ g p τ ν →
      V'.IsPicturePoint ρ' g' (θ p) (fderiv ℝ θ p τ) (fderiv ℝ θ p ν))
    (h2 : ∀ {p τ ν}, V'.IsPicturePoint ρ' g' p τ ν → ∃ p' τ' ν', V.IsPicturePoint ρ g p' τ' ν' ∧
      θ p' = p ∧ fderiv ℝ θ p' τ' = τ ∧ fderiv ℝ θ p' ν' = ν) :
    (V'.picture ρ' g' X u').1 =
      ((V.picture ρ g X u).map (inCube V.height V'.height θ)).1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, _, _, hp, a, ha, b, hb, k, rfl⟩
    obtain ⟨p, τ, ν, hq, rfl, rfl, rfl⟩ := h2 hp
    refine ⟨_, ⟨p, τ, ν, hq, a, ha, b, hb, k, rfl⟩, ?_⟩
    simp only [inCube_toCube V.height_pos, map_add, map_smul, fderiv_inCube V.height_pos _ hθ]
  · rintro _ ⟨_, ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩, rfl⟩
    refine ⟨_, _, _, h1 hp, a, ha, b, hb, k, ?_⟩
    simp only [inCube_toCube V.height_pos, map_add, map_smul, fderiv_inCube V.height_pos _ hθ]

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end

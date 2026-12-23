/-
Radial maps of the half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceModelMap

/-!
# Radial maps of the half-space

A radial map moves every point of the half-space on its ray to a distance from the origin that
depends only on the old distance.

## Main definitions and results

* `Published3.HalfSpace.radial c`: the radial map with the new distance `c ‖x‖`.
* `Published3.HalfSpace.isLocalDiffeomorphAt_radial`: it is a local diffeomorphism if `c` is a
  diffeomorphism between open sets of positive numbers.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.HalfSpace

open Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {c c' : ℝ → ℝ} {x : EuclideanHalfSpace n}

/-- The point on the ray of `x` at the distance `c ‖x‖` from the origin. -/
def radial (c : ℝ → ℝ) (x : EuclideanHalfSpace n) : EuclideanHalfSpace n :=
  (𝓡∂ n).symm ((c ‖x.1‖ / ‖x.1‖) • x.1)

theorem val_radial (h : 0 ≤ c ‖x.1‖) : (radial c x).1 = (c ‖x.1‖ / ‖x.1‖) • x.1 :=
  val_symm (mul_nonneg (div_nonneg h (norm_nonneg _)) x.2)

/-- The new distance. -/
theorem norm_radial (hx : 0 < ‖x.1‖) (h : 0 ≤ c ‖x.1‖) : ‖(radial c x).1‖ = c ‖x.1‖ := by
  rw [val_radial h, norm_smul, Real.norm_of_nonneg (div_nonneg h hx.le), div_mul_cancel₀ _ hx.ne']

/-- Radial maps with inverse distances are inverse. -/
theorem radial_radial (hx : 0 < ‖x.1‖) (h : 0 < c ‖x.1‖) (h' : c' (c ‖x.1‖) = ‖x.1‖) :
    radial c' (radial c x) = x := by
  have hn := norm_radial hx h.le
  refine Subtype.ext ?_
  rw [val_radial (by rw [hn, h']; exact hx.le), hn, h', val_radial h.le, smul_smul,
    div_mul_div_cancel₀ h.ne', div_self hx.ne', one_smul]

/-- A radial map is smooth where its distance is. -/
theorem contMDiffOn_radial {U : Set ℝ} (hU : ∀ r ∈ U, 0 < r) (hc : ContDiffOn ℝ ∞ c U)
    (hp : ∀ r ∈ U, 0 ≤ c r) :
    ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ (radial c) {x : EuclideanHalfSpace n | ‖x.1‖ ∈ U} := by
  have h1 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => (c ‖y‖ / ‖y‖) • y)
      {y | ‖y‖ ∈ U} := by
    have h2 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) {y | ‖y‖ ∈ U} :=
      fun y hy => (contDiffAt_norm ℝ (norm_pos_iff.1 (hU _ hy))).contDiffWithinAt
    exact ((hc.comp h2 fun y hy => hy).div h2 fun y hy => (hU _ hy).ne').smul contDiffOn_id
  refine contMDiffOn_symm_comp (p := fun x : EuclideanHalfSpace n => (c ‖x.1‖ / ‖x.1‖) • x.1)
    (h1.contMDiffOn.comp ((𝓡∂ n).contMDiff.contMDiffOn) fun x hx => hx) fun x hx =>
      mul_nonneg (div_nonneg (hp _ hx) (norm_nonneg _)) x.2

/-- **Radial maps are local diffeomorphisms** if their distances are diffeomorphisms between open
sets of positive numbers. -/
theorem isLocalDiffeomorphAt_radial {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hUp : ∀ r ∈ U, 0 < r) (hVp : ∀ r ∈ V, 0 < r) (hc : ContDiffOn ℝ ∞ c U)
    (hc' : ContDiffOn ℝ ∞ c' V) (hm : MapsTo c U V) (hm' : MapsTo c' V U) (hl : LeftInvOn c' c U)
    (hr : RightInvOn c' c V) (hx : ‖x.1‖ ∈ U) :
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ (radial c) x := by
  have hcont : Continuous fun x : EuclideanHalfSpace n => ‖x.1‖ := continuous_subtype_val.norm
  exact ⟨{  toFun := radial c
            invFun := radial c'
            source := {x | ‖x.1‖ ∈ U}
            target := {x | ‖x.1‖ ∈ V}
            map_source' := fun y hy => by
              rw [mem_ofPred_eq, norm_radial (hUp _ hy) (hVp _ (hm hy)).le]
              exact hm hy
            map_target' := fun y hy => by
              rw [mem_ofPred_eq, norm_radial (hVp _ hy) (hUp _ (hm' hy)).le]
              exact hm' hy
            left_inv' := fun y hy => radial_radial (hUp _ hy) (hVp _ (hm hy)) (hl hy)
            right_inv' := fun y hy => radial_radial (hVp _ hy) (hUp _ (hm' hy)) (hr hy)
            open_source := hU.preimage hcont
            open_target := hV.preimage hcont
            contMDiffOn_toFun := contMDiffOn_radial hUp hc fun r h => (hVp _ (hm h)).le
            contMDiffOn_invFun := contMDiffOn_radial hVp hc' fun r h => (hUp _ (hm' h)).le },
    hx, fun _ _ => rfl⟩

end Published3.HalfSpace

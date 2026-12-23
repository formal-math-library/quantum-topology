/-
Smooth families of diffeomorphisms of the closed four-ball, seen from space-time.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.SpaceModel

/-!
# Motions of the ball

A motion over parameters `P` is a smooth family of diffeomorphisms of `ℝ⁴` that keep the closed
unit ball.  After the model of space-time it gives a family of maps of space-time onto the ball
less a moving point of the sphere: local diffeomorphisms below time `0`, onto the sphere above.

## Main definitions and results

* `Lasagna.GlTwo.BallMotion P`, `BallMotion.still`: motions and the constant one.
* `BallMotion.spaceMap`: a motion seen from space-time.
* `BallMotion.timeOf`: the place in space-time of a moving point of the open ball.
-/

open scoped ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A smooth family of diffeomorphisms of `ℝ⁴` that keep the closed unit ball. -/
structure BallMotion (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The maps. -/
  toFun : P → E4 → E4
  /-- The inverse maps. -/
  inv : P → E4 → E4
  /-- The maps are smooth together. -/
  contDiff' : ContDiff ℝ ∞ (uncurry toFun)
  /-- So are the inverse maps. -/
  inv_contDiff' : ContDiff ℝ ∞ (uncurry inv)
  /-- They are inverse on the left. -/
  inv_apply' : ∀ p y, inv p (toFun p y) = y
  /-- They are inverse on the right. -/
  apply_inv' : ∀ p y, toFun p (inv p y) = y
  /-- They keep the ball. -/
  image_closedBall' : ∀ p, toFun p '' closedBall 0 1 = closedBall 0 1

namespace BallMotion

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The motion that does not move. -/
def still : BallMotion P where
  toFun _ y := y
  inv _ y := y
  contDiff' := contDiff_snd
  inv_contDiff' := contDiff_snd
  inv_apply' _ _ := rfl
  apply_inv' _ _ := rfl
  image_closedBall' _ := image_id' _

variable (Φ : BallMotion P) (p : P)

theorem contDiff_apply : ContDiff ℝ ∞ (Φ.toFun p) :=
  Φ.contDiff'.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_inv_apply : ContDiff ℝ ∞ (Φ.inv p) :=
  Φ.inv_contDiff'.comp (contDiff_const.prodMk contDiff_id)

/-- The map at a parameter as a homeomorphism. -/
def homeomorph : E4 ≃ₜ E4 where
  toFun := Φ.toFun p
  invFun := Φ.inv p
  left_inv := Φ.inv_apply' p
  right_inv := Φ.apply_inv' p
  continuous_toFun := (Φ.contDiff_apply p).continuous
  continuous_invFun := (Φ.contDiff_inv_apply p).continuous

/-- The spheres go to the spheres. -/
theorem norm_eq_one_iff (y : E4) : ‖Φ.toFun p y‖ = 1 ↔ ‖y‖ = 1 := by
  have h := (Φ.homeomorph p).image_frontier (closedBall 0 1)
  rw [show (Φ.homeomorph p : E4 → E4) '' closedBall 0 1 = closedBall 0 1 from Φ.image_closedBall' p,
    frontier_closedBall _ one_ne_zero] at h
  have h' := (Φ.homeomorph p).injective.mem_set_image (s := sphere (0 : E4) 1) (a := y)
  rw [h, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm] at h'
  exact h'

/-- The closed balls go to the closed balls. -/
theorem norm_le_one_iff (y : E4) : ‖Φ.toFun p y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  have h := (Φ.homeomorph p).injective.mem_set_image (s := closedBall (0 : E4) 1) (a := y)
  rw [show (Φ.homeomorph p : E4 → E4) '' closedBall 0 1 = closedBall 0 1 from Φ.image_closedBall' p,
    mem_closedBall_zero_iff, mem_closedBall_zero_iff] at h
  exact h

theorem norm_inv_lt_one {y : E4} (hy : ‖y‖ < 1) : ‖Φ.inv p y‖ < 1 := by
  have h1 := (Φ.norm_le_one_iff p (Φ.inv p y)).1 (by rw [Φ.apply_inv']; exact hy.le)
  refine h1.lt_of_ne fun h => hy.ne ?_
  have h2 := (Φ.norm_eq_one_iff p (Φ.inv p y)).2 h
  rwa [Φ.apply_inv'] at h2

/-- The differentials are bijective. -/
theorem bijective_fderiv (y : E4) : Bijective (fderiv ℝ (Φ.toFun p) y) := by
  have hinj : Injective (fderiv ℝ (Φ.toFun p) y) := fun v w h => by
    have e : Φ.inv p ∘ Φ.toFun p = id := funext (Φ.inv_apply' p)
    have h' := fderiv_comp y ((Φ.contDiff_inv_apply p).differentiable (by simp) _)
      ((Φ.contDiff_apply p).differentiable (by simp) y)
    rw [e, fderiv_id] at h'
    have h'' := congrArg (fderiv ℝ (Φ.inv p) (Φ.toFun p y)) h
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h'] at h''
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (Φ.toFun p) y).toLinearMap) rfl).1 hinj⟩

/-- The motion seen from space-time. -/
def spaceMap (q : P × (R3 × ℝ)) : E4 := Φ.toFun q.1 (spaceToBall q.2)

theorem contDiff_spaceMap : ContDiff ℝ ∞ Φ.spaceMap :=
  Φ.contDiff'.comp (contDiff_fst.prodMk (contDiff_spaceToBall.comp contDiff_snd))

theorem norm_spaceMap_le_one (z : R3 × ℝ) : ‖Φ.spaceMap (p, z)‖ ≤ 1 :=
  (Φ.norm_le_one_iff p _).2 (norm_spaceToBall_le_one z)

theorem norm_spaceMap_eq_one {z : R3 × ℝ} (hz : 0 ≤ z.2) : ‖Φ.spaceMap (p, z)‖ = 1 :=
  (Φ.norm_eq_one_iff p _).2 (norm_spaceToBall_eq_one hz)

theorem norm_spaceMap_lt_one_iff (z : R3 × ℝ) : ‖Φ.spaceMap (p, z)‖ < 1 ↔ z.2 < 0 :=
  ⟨fun h => not_le.1 fun hz => h.ne (Φ.norm_spaceMap_eq_one p hz),
    fun hz => (Φ.norm_spaceMap_le_one p z).lt_of_ne fun h =>
      (norm_spaceToBall_lt_one hz).ne ((Φ.norm_eq_one_iff p _).1 h)⟩

theorem hasFDerivAt_spaceMap (z : R3 × ℝ) :
    HasFDerivAt (fun w => Φ.spaceMap (p, w))
      ((fderiv ℝ (Φ.toFun p) (spaceToBall z)).comp (fderiv ℝ spaceToBall z)) z :=
  (((Φ.contDiff_apply p).differentiable (by simp)) _).hasFDerivAt.comp z
    ((contDiff_spaceToBall.differentiable (by simp)) z).hasFDerivAt

/-- Below `0` the motion seen from space-time is a local diffeomorphism. -/
theorem bijective_fderiv_spaceMap {z : R3 × ℝ} (hz : z.2 < 0) :
    Bijective (fderiv ℝ (fun w => Φ.spaceMap (p, w)) z) := by
  rw [(Φ.hasFDerivAt_spaceMap p z).fderiv]
  exact (Φ.bijective_fderiv p _).comp (bijective_fderiv_spaceToBall hz)

/-- The place in space-time of the moving point `y`. -/
def timeOf (y : E4) : R3 × ℝ := ballToSpace (Φ.inv p y)

theorem timeOf_spec {y : E4} (hy : ‖y‖ < 1) :
    (Φ.timeOf p y).2 < 0 ∧ Φ.spaceMap (p, Φ.timeOf p y) = y := by
  obtain ⟨h1, h2⟩ := ballToSpace_spec (Φ.norm_inv_lt_one p hy)
  refine ⟨h1, ?_⟩
  show Φ.toFun p (spaceToBall (ballToSpace (Φ.inv p y))) = y
  rw [h2, Φ.apply_inv']

/-- A point over `y` below `0` is its place. -/
theorem eq_timeOf {z : R3 × ℝ} (hz : z.2 < 0) {y : E4} (h : Φ.spaceMap (p, z) = y) :
    z = Φ.timeOf p y := by
  have hy : ‖y‖ < 1 := h ▸ (Φ.norm_spaceMap_lt_one_iff p z).2 hz
  obtain ⟨h1, h2⟩ := Φ.timeOf_spec p hy
  exact injOn_spaceToBall hz h1
    ((Φ.homeomorph p).injective (h.trans h2.symm))

/-- Locally in the parameter, far away in space-time the motion is in a given neighbourhood of
the image of the pole. -/
theorem exists_far (p₀ : P) {W : Set E4} (hW : W ∈ 𝓝 (Φ.toFun p₀ Pole.pole)) :
    ∃ U ∈ 𝓝 p₀, ∃ R, ∀ p ∈ U, ∀ z : R3 × ℝ, R ≤ ‖z.1‖ ∨ z.2 ≤ -R → Φ.spaceMap (p, z) ∈ W := by
  have hc : ContinuousAt (uncurry Φ.toFun) (p₀, (Pole.pole : E4)) := Φ.contDiff'.continuous.continuousAt
  have hW' : W ∈ 𝓝 (uncurry Φ.toFun (p₀, (Pole.pole : E4))) := hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hc.preimage_mem_nhds hW')
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨R, hR⟩ := exists_dist_spaceToBall_lt hε
  exact ⟨U, hU, R, fun p hp z hz => hUV (a := (p, spaceToBall z)) ⟨hp, hεV (hR z hz)⟩⟩

end BallMotion

end Lasagna.GlTwo

end

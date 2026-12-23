/-
Views of the four-ball from space-time.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Motion
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic

/-!
# Views of the ball

A view over parameters `P` is a smooth family of maps of space-time into the closed unit ball:
diffeomorphisms onto the open ball below time `0`, above it a diffeomorphism of the sphere after
the direction of a point of space, and near the image of the pole far away.  A motion of the ball
whose restrictions to the sphere are positive diffeomorphisms gives one.

## Main definitions and results

* `Lasagna.GlTwo.BallView P`: the structure.
* `BallView.exists_horizontal`: above `0` the tangent spaces of the sphere are reached.
* `Lasagna.GlTwo.BallMotion.toView`: the view of a motion.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A smooth family of views of the ball from space-time. -/
structure BallView (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The maps. -/
  toFun : P × (R3 × ℝ) → E4
  /-- They are smooth together. -/
  contDiff' : ContDiff ℝ ∞ toFun
  /-- How the sphere is seen from space. -/
  output : P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- These diffeomorphisms keep the orientation. -/
  output_preserves' : ∀ p,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (output p)
  /-- They move smoothly. -/
  output_contMDiff' : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => output q.1 q.2
  /-- So do their inverses. -/
  output_symm_contMDiff' : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
    fun q : P × S3 => (output q.1).symm q.2
  /-- At nonnegative times they are the diffeomorphism after the direction. -/
  top' : ∀ p (z : R3 × ℝ), 0 ≤ z.2 → toFun (p, z) = (output p (skyPoint z.1) : E4)
  /-- There the horizontal differentials are injective. -/
  injective_horizontal' : ∀ p (z : R3 × ℝ), 0 ≤ z.2 →
    Injective fun a : R3 => fderiv ℝ (fun u => toFun (p, u)) z (a, 0)
  /-- Negative times go to the open ball. -/
  norm_lt' : ∀ p (z : R3 × ℝ), z.2 < 0 → ‖toFun (p, z)‖ < 1
  /-- There the differentials are bijective. -/
  bijective' : ∀ p (z : R3 × ℝ), z.2 < 0 → Bijective (fderiv ℝ (fun u => toFun (p, u)) z)
  /-- The place in space-time of a point of the open ball. -/
  place : P × E4 → R3 × ℝ
  /-- It is smooth. -/
  place_contDiffOn' : ContDiffOn ℝ ∞ place (univ ×ˢ ball 0 1)
  /-- It is over the point, below `0`. -/
  place_spec' : ∀ p (y : E4), ‖y‖ < 1 → (place (p, y)).2 < 0 ∧ toFun (p, place (p, y)) = y
  /-- It is the only such point. -/
  place_apply' : ∀ p (z : R3 × ℝ), z.2 < 0 → place (p, toFun (p, z)) = z
  /-- Locally in the parameter, far away the maps are near the image of the pole. -/
  far' : ∀ p₀, ∀ W ∈ 𝓝 (output p₀ Pole.pole : E4), ∃ U ∈ 𝓝 p₀, ∃ R,
    ∀ p ∈ U, ∀ z : R3 × ℝ, R ≤ ‖z.1‖ ∨ z.2 ≤ -R → toFun (p, z) ∈ W

namespace BallView

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : BallView P) (p : P)

theorem norm_eq_one {z : R3 × ℝ} (hz : 0 ≤ z.2) : ‖V.toFun (p, z)‖ = 1 := by
  rw [V.top' p z hz]
  exact mem_sphere_zero_iff_norm.1 (V.output p (skyPoint z.1)).2

theorem norm_lt_one_iff (z : R3 × ℝ) : ‖V.toFun (p, z)‖ < 1 ↔ z.2 < 0 :=
  ⟨fun h => not_le.1 fun hz => h.ne (V.norm_eq_one p hz), V.norm_lt' p z⟩

theorem norm_le_one (z : R3 × ℝ) : ‖V.toFun (p, z)‖ ≤ 1 :=
  (lt_or_ge z.2 0).elim (fun h => (V.norm_lt' p z h).le) fun h => (V.norm_eq_one p h).le

theorem hasFDerivAt (z : R3 × ℝ) :
    HasFDerivAt (fun u => V.toFun (p, u)) (fderiv ℝ (fun u => V.toFun (p, u)) z) z :=
  ((V.contDiff'.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt

/-- **Above `0` the horizontal differentials reach the tangent spaces of the sphere.** -/
theorem exists_horizontal {z : R3 × ℝ} (hz : 0 ≤ z.2) {w : E4}
    (hw : ⟪V.toFun (p, z), w⟫ = 0) :
    ∃ a : R3, fderiv ℝ (fun u => V.toFun (p, u)) z (a, 0) = w := by
  set y := V.toFun (p, z)
  set F : R3 →L[ℝ] E4 := (fderiv ℝ (fun u => V.toFun (p, u)) z).comp
    (ContinuousLinearMap.inl ℝ R3 ℝ)
  have hF : HasFDerivAt (fun a : R3 => V.toFun (p, (a, z.2))) F z.1 :=
    HasFDerivAt.comp (g := fun u => V.toFun (p, u)) z.1 (V.hasFDerivAt p z)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  have hort : ∀ a, ⟪y, F a⟫ = 0 := fun a => by
    have h := hF.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) z.1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun b => by
        show ‖V.toFun (p, (b, z.2))‖ ^ 2 = 1
        rw [V.norm_eq_one p (z := (b, z.2)) hz, one_pow]))
    have h' := congrArg (fun L : R3 →L[ℝ] ℝ => L a) h
    simpa [y] using h'
  have hy : y ≠ 0 := fun h => by
    have := V.norm_eq_one p hz
    simp [show V.toFun (p, z) = 0 from h] at this
  have hle : F.toLinearMap.range ≤ (ℝ ∙ y)ᗮ := by
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hort a)
  have hfin : finrank ℝ F.toLinearMap.range = finrank ℝ (ℝ ∙ y)ᗮ := by
    have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    rw [LinearMap.finrank_range_of_inj (f := F.toLinearMap) (V.injective_horizontal' p z hz),
      finrank_euclideanSpace_fin, Submodule.finrank_orthogonal_span_singleton (n := 3) hy]
  have hw' : w ∈ F.toLinearMap.range := by
    rw [Submodule.eq_of_le_of_finrank_eq hle hfin]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw
  obtain ⟨a, ha⟩ := hw'
  exact ⟨a, ha⟩

/-- A moving point of the open ball has a smoothly moving place. -/
theorem contDiff_place {y : P → E4} (hy : ContDiff ℝ ∞ y) (h : ∀ p, ‖y p‖ < 1) :
    ContDiff ℝ ∞ fun p => V.place (p, y p) :=
  V.place_contDiffOn'.comp_contDiff (contDiff_id.prodMk hy) fun p =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (h p)⟩

end BallView

/-- The view of a motion of the ball whose restrictions to the sphere are given diffeomorphisms. -/
def BallMotion.toView {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (Φ : BallMotion P)
    (o : P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (ho : ∀ p (x : S3), (o p x : E4) = Φ.toFun p x)
    (hpres : ∀ p, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (o p))
    (hsm : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => o q.1 q.2)
    (hsm' : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => (o q.1).symm q.2) :
    BallView P where
  toFun := Φ.spaceMap
  contDiff' := Φ.contDiff_spaceMap
  output := o
  output_preserves' := hpres
  output_contMDiff' := hsm
  output_symm_contMDiff' := hsm'
  top' p z hz := by
    rw [ho]
    exact congrArg (Φ.toFun p) (spaceToBall_of_nonneg hz)
  injective_horizontal' p z _ a b h := by
    simp only [(Φ.hasFDerivAt_spaceMap p z).fderiv] at h
    exact injective_horizontal z ((Φ.bijective_fderiv p _).1 h)
  norm_lt' p z hz := (Φ.norm_spaceMap_lt_one_iff p z).2 hz
  bijective' p z hz := Φ.bijective_fderiv_spaceMap p hz
  place x := Φ.timeOf x.1 x.2
  place_contDiffOn' := contDiffOn_ballToSpace.comp Φ.inv_contDiff'.contDiffOn fun x hx =>
    mem_ball_zero_iff.2 (Φ.norm_inv_lt_one x.1 (mem_ball_zero_iff.1 hx.2))
  place_spec' p _ hy := Φ.timeOf_spec p hy
  place_apply' p z hz := (Φ.eq_timeOf p hz rfl).symm
  far' p₀ W hW := Φ.exists_far p₀ (by rwa [← ho])

end Lasagna.GlTwo

end

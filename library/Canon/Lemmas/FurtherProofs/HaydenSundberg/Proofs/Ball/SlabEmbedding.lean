/-
The slab in the half-space, through a diffeomorphism of the ball.
-/
import Canon.Lemmas.Knot.BallSurfaceChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# From the ball to the half-space

An inversion at the pole carries the closed unit ball less the pole to the half-space of
nonnegative heights in `ℝ³ × ℝ`, and the sphere to the bottom by the stereographic projection.
Through it a diffeomorphism of the ball that fixes the sphere gives an embedding of the slab
`ℝ³ × [0, 1)` in the half-space that fixes the bottom.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.ballToHalfSpace`: the inversion.
* `FurtherProofs.HaydenSundberg.exists_slabEmbedding`: the embedding.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric EuclideanGeometry

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The pole `(0, 0, 0, 1)`. -/
private abbrev pole : E4 := EuclideanSpace.single 3 1

/-- The first three coordinates of a vector of `ℝ⁴` and the negative of the last one. -/
def footAndHeight : E4 →ₗ[ℝ] E3 × ℝ where
  toFun y := (!₂[y 0, y 1, y 2], -y 3)
  map_add' y z := by
    refine Prod.ext ?_ (by simp; ring)
    ext i
    fin_cases i <;> simp
  map_smul' r y := by
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp

/-- A vector is known from its coordinates. -/
theorem injective_footAndHeight : Injective footAndHeight := fun y z h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 : ∀ i, (!₂[y 0, y 1, y 2] : E3) i = (!₂[z 0, z 1, z 2] : E3) i := fun i =>
    congrArg (fun v : E3 => v i) h1
  ext i
  fin_cases i
  · simpa using h3 0
  · simpa using h3 1
  · simpa using h3 2
  · exact neg_injective h2

/-- The inversion at the pole that carries the unit sphere to the bottom of `ℝ³ × ℝ` and the open
unit ball to the space above it. -/
def ballToHalfSpace (y : E4) : E3 × ℝ := footAndHeight (inversion pole √2 y)

/-- The square of the distance to the pole. -/
theorem dist_pole_sq (y : E4) : dist y pole ^ 2 = ‖y‖ ^ 2 - 2 * y 3 + 1 := by
  rw [dist_eq_norm, norm_sub_sq_real]
  simp [EuclideanSpace.inner_single_right]

/-- The inversion in coordinates. -/
theorem ballToHalfSpace_apply (y : E4) : ballToHalfSpace y =
    (!₂[2 / dist y pole ^ 2 * y 0, 2 / dist y pole ^ 2 * y 1, 2 / dist y pole ^ 2 * y 2],
      -(2 / dist y pole ^ 2 * (y 3 - 1) + 1)) := by
  simp [ballToHalfSpace, footAndHeight, inversion_def, div_pow]

/-- No point of the ball but the pole goes below the bottom. -/
theorem ballToHalfSpace_nonneg {y : E4} (hy : ‖y‖ ≤ 1) (hne : y ≠ pole) :
    0 ≤ (ballToHalfSpace y).2 := by
  have hd : 0 < dist y pole ^ 2 := pow_pos (dist_pos.2 hne) 2
  have h1 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  have h2 : (ballToHalfSpace y).2 = (1 - ‖y‖ ^ 2) / dist y pole ^ 2 := by
    rw [ballToHalfSpace_apply, eq_div_iff hd.ne']
    have h3 : 2 / dist y pole ^ 2 * dist y pole ^ 2 = 2 := div_mul_cancel₀ _ hd.ne'
    have h4 := dist_pole_sq y
    linear_combination (1 - y 3) * h3 - h4
  rw [h2]
  exact div_nonneg (by linarith) hd.le

/-- On the sphere the inversion is the stereographic projection. -/
theorem ballToHalfSpace_stereoInv (x : E3) : ballToHalfSpace (Knot.stereoInv x) = (x, 0) := by
  have h1 : 1 - (Knot.stereoInv x : E4) 3 ≠ 0 :=
    sub_ne_zero.2 (Knot.stereoInv_apply_three_ne_one x).symm
  have h2 : 2 / dist (Knot.stereoInv x : E4) pole ^ 2 = (1 - (Knot.stereoInv x : E4) 3)⁻¹ := by
    rw [dist_pole_sq, norm_eq_of_mem_sphere, show (1 : ℝ) ^ 2 - 2 * (Knot.stereoInv x : E4) 3 + 1 =
      2 * (1 - (Knot.stereoInv x : E4) 3) by ring]
    field_simp
  rw [ballToHalfSpace_apply, h2]
  refine Prod.ext ?_ (by simp only; field_simp; ring)
  conv_rhs => rw [← Knot.stereoProj_stereoInv x]
  ext i
  fin_cases i <;> simp [Knot.stereoProj]

/-- **The embedding of the slab** given by a diffeomorphism of the ball that fixes the sphere. -/
theorem exists_slabEmbedding (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (hs : ∀ x, ‖x‖ = 1 → Φ x = x)
    (hB : Φ '' closedBall 0 1 = closedBall 0 1) :
    ∃ f : E3 × ℝ → E3 × ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f (x, 0) = (x, 0)) ∧
      InjOn f {p | p.2 ∈ Ico 0 1} ∧ (∀ p : E3 × ℝ, p.2 ∈ Ico 0 1 → Injective (fderiv ℝ f p)) ∧
      (∀ p : E3 × ℝ, p.2 ∈ Ico 0 1 → 0 ≤ (f p).2) ∧
      ∀ p : E3 × ℝ, p.2 ∈ Ico 0 1 → f p = ballToHalfSpace (Φ (Knot.slabToBall p)) := by
  -- the heights, changed above the slab to stay below `2`
  let θ : ℝ → ℝ := fun t => t * (1 - Real.smoothTransition (t - 1))
  have hθ : ContDiff ℝ ∞ θ := contDiff_id.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hθ1 : ∀ t ≤ 1, θ t = t := fun t ht => by
    simp only [θ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht), sub_zero, mul_one]
  have hθ2 : ∀ t, θ t < 2 := fun t => by
    rcases le_or_gt t 1 with h | h
    · rw [hθ1 t h]
      linarith
    rcases lt_or_ge t 2 with h2 | h2
    · have := Real.smoothTransition.nonneg (t - 1)
      simp only [θ]
      nlinarith
    · simp [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith)]
  let σ : E3 × ℝ → E4 := fun p => Φ (Knot.slabToBall (p.1, θ p.2))
  have hσ : ContDiff ℝ ∞ σ := Φ.contDiff.comp (Knot.contDiff_slabToBall.comp
    (contDiff_fst.prodMk (hθ.comp contDiff_snd)))
  have hpole : ∀ p, σ p ≠ pole := fun p h => by
    have h1 : Knot.slabToBall (p.1, θ p.2) = pole :=
      Φ.injective (h.trans (hs pole (by simp)).symm)
    have h2 := congrArg norm h1
    rw [Knot.slabToBall, norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs,
      abs_of_pos (by linarith [hθ2 p.2])] at h2
    have h3 : θ p.2 = 0 := by simpa using h2
    exact Knot.stereoInv_ne_pole p.1 (by simpa [Knot.slabToBall, h3] using h1)
  have hslab : ∀ p : E3 × ℝ, p.2 ∈ Ico 0 1 → σ p = Φ (Knot.slabToBall p) := fun p hp => by
    simp only [σ, hθ1 p.2 hp.2.le]
  have hT : ContDiff ℝ ∞ fun y => footAndHeight y :=
    (LinearMap.toContinuousLinearMap footAndHeight).contDiff
  refine ⟨fun p => ballToHalfSpace (σ p), hT.comp
    (contDiff_const.inversion contDiff_const hσ hpole), fun x => ?_, fun p hp q hq h => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => congrArg ballToHalfSpace (hslab p hp)⟩
  · have h1 : σ (x, 0) = Knot.stereoInv x := by
      rw [hslab (x, 0) (by simp), hs _ (by simp [Knot.slabToBall])]
      simp [Knot.slabToBall]
    simp only [h1, ballToHalfSpace_stereoInv]
  · have h1 := inversion_injective pole (by simp) (injective_footAndHeight h)
    rw [hslab p hp, hslab q hq] at h1
    exact Knot.injOn_slabToBall (hp.2.trans one_lt_two) (hq.2.trans one_lt_two) (Φ.injective h1)
  · have h1 : σ =ᶠ[𝓝 p] fun p => Φ (Knot.slabToBall p) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp.2] with q hq
      simp only [σ, hθ1 q.2 (show q.2 < 1 from hq).le]
    have h2 := (Φ.contDiff.differentiable (by simp) (Knot.slabToBall p)).hasFDerivAt
    have h3 := ((h2.comp p (Knot.contDiff_slabToBall.differentiable (by simp) p).hasFDerivAt
      ).congr_of_eventuallyEq h1)
    have h4 := ((LinearMap.toContinuousLinearMap footAndHeight).hasFDerivAt.comp p
      ((hasFDerivAt_inversion (R := √2) (hpole p)).comp p h3)).fderiv
    have h5 := (Φ.symm.contDiff.differentiable (by simp) (Φ (Knot.slabToBall p))).hasFDerivAt.comp
      (Knot.slabToBall p) h2
    rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply] at h5
    have h6 := DFunLike.congr_fun (h5.unique (hasFDerivAt_id _))
    intro v w h
    have h7 := injective_footAndHeight
      ((DFunLike.congr_fun h4 v).symm.trans (h.trans (DFunLike.congr_fun h4 w)))
    have h8 := (LinearIsometryEquiv.injective _) (smul_right_injective E4
      (pow_ne_zero 2 (div_ne_zero (by simp) (dist_ne_zero.2 (hpole p)))) h7)
    exact Knot.injective_fderiv_slabToBall (hp.2.trans one_lt_two)
      ((h6 _).symm.trans ((congrArg _ h8).trans (h6 _)))
  · refine ballToHalfSpace_nonneg ?_ (hpole p)
    rw [hslab p hp, ← mem_closedBall_zero_iff, ← hB]
    refine mem_image_of_mem _ ?_
    rw [mem_closedBall_zero_iff, Knot.slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith [hp.2])]
    linarith [hp.1]

end FurtherProofs.HaydenSundberg

end

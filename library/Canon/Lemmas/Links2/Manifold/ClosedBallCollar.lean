/-
The radial collar of the closed unit ball.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Links2.Manifold.DomainInterior
import Canon.Lemmas.Links2.Manifold.RadialOrientation
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Published2.ClosedBall.Basic

/-!
# The radial collar of the closed unit ball

The map `(t, z) ↦ (1 + t)⁻¹ z` is a diffeomorphism of `[0, ∞) × Sᵐ` onto the closed unit ball of
`ℝᵐ⁺¹` without its centre, and reverses orientation.

## Main definitions and results

* `Published2.ClosedBall.collar`: the collar.
* `Published2.ClosedBall.isLocalDiffeomorph_collar`, `Published2.ClosedBall.injective_collar`,
  `Published2.ClosedBall.reverses_collar`, `Published2.ClosedBall.boundary_eq_image_collar`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ClosedBall

section General

variable {n : ℕ} [NeZero n]

/-- The inclusion realises the closed ball as a smooth domain of `ℝⁿ`. -/
theorem isSmoothDomain : Manifold.IsSmoothDomain (𝓡∂ n) (val : ClosedBall n → _) :=
  Manifold.DomainChart.isSmoothDomain _

/-- The inclusion of the closed ball preserves orientation. -/
theorem preserves_val : (orientation n).Preserves (Manifold.Orientation.euclidean n) val :=
  Manifold.Orientation.preserves_comap _ _ _ _

/-- The boundary of the closed ball is the unit sphere. -/
theorem isBoundaryPoint_iff (x : ClosedBall n) : (𝓡∂ n).IsBoundaryPoint x ↔ ‖x.val‖ = 1 := by
  have h : (𝓡∂ n).IsInteriorPoint x ↔
      x.val ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    DomainInterior.isInteriorPoint_iff_mem_interior _ rfl x
  have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h,
    interior_closedBall _ one_ne_zero, mem_ball_zero_iff, not_lt]
  exact ⟨hx.antisymm, ge_of_eq⟩

end General

variable {m : ℕ}

/-- The radial collar `(t, z) ↦ (1 + t)⁻¹ z` of the boundary of the closed unit ball. -/
def collar (q : EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ClosedBall (m + 1) :=
  ⟨(1 + q.1.1 0)⁻¹ • (q.2 : EuclideanSpace ℝ (Fin (m + 1))), by
    have h : (0 : ℝ) ≤ q.1.1 0 := q.1.2
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)⟩

theorem val_collar
    (q : EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (collar q).val = (1 + q.1.1 0)⁻¹ • (q.2 : EuclideanSpace ℝ (Fin (m + 1))) :=
  rfl

theorem norm_val_collar
    (q : EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖(collar q).val‖ = (1 + q.1.1 0)⁻¹ := by
  have h : (0 : ℝ) ≤ q.1.1 0 := q.1.2
  rw [val_collar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by positivity)]

theorem contMDiff_collar :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (collar (m := m)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  refine isSmoothDomain.contMDiff_of_comp fun q => ?_
  have h : (0 : ℝ) ≤ q.1.1 0 := q.1.2
  have h1 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
        (1 + q.1.1 0)⁻¹) q := by
    have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => (1 + t)⁻¹) (Manifold.halfLineCoord q.1) :=
      (contDiffAt_const.add contDiffAt_id).inv (by
        show 1 + q.1.1 0 ≠ 0
        linarith)
    exact h2.comp_contMDiffAt (f := fun p : EuclideanHalfSpace 1 × _ => Manifold.halfLineCoord p.1)
      (Manifold.contMDiff_halfLineCoord.contMDiffAt.comp q contMDiffAt_fst)
  exact h1.smul ((contMDiff_coe_sphere _).comp q contMDiffAt_snd)

/-- The collar covers the ball without its centre, where the radial coordinates invert it. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (collar (m := m)) := by
  have hpos (q : EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      (collar q).val ≠ 0 := fun h => by
    have h0 : (0 : ℝ) ≤ q.1.1 0 := q.1.2
    have h1 := norm_val_collar q
    rw [h, norm_zero] at h1
    have h2 : (0 : ℝ) < (1 + q.1.1 0)⁻¹ := by positivity
    linarith
  have hle (x : ClosedBall (m + 1)) (hx : x.val ≠ 0) : 0 ≤ ‖x.val‖⁻¹ - 1 := by
    have := (one_le_inv₀ (norm_pos_iff.2 hx)).2 (mem_closedBall_zero_iff.1 x.2)
    linarith
  intro q
  refine isSmoothDomain.isLocalDiffeomorphAt (S := univ) (U := {x | x.val ≠ 0})
    (γ := fun x => (Manifold.halfLineMk (‖x.val‖⁻¹ - 1), Schoenflies.sphereRetraction m x.val))
    isOpen_univ (isOpen_ne_fun isSmoothDomain.contMDiff.continuous continuous_const)
    (fun q _ => hpos q) (mapsTo_univ _ _) (fun q _ => ?_) (fun x hx => ?_)
    (isSmoothDomain.contMDiff.comp contMDiff_collar).contMDiffOn (fun x hx => ?_) (mem_univ q)
  · have h0 : (0 : ℝ) ≤ q.1.1 0 := q.1.2
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show Manifold.halfLineMk (‖(collar q).val‖⁻¹ - 1) = q.1
      rw [norm_val_collar, inv_inv, add_sub_cancel_left]
      exact Manifold.halfLineMk_coord q.1
    · show (Schoenflies.sphereRetraction m (collar q).val : EuclideanSpace ℝ (Fin (m + 1))) = q.2
      rw [Schoenflies.coe_sphereRetraction (hpos q), norm_val_collar, inv_inv, val_collar,
        smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  · refine isSmoothDomain.injective ?_
    rw [val_collar]
    show (1 + Manifold.halfLineCoord (Manifold.halfLineMk (‖x.val‖⁻¹ - 1)))⁻¹ •
      (Schoenflies.sphereRetraction m x.val : EuclideanSpace ℝ (Fin (m + 1))) = x.val
    rw [Manifold.halfLineCoord_mk_of_nonneg (hle x hx), add_sub_cancel, inv_inv,
      Schoenflies.coe_sphereRetraction hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),
      one_smul]
  · have hx' : x.val ≠ 0 := hx
    refine ContMDiffWithinAt.prodMk ?_ (((Manifold.contMDiffAt_sphereRetraction hx').comp x
      (isSmoothDomain.contMDiff x)).contMDiffWithinAt)
    rw [Manifold.contMDiffWithinAt_iff_halfLineCoord_comp]
    have h : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ (fun y : ClosedBall (m + 1) => ‖y.val‖⁻¹ - 1) x :=
      (((contDiffAt_norm ℝ hx').inv (norm_ne_zero_iff.2 hx')).sub
        contDiffAt_const).comp_contMDiffAt (isSmoothDomain.contMDiff x)
    exact h.contMDiffWithinAt.congr
      (fun y hy => Manifold.halfLineCoord_mk_of_nonneg (hle y hy))
      (Manifold.halfLineCoord_mk_of_nonneg (hle x hx))

theorem injective_collar : Function.Injective (collar (m := m)) := by
  intro p q h
  have h' : (collar p).val = (collar q).val := congrArg val h
  have hp : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  have hn := congrArg (‖·‖) h'
  simp only [norm_val_collar, inv_inj, add_right_inj] at hn
  refine Prod.ext (Manifold.halfLine_ext hn) (Subtype.ext ?_)
  rw [val_collar, val_collar, hn] at h'
  exact smul_right_injective _ (inv_ne_zero (by linarith)) h'

/-- The collar points into the ball, so that it reverses orientation. -/
theorem reverses_collar :
    (BordismB.halfLine.prod (Manifold.sphereOrientation m)).Reverses (orientation (m + 1))
      collar := by
  intro p
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  -- the collar is the radial map after the reflection of the half-line and `s ↦ (1 - s)⁻¹ - 1`
  let r : ℝ → ℝ := fun s => (1 - s)⁻¹ - 1
  have hs : 1 - -(p.1.1 0) ≠ 0 := by linarith
  have hrd : HasDerivAt r (((1 - -(p.1.1 0)) ^ 2)⁻¹) (-(p.1.1 0)) :=
    ((((hasDerivAt_id _).const_sub 1).fun_inv hs).sub_const 1).congr_deriv (by simp)
  have hr : -1 < r (-(p.1.1 0)) := by
    have : (0 : ℝ) < (1 - -(p.1.1 0))⁻¹ := inv_pos.2 (by linarith)
    show -1 < (1 - -(p.1.1 0))⁻¹ - 1
    linarith
  have hφ : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation r (-(p.1.1 0)) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hrd.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_ring]
    positivity
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r (-(p.1.1 0)) :=
    hrd.differentiableAt.mdifferentiableAt
  have hβ : (Manifold.lineOrientation.prod (Manifold.sphereOrientation m)).PreservesAt
      (Manifold.Orientation.euclidean (m + 1)) (Manifold.radial ∘ Prod.map r id)
      (-(p.1.1 0), p.2) :=
    Manifold.Orientation.PreservesAt.comp (RadialOrientation.preservesAt_radial hr)
      (Manifold.Orientation.PreservesAt.prodMap hφ (Manifold.Orientation.preservesAt_id _ _) hφd
        mdifferentiableAt_id)
      ((Manifold.contMDiff_radial _).mdifferentiableAt (by simp))
      (hφd.prodMap mdifferentiableAt_id)
  have hvec : (BordismB.halfLine.prod (Manifold.sphereOrientation m)).PreservesAt
      (-Manifold.Orientation.euclidean (m + 1)) (val ∘ collar) p := by
    have h1 := Manifold.Orientation.PreservesAt.halfCollar_neg (β := Manifold.radial ∘ Prod.map r id)
      hβ (((Manifold.contMDiff_radial _).mdifferentiableAt (by simp)).comp _
        (hφd.prodMap mdifferentiableAt_id))
    have h2 : (fun q : EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
        (Manifold.radial ∘ Prod.map r id) (-(q.1.1 0), q.2)) = val ∘ collar := by
      funext q
      simp [Manifold.radial, r, val_collar]
    rwa [h2] at h1
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_val (collar p))) hvec
    ((isSmoothDomain.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiff_collar _).mdifferentiableAt (by simp))

/-- The boundary of the ball is the image of the sphere under the collar. -/
theorem boundary_eq_image_collar :
    (𝓡∂ (m + 1)).boundary (ClosedBall (m + 1)) = collar '' {p | p.1.1 0 = 0} := by
  ext x
  refine (isBoundaryPoint_iff x).trans ⟨fun hx => ?_, ?_⟩
  · refine ⟨(Manifold.halfLineMk 0, ⟨x.val, mem_sphere_zero_iff_norm.2 hx⟩),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl, isSmoothDomain.injective ?_⟩
    rw [val_collar]
    show (1 + Manifold.halfLineCoord (Manifold.halfLineMk 0))⁻¹ • x.val = x.val
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, add_zero, inv_one, one_smul]
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.1.1 0 = 0 := hp
    rw [norm_val_collar, hp', add_zero, inv_one]

end Published2.ClosedBall

/-
The framed immersed disc swept out by a deformation of framed curves.
-/
import Canon.Lemmas.GordonLitherland.Branched.ExistenceCharts
import Canon.Lemmas.Knot.AlexanderOne.DiscProfile
import Canon.Lemmas.Knot.AlexanderOne.FramedCurve
import Canon.Lemmas.Knot.AlexanderOne.PolarMap

/-!
# The disc swept out by a deformation of framed curves

A deformation of framed curves of `ℝ³` from the round circle with the vertical field, read at the
radius as time, and capped near the centre by a flat disc, gives in the coordinates of direction
and distance from the origin a thickened immersed disc of `ℝ⁴`.  Near the boundary circle it is
radial, over the given curve with the given pair of normal fields.

## Main definitions

* `Knot.AlexanderOne.FramedTrack`: the data of the disc.
* `Knot.AlexanderOne.depthPoint`: the point with given direction and distance.

## Main results

* `Knot.AlexanderOne.FramedTrack.bijective_fderiv_plane`
-/

open scoped ContDiff InnerProductSpace Topology
open Set Real Function Module Filter

noncomputable section

namespace Knot.AlexanderOne

/-- The point of `ℝ⁴` with direction `stereoInv q.1` and distance `q.2` from the origin. -/
def depthPoint (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  q.2 • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))

/-- The depth point depends smoothly on direction and distance. -/
theorem contDiff_depthPoint : ContDiff ℝ ∞ depthPoint := by
  have h := GordonLitherland.contDiff_radialCoords_symm.comp
    (f := fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (1 - q.2, q.1))
    ((contDiff_const.sub contDiff_snd).prodMk contDiff_fst)
  convert h using 1
  funext q
  show _ = (1 - (1 - q.2)) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))
  rw [sub_sub_cancel]
  rfl

/-- At positive distance direction and distance are coordinates. -/
theorem injective_fderiv_depthPoint {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : 0 < q.2) :
    Injective (fderiv ℝ depthPoint q) := by
  let L : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) × ℝ := fun y =>
    ((GordonLitherland.radialCoords y).2, 1 - (GordonLitherland.radialCoords y).1)
  have hmem : depthPoint q ∈ GordonLitherland.radialDom :=
    GordonLitherland.smul_stereoInv_mem_radialDom hq _
  have hc := GordonLitherland.contDiffOn_radialCoords.contDiffAt
    (GordonLitherland.isOpen_radialDom.mem_nhds hmem)
  have hLc : ContDiffAt ℝ ∞ L (depthPoint q) :=
    (contDiffAt_snd.comp (depthPoint q) hc).prodMk
      (contDiffAt_const.sub (contDiffAt_fst.comp (depthPoint q) hc))
  have hL : DifferentiableAt ℝ L (depthPoint q) := hLc.differentiableAt (by simp)
  have heq : L ∘ depthPoint =ᶠ[𝓝 q] id := by
    filter_upwards [continuous_snd.continuousAt.eventually_mem (Ioi_mem_nhds hq)] with p hp
    have hp' : (1 - p.2, p.1) ∈ GordonLitherland.radialCoords.target := by
      show 1 - p.2 < 1
      linarith [show 0 < p.2 from hp]
    have h := GordonLitherland.radialCoords.right_inv hp'
    rw [show GordonLitherland.radialCoords.symm (1 - p.2, p.1) = depthPoint p from by
      show (1 - (1 - p.2)) • (stereoInv p.1 : EuclideanSpace ℝ (Fin 4)) = _
      rw [sub_sub_cancel]; rfl] at h
    simp [L, h]
  have h1 := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hL (contDiff_depthPoint.differentiable (by simp) q), fderiv_id] at h1
  intro x y hxy
  have hx := DFunLike.congr_fun h1 x
  have hy := DFunLike.congr_fun h1 y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- The distance of a depth point from the origin. -/
theorem norm_depthPoint {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : 0 ≤ q.2) :
    ‖depthPoint q‖ = q.2 :=
  GordonLitherland.norm_smul_stereoInv hq _

/-- The cross product with zero vanishes. -/
theorem cross_zero_right (x : EuclideanSpace ℝ (Fin 3)) : cross x 0 = 0 := by
  ext i; fin_cases i <;> simp [cross]

/-- The cross product of zero vanishes. -/
theorem cross_zero_left (x : EuclideanSpace ℝ (Fin 3)) : cross 0 x = 0 := by
  ext i; fin_cases i <;> simp [cross]

/-- A deformation of framed curves from the round circle with the vertical field to a curve with
a field, a second field `u` along the final curve of constant side `σ`, and profiles. -/
structure FramedTrack (R : ℝ) where
  /-- The curves. -/
  Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The fields. -/
  W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The second field at the end. -/
  u : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The side of the second field. -/
  σ : ℝ
  /-- The scale. -/
  a : ℝ → ℝ
  /-- The distance from the origin. -/
  S : ℝ → ℝ
  /-- The parameter of the deformation. -/
  lam : ℝ → ℝ
  /-- The weight of the second field. -/
  mu : ℝ → ℝ
  /-- The radius up to which the disc is flat. -/
  ε : ℝ
  /-- The radius from which the scale is one. -/
  r₂ : ℝ
  /-- The radius up to which the deformation has not started. -/
  r₃ : ℝ
  /-- The family is one of framed curves. -/
  family : IsFramedFamily Γ W
  /-- It starts at the round circle with the vertical field. -/
  start : ∀ s ≤ 0, Γ s = circleCurve 1 ∧ W s = fun _ => vert
  /-- It is constant at the end. -/
  finish : ∀ s, 1 ≤ s → Γ s = Γ 1 ∧ W s = W 1
  /-- The second field is smooth. -/
  contDiff_u : ContDiff ℝ ∞ u
  /-- The second field is periodic. -/
  periodic_u : Periodic u (2 * π)
  /-- The side is a sign. -/
  sq_σ : σ * σ = 1
  /-- The second field is on that side. -/
  side : ∀ t, 0 < σ * ⟪cross (deriv (Γ 1) t) (W 1 t), u t⟫_ℝ
  /-- The scale is smooth. -/
  contDiff_a : ContDiff ℝ ∞ a
  /-- The distance is smooth. -/
  contDiff_S : ContDiff ℝ ∞ S
  /-- The parameter is smooth. -/
  contDiff_lam : ContDiff ℝ ∞ lam
  /-- The weight is smooth. -/
  contDiff_mu : ContDiff ℝ ∞ mu
  /-- The flat radius is positive. -/
  ε_pos : 0 < ε
  /-- The deformation starts after the scale is one. -/
  r₂_lt : r₂ < r₃
  /-- The disc is flat near the centre. -/
  flat : ∀ r < ε, a r = r ∧ S r = S 0
  /-- The distance is positive. -/
  S_pos : ∀ r, 0 < S r
  /-- The scale is positive off the centre. -/
  a_pos : ∀ r, 0 < r → 0 < a r
  /-- Before `r₃` the curve is round. -/
  round : ∀ r < r₃, lam r ≤ 0 ∧ mu r = 0
  /-- The capping disc is immersed. -/
  cap : ∀ r, 0 < r → r < r₃ → 0 < deriv a r ^ 2 + a r * deriv S r
  /-- After `r₂` the track is radial. -/
  radial : ∀ r, r₂ < r → a r = 1 ∧ S r = R - 1 + r
  /-- The weight is in the unit interval. -/
  mu_mem : ∀ r, mu r ∈ Icc (0 : ℝ) 1
  /-- The second field enters at the end of the deformation. -/
  mu_lam : ∀ r, mu r ≠ 0 → 1 ≤ lam r

namespace FramedTrack

variable {R : ℝ} (D : FramedTrack R)

/-- The velocity of the curves. -/
def velocity (s t : ℝ) : EuclideanSpace ℝ (Fin 3) := deriv (D.Γ s) t

/-- The velocity is smooth in both parameters. -/
theorem contDiff_velocity : ContDiff ℝ ∞ (uncurry D.velocity) := by
  have h : uncurry D.velocity = fun p : ℝ × ℝ => fderiv ℝ (uncurry D.Γ) p (0, 1) := by
    funext p
    have h1 := (D.family.contDiff_curve.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (p.1, t)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact h1.deriv
  rw [h]
  exact (D.family.contDiff_curve.fderiv_right le_rfl).clm_apply contDiff_const

/-- The velocity is periodic. -/
theorem periodic_velocity (s : ℝ) : Periodic (D.velocity s) (2 * π) := fun t => by
  show deriv (D.Γ s) (t + 2 * π) = deriv (D.Γ s) t
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext (D.family.periodic_curve s))

/-- The first normal field. -/
def normal (r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((1 - D.mu r) * D.σ) • cross (D.velocity (D.lam r) t) (D.W (D.lam r) t) + D.mu r • D.u t

/-- The first normal field is on the side `σ`. -/
theorem inner_normal_pos (r t : ℝ) :
    0 < D.σ * ⟪cross (D.velocity (D.lam r) t) (D.W (D.lam r) t), D.normal r t⟫_ℝ := by
  set x := cross (D.velocity (D.lam r) t) (D.W (D.lam r) t) with hx
  have hx0 : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.2 (D.family.cross_ne_zero _ t)
  have e : D.σ * ⟪x, D.normal r t⟫_ℝ =
      (1 - D.mu r) * ⟪x, x⟫_ℝ + D.mu r * (D.σ * ⟪x, D.u t⟫_ℝ) := by
    rw [normal, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hx]
    linear_combination (1 - D.mu r) * ⟪x, x⟫_ℝ * D.sq_σ
  rw [e]
  obtain ⟨h0, h1⟩ := D.mu_mem r
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simpa using hx0
  · have hside : 0 < D.σ * ⟪x, D.u t⟫_ℝ := by
      obtain ⟨e1, e2⟩ := D.finish _ (D.mu_lam r h.ne')
      rw [hx, velocity, e1, e2]
      exact D.side t
    have := mul_nonneg (sub_nonneg.2 h1) hx0.le
    have := mul_pos h hside
    linarith

/-- The track in polar coordinates, as direction and distance. -/
def polar (q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (D.a q.1 • (D.Γ (D.lam q.1) q.2.1 + q.2.2 0 • D.normal q.1 q.2.1) +
      q.2.2 1 • D.W (D.lam q.1) q.2.1,
    D.S q.1 - q.2.2 0 * D.σ * deriv D.a q.1)

/-- The track is smooth in polar coordinates. -/
theorem contDiff_polar : ContDiff ℝ ∞ D.polar := by
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => q.1 := contDiff_fst
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => (D.lam q.1, q.2.1) :=
    (D.contDiff_lam.comp hr).prodMk (contDiff_fst.comp contDiff_snd)
  have hv : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => q.2.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hn : ContDiff ℝ ∞ fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => D.normal q.1 q.2.1 :=
    (((contDiff_const.sub (D.contDiff_mu.comp hr)).mul contDiff_const).smul
      (contDiff_cross (D.contDiff_velocity.comp hl) (D.family.contDiff_field.comp hl))).add
      ((D.contDiff_mu.comp hr).smul (D.contDiff_u.comp (contDiff_fst.comp contDiff_snd)))
  exact (((D.contDiff_a.comp hr).smul
      ((D.family.contDiff_curve.comp hl).add ((hv 0).smul hn))).add
      ((hv 1).smul (D.family.contDiff_field.comp hl))).prodMk
    ((D.contDiff_S.comp hr).sub (((hv 0).mul contDiff_const).mul
      ((contDiff_infty_iff_deriv.1 D.contDiff_a).2.comp hr)))

/-- The track is periodic in the angle. -/
theorem periodic_polar (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Periodic (fun t => D.polar (r, t, v)) (2 * π) := fun t => by
  simp only [polar, normal, D.family.periodic_curve (D.lam r) t,
    D.family.periodic_field (D.lam r) t, D.periodic_velocity (D.lam r) t, D.periodic_u t]

/-- The round part of the track. -/
theorem polar_of_lt {r : ℝ} (hr : r < D.r₃) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    D.polar (r, t, v) =
      (!₂[D.a r * (1 + v 0 * D.σ) * cos t, D.a r * (1 + v 0 * D.σ) * sin t, v 1],
        D.S r - v 0 * D.σ * deriv D.a r) := by
  obtain ⟨hl, hm⟩ := D.round r hr
  obtain ⟨e1, e2⟩ := D.start _ hl
  refine Prod.ext ?_ rfl
  simp only [polar, normal, velocity, e1, e2, hm, (hasDerivAt_circleCurve 1 t).deriv]
  ext i
  fin_cases i <;> simp [circleCurve, cross, vert] <;> ring

/-- The differential of the track in polar coordinates is injective on the core. -/
theorem injective_fderiv_polar {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Injective (fderiv ℝ D.polar (r, t, 0)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨α, β, γ⟩ h
  have hline : HasDerivAt (fun e : ℝ => (r + e * α, t + e * β, e • γ))
      ((α, β, γ) : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) 0 := by
    have h1 : HasDerivAt (fun e : ℝ => r + e * α) α 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add r
    have h2 : HasDerivAt (fun e : ℝ => t + e * β) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const β).const_add t
    have h3 : HasDerivAt (fun e : ℝ => e • γ) γ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const γ
    exact h1.prodMk (h2.prodMk h3)
  have hd : HasDerivAt (fun e : ℝ => D.polar (r + e * α, t + e * β, e • γ)) 0 0 := by
    have hq : ((r + (0 : ℝ) * α, t + (0 : ℝ) * β, (0 : ℝ) • γ) :
        ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) = (r, t, 0) := by simp
    have hf := (D.contDiff_polar.differentiable (by simp) (r, t, 0)).hasFDerivAt
    rw [← hq] at hf
    have := hf.comp_hasDerivAt (0 : ℝ) hline
    rw [hq, h] at this
    exact this
  have hγ : ∀ i, HasDerivAt (fun e : ℝ => (e • γ) i) (γ i) 0 := fun i => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (γ i)
  have hcr : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun e : ℝ => f (r + e * α)) (deriv f r * α) 0 := fun {f} hf => by
    have h1 : HasDerivAt f (deriv f r) (r + (0 : ℝ) * α) := by
      simpa using (hf.differentiable (by simp) r).hasDerivAt
    exact h1.comp 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add r)
  -- the last coordinate
  have hs : deriv D.S r * α - γ 0 * D.σ * deriv D.a r = 0 := by
    have h1 := (hcr D.contDiff_S).sub
      (((hγ 0).mul_const D.σ).mul (hcr (contDiff_infty_iff_deriv.1 D.contDiff_a).2))
    have := h1.unique hd.snd
    simpa using this
  rcases lt_or_ge r D.r₃ with hr3 | hr3
  · -- the cap
    have hev : ∀ᶠ e : ℝ in 𝓝 0, r + e * α < D.r₃ :=
      (show ContinuousAt (fun e : ℝ => r + e * α) 0 by fun_prop).eventually_mem
        (Iio_mem_nhds (show r + 0 * α < D.r₃ by simpa using hr3))
    have hd1 : HasDerivAt (fun e : ℝ =>
        (!₂[D.a (r + e * α) * (1 + (e • γ) 0 * D.σ) * cos (t + e * β),
          D.a (r + e * α) * (1 + (e • γ) 0 * D.σ) * sin (t + e * β), (e • γ) 1] :
          EuclideanSpace ℝ (Fin 3))) 0 0 := by
      refine HasDerivAt.congr_of_eventuallyEq hd.fst ?_
      filter_upwards [hev] with e he
      rw [D.polar_of_lt he]
    have ht : HasDerivAt (fun e : ℝ => t + e * β) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const β).const_add t
    have hpre := (hcr D.contDiff_a).mul (((hγ 0).mul_const D.σ).const_add 1)
    have h3 := (hasDerivAt_vec (hpre.mul ht.cos) (hpre.mul ht.sin) (hγ 1)).unique hd1
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h3
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h3
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h3
    simp at e0 e1 e2
    have hsc := sin_sq_add_cos_sq t
    have f0 : deriv D.a r * α + D.a r * (γ 0 * D.σ) = 0 := by
      linear_combination cos t * e0 + sin t * e1 -
        (deriv D.a r * α + D.a r * (γ 0 * D.σ)) * hsc
    have f1 : D.a r * β = 0 := by
      linear_combination -sin t * e0 + cos t * e1 - D.a r * β * hsc
    have hα : (deriv D.a r ^ 2 + D.a r * deriv D.S r) * α = 0 := by
      linear_combination deriv D.a r * f0 + D.a r * hs
    obtain rfl : α = 0 := (mul_eq_zero.1 hα).resolve_left (D.cap r hr hr3).ne'
    obtain rfl : β = 0 := (mul_eq_zero.1 f1).resolve_left (D.a_pos r hr).ne'
    have hσ : D.σ ≠ 0 := left_ne_zero_of_mul_eq_one D.sq_σ
    have hγ0 : γ 0 = 0 := by simpa [(D.a_pos r hr).ne', hσ] using f0
    refine Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i => ?_))
    fin_cases i
    exacts [hγ0, e2]
  · -- the radial part
    have hr2 : D.r₂ < r := D.r₂_lt.trans_le hr3
    have ha : D.a =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hr2] with x hx using (D.radial x hx).1
    have hS : D.S =ᶠ[𝓝 r] fun x => R - 1 + x := by
      filter_upwards [Ioi_mem_nhds hr2] with x hx using (D.radial x hx).2
    rw [ha.deriv_eq, hS.deriv_eq] at hs
    simp at hs
    obtain rfl : α = 0 := hs
    have ht : HasDerivAt (fun e : ℝ => t + e * β) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const β).const_add t
    have hΓt : HasDerivAt (fun e : ℝ => D.Γ (D.lam r) (t + e * β))
        (β • D.velocity (D.lam r) t) 0 := by
      have h1 : HasDerivAt (D.Γ (D.lam r)) (D.velocity (D.lam r) t) (t + (0 : ℝ) * β) := by
        have := ((D.family.contDiff_curve.comp
          ((contDiff_const (c := D.lam r)).prodMk contDiff_id)).differentiable (by simp) t
          ).hasDerivAt
        rw [zero_mul, add_zero]
        exact this
      exact h1.scomp 0 ht
    obtain ⟨n', hn'⟩ : ∃ n', HasDerivAt (fun e : ℝ => D.normal r (t + e * β)) n' 0 := by
      have : Differentiable ℝ fun e : ℝ => D.normal r (t + e * β) := by
        have hl : ContDiff ℝ ∞ fun e : ℝ => (D.lam r, t + e * β) :=
          contDiff_const.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const))
        refine ContDiff.differentiable (n := ∞) ?_ (by simp)
        show ContDiff ℝ ∞ fun e : ℝ => ((1 - D.mu r) * D.σ) •
          cross (D.velocity (D.lam r) (t + e * β)) (D.W (D.lam r) (t + e * β)) +
            D.mu r • D.u (t + e * β)
        exact (ContDiff.const_smul ((1 - D.mu r) * D.σ) (contDiff_cross (D.contDiff_velocity.comp hl)
          (D.family.contDiff_field.comp hl))).add
          (ContDiff.const_smul (D.mu r) (D.contDiff_u.comp
            (contDiff_const.add (contDiff_id.mul contDiff_const))))
      exact ⟨_, (this 0).hasDerivAt⟩
    obtain ⟨w', hw'⟩ : ∃ w', HasDerivAt (fun e : ℝ => D.W (D.lam r) (t + e * β)) w' 0 :=
      ⟨_, (((D.family.contDiff_field.comp ((contDiff_const (c := D.lam r)).prodMk
        (contDiff_const.add (contDiff_id.mul contDiff_const)))).differentiable (by simp)) 0
        ).hasDerivAt⟩
    have hd1 : HasDerivAt (fun e : ℝ => D.Γ (D.lam r) (t + e * β) +
        (e • γ) 0 • D.normal r (t + e * β) + (e • γ) 1 • D.W (D.lam r) (t + e * β)) 0 0 := by
      refine HasDerivAt.congr_of_eventuallyEq hd.fst (Eventually.of_forall fun e => ?_)
      simp [polar, ha.eq_of_nhds]
    have h3 := ((hΓt.add ((hγ 0).smul hn')).add ((hγ 1).smul hw')).unique hd1
    simp at h3
    -- the three vectors are independent
    set T := D.velocity (D.lam r) t
    set w₀ := D.W (D.lam r) t
    set x := cross T w₀
    have hx : ⟪x, x⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (D.family.cross_ne_zero _ t)
    have hγ0 : γ 0 = 0 := by
      have := congrArg (fun z => ⟪x, z⟫_ℝ) h3
      simp [inner_add_right, real_inner_smul_right, x, inner_cross_left, inner_cross_right] at this
      exact this.resolve_right (right_ne_zero_of_mul (D.inner_normal_pos r t).ne')
    rw [hγ0, zero_smul, add_zero] at h3
    have hw0 : w₀ ≠ 0 := fun h0 => hx (by
      rw [show x = cross T 0 from congrArg (cross T) h0, cross_zero_right, inner_zero_left])
    have hT : T ≠ 0 := fun h0 => hx (by
      rw [show x = cross 0 w₀ from congrArg (fun z => cross z w₀) h0, cross_zero_left,
        inner_zero_left])
    have hγ1 : γ 1 = 0 := by
      have h4 := congrArg (cross T) h3
      rw [cross_add_smul, cross_self, smul_zero, zero_add, cross_zero_right] at h4
      exact (smul_eq_zero.1 h4).resolve_right (D.family.cross_ne_zero _ t)
    rw [hγ1, zero_smul, add_zero] at h3
    obtain rfl : β = 0 := (smul_eq_zero.1 h3).resolve_right hT
    refine Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i => ?_))
    fin_cases i
    exacts [hγ0, hγ1]

/-- The track as a map of the plane and the fibre, as direction and distance. -/
def plane : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  polarMap D.polar

/-- The flat part of the track, as a map of the plane and the fibre. -/
theorem plane_eventuallyEq {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : q.1 = 0) :
    D.plane =ᶠ[𝓝 q] fun p => (!₂[(1 + p.2 0 * D.σ) * p.1 0, (1 + p.2 0 * D.σ) * p.1 1, p.2 1],
      D.S 0 - p.2 0 * D.σ) := by
  have hn : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ‖p.1‖)
      q := by fun_prop
  filter_upwards [hn.eventually_mem (Iio_mem_nhds (show ‖q.1‖ < D.ε by simp [hq, D.ε_pos])),
    hn.eventually_mem (Iio_mem_nhds (show ‖q.1‖ < max D.r₃ 0 + 1 by simp [hq]; positivity))]
    with p hp _
  have hda : deriv D.a ‖p.1‖ = 1 := by
    have : D.a =ᶠ[𝓝 ‖p.1‖] fun x => x := by
      filter_upwards [Iio_mem_nhds hp] with x hx using (D.flat x hx).1
    rw [this.deriv_eq]
    simp
  have hz : (toComplex p.1) = ⟨p.1 0, p.1 1⟩ := by
    apply Complex.ext <;> simp [toComplex]
  have hnorm : ‖p.1‖ = ‖toComplex p.1‖ := by
    rw [Complex.norm_def, hz, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]
  have hc : ‖p.1‖ * cos (toComplex p.1).arg = p.1 0 := by
    rw [hnorm, Complex.norm_mul_cos_arg, hz]
  have hs : ‖p.1‖ * sin (toComplex p.1).arg = p.1 1 := by
    rw [hnorm, Complex.norm_mul_sin_arg, hz]
  have hr3 : ‖p.1‖ < D.r₃ := by
    by_contra hcon
    have h2 : D.r₂ < ‖p.1‖ := D.r₂_lt.trans_le (not_lt.1 hcon)
    have e1 := (D.radial _ h2).1
    rw [(D.flat _ hp).1] at e1
    have e2 := (D.flat _ hp).2
    rw [(D.radial _ h2).2] at e2
    -- the scale would be one and the radius at the same time
    have : D.a =ᶠ[𝓝 ‖p.1‖] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h2] with x hx using (D.radial x hx).1
    rw [this.deriv_eq, deriv_const] at hda
    exact one_ne_zero hda.symm
  show D.polar (‖p.1‖, _, p.2) = _
  rw [D.polar_of_lt hr3, (D.flat _ hp).1, (D.flat _ hp).2, hda, mul_one]
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  · simp; linear_combination (1 + p.2 0 * D.σ) * hc
  · simp; linear_combination (1 + p.2 0 * D.σ) * hs
  · simp

/-- The track is a smooth map of the plane and the fibre. -/
theorem contDiff_plane : ContDiff ℝ ∞ D.plane := contDiff_iff_contDiffAt.2 fun q => by
  by_cases hq : q.1 = 0
  · have hp : ∀ i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        p.1 i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
    have hv : ∀ i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        p.2 i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hb : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        1 + p.2 0 * D.σ := contDiff_const.add ((hv 0).mul contDiff_const)
    exact ((contDiff_vec (hb.mul (hp 0)) (hb.mul (hp 1)) (hv 1)).prodMk
      (contDiff_const.sub ((hv 0).mul contDiff_const))).contDiffAt.congr_of_eventuallyEq
      (D.plane_eventuallyEq hq)
  · exact contDiffAt_polarMap D.contDiff_polar D.periodic_polar hq

/-- On the core the differential is bijective. -/
theorem bijective_fderiv_plane (p : EuclideanSpace ℝ (Fin 2)) :
    Bijective (fderiv ℝ D.plane (p, 0)) := by
  by_cases hp : p = 0
  · subst hp
    rw [(D.plane_eventuallyEq (q := (0, 0)) rfl).fderiv_eq]
    set f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      ((!₂[(1 + p.2 0 * D.σ) * p.1 0, (1 + p.2 0 * D.σ) * p.1 1, p.2 1] :
        EuclideanSpace ℝ (Fin 3)), D.S 0 - p.2 0 * D.σ) with hf
    have hdf : DifferentiableAt ℝ f 0 :=
      ((D.contDiff_plane.contDiffAt (x := ((0, 0) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq
        (D.plane_eventuallyEq (q := (0, 0)) rfl).symm).differentiableAt (by simp)
    have hinj : Injective (fderiv ℝ f 0) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a', b'⟩ h
      have hl : HasDerivAt (fun e : ℝ => e • ((a', b') :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (a', b') 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((a', b') :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      have hd : HasDerivAt (fun e : ℝ => f (e • ((a', b') :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) 0 0 := by
        have h1 := hdf.hasFDerivAt
        rw [show (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
          (0 : ℝ) • (a', b') by simp] at h1
        have h2 := h1.comp_hasDerivAt (0 : ℝ) hl
        rw [show ((0 : ℝ) • (a', b') : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 0
          by simp, h] at h2
        exact h2
      have hi : ∀ c : ℝ, HasDerivAt (fun e : ℝ => e * c) c 0 := fun c => by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
      have h1 := (hasDerivAt_vec
        ((((hi (b' 0)).mul_const D.σ).const_add 1).mul (hi (a' 0)))
        ((((hi (b' 0)).mul_const D.σ).const_add 1).mul (hi (a' 1))) (hi (b' 1))).unique
        (HasDerivAt.congr_of_eventuallyEq hd.fst (Eventually.of_forall fun e => by simp [hf]))
      have h2 := (((hi (b' 0)).mul_const D.σ).const_sub (D.S 0)).unique
        (HasDerivAt.congr_of_eventuallyEq hd.snd (Eventually.of_forall fun e => by simp [hf]))
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h1
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
      simp [left_ne_zero_of_mul_eq_one D.sq_σ] at e0 e1 e2 h2
      refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
      exacts [e0, e1, h2, e2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f 0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) × ℝ)) (by simp)).1 hinj⟩
  · have hz := toComplex_ne_zero hp
    have hp' : p = polarPoint ‖p‖ (toComplex p).arg := by
      have hnorm : ‖toComplex p‖ = ‖p‖ := by
        rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [toComplex, Complex.normSq_apply, sq]
      rw [← hnorm]
      refine PiLp.ext fun i => ?_
      fin_cases i
      · simp only [polarPoint]
        simp [Complex.norm_mul_cos_arg, toComplex]
      · simp only [polarPoint]
        simp [Complex.norm_mul_sin_arg, toComplex]
    rw [hp']
    exact bijective_fderiv_polarMap D.contDiff_polar D.periodic_polar (by simp)
      (norm_pos_iff.2 hp) (D.injective_fderiv_polar (norm_pos_iff.2 hp) _)

end FramedTrack

end Knot.AlexanderOne

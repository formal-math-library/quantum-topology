/-
A surface with collars at the ends, the cones in the collars, and their push-offs.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.LiftedCones
import Canon.Lemmas.Lasagna.GlTwo.Framing.Pushoff
import Canon.Lemmas.Lasagna.GlTwo.Framing.SurfaceCurrent

/-!
# Separation of a capped surface from its push-off

A surface of four-space is given collars `Φ e` of the spaces in which its boundary loops lie, the
surface being at non-negative heights in each.  It is capped by flat cones over the loops at
non-positive heights, and its push-off along a transverse field, whose first order at the boundary
is horizontal, by lifted cones.  For small parameters the two capped surfaces meet only in pairs
of cones of one collar, and there their edges are apart.

## Main definitions

* `Lasagna.GlTwo.IsCapped`: the setting.
* `Lasagna.GlTwo.pushedTop`: a pushed boundary loop in the coordinates of its collar.

## Main results

* `Lasagna.GlTwo.IsCapped.eventually_surface_ne`: the surface misses the lifted cones.
* `Lasagna.GlTwo.IsCapped.eventually_pushoff_ne_cone`: the push-off misses the flat cones.
* `Lasagna.GlTwo.IsCapped.eventually_segment_ne`: the segments to the linear push-off miss the
  loops.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {oS : Manifold.Orientation (𝓡∂ 2) S} {ι ν : S → R4} {E : Type} {m : ℕ} {p : Fin m → E}
  {Φ : E → R4 → R4} {η σ sgn : E → ℝ} {G : Fin m → ℝ → S} {x v : Fin m → ℝ → Space3}

/-- A framed surface with loops round its boundary, each in the zero slice of a collar, the
surface meeting the non-positive half of no collar elsewhere. -/
structure IsCapped (oS : Manifold.Orientation (𝓡∂ 2) S) (ι ν : S → R4) (p : Fin m → E)
    (Φ : E → R4 → R4) (η σ sgn : E → ℝ) (G : Fin m → ℝ → S) (x v : Fin m → ℝ → Space3) :
    Prop where
  /-- The surface is smooth. -/
  smooth : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι
  /-- It is embedded. -/
  injective : Injective ι
  /-- It is immersed. -/
  immersion : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) ι s)
  /-- The field is smooth. -/
  smooth_field : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ν
  /-- The field is nowhere tangent. -/
  transverse : ∀ s (w : TangentSpace (𝓡∂ 2) s), ν s ≠ (mfderiv (𝓡∂ 2) (𝓡 4) ι s w : R4)
  /-- The collars have room. -/
  pos : ∀ e, 0 < η e
  /-- The collars are smooth. -/
  smooth_collar : ∀ e, ContDiffOn ℝ ∞ (Φ e) (slab (η e))
  /-- They are injective. -/
  injective_collar : ∀ e, (slab (η e)).InjOn (Φ e)
  /-- Their signs are signs. -/
  sign_collar : ∀ e, σ e = 1 ∨ σ e = -1
  /-- Their Jacobians have these signs. -/
  det_pos : ∀ e, ∀ z ∈ slab (η e), 0 < σ e * LinearMap.det (fderiv ℝ (Φ e) z).toLinearMap
  /-- The loops run round the boundary with the signs of their ends. -/
  loops : IsBoundaryLoops oS G fun k => sgn (p k)
  /-- Their curves in the slice are smooth. -/
  smooth_curve : ∀ k, ContDiff ℝ ∞ (x k) ∧ ContDiff ℝ ∞ (v k)
  /-- They are periodic. -/
  periodic_curve : ∀ k, Periodic (x k) (2 * Real.pi) ∧ Periodic (v k) (2 * Real.pi)
  /-- They give the loops. -/
  apply_curve : ∀ k t, Φ (p k) (point4 0 (x k t)) = ι (G k t)
  /-- The field along a loop is horizontal. -/
  apply_field : ∀ k t, fderiv ℝ (Φ (p k)) (point4 0 (x k t)) (point4 0 (v k t)) = ν (G k t)
  /-- The lower halves of different collars are disjoint. -/
  disjoint : ∀ k l, p k ≠ p l → ∀ h ∈ Ioc (-1 : ℝ) 0, ∀ h' ∈ Ioc (-1 : ℝ) 0, ∀ a b,
    Φ (p k) (point4 h a) ≠ Φ (p l) (point4 h' b)
  /-- The surface meets a lower half only in its top. -/
  proper : ∀ k s h a, h ∈ Ioc (-1 : ℝ) 0 → ι s = Φ (p k) (point4 h a) → h = 0

/-- A pushed loop in the coordinates of its collar. -/
def pushedTop (ι ν : S → R4) (p : Fin m → E) (Φ : E → R4 → R4) (η : E → ℝ) (G : Fin m → ℝ → S)
    (a : ℝ) (k : Fin m) (t : ℝ) : R4 :=
  invFunOn (Φ (p k)) (slab (η (p k))) (pushoff ι ν a (G k t))

/-- The lifted cone over a pushed loop. -/
def pushedCone (ι ν : S → R4) (p : Fin m → E) (Φ : E → R4 → R4) (η : E → ℝ) (G : Fin m → ℝ → S)
    (c : Space3) (a : ℝ) (k : Fin m) : ℝ × ℝ → R4 :=
  liftedCone (-3 / 4) c (fun t => pushedTop ι ν p Φ η G a k t 0)
    fun t => spatial (pushedTop ι ν p Φ η G a k t)

theorem abs_coord_le_norm (z : R4) (i : Fin 4) : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i

theorem norm_spatial_le (z : R4) : ‖spatial z‖ ≤ ‖z‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [spatial]
  positivity

theorem point4_zero_right_norm_le (h : ℝ) : ‖point4 h 0‖ ≤ |h| :=
  (norm_point4_le h 0).trans (by simp)

theorem contDiff_point4_zero {n : WithTop ℕ∞} {x : ℝ → Space3} (hx : ContDiff ℝ n x) :
    ContDiff ℝ n fun t => point4 0 (x t) :=
  contDiff_point4.comp (contDiff_const.prodMk hx)

/-- Where a cone reaches the height zero it is spread out and lifted. -/
theorem lift_eq_one_of_height {h r : ℝ} (hh : h ≠ 0) (e : h * (1 - lift r) = 0) :
    lift r = 1 ∧ 5 / 8 < r := by
  have h1 : lift r = 1 := by linarith [(mul_eq_zero.1 e).resolve_left hh]
  refine ⟨h1, not_le.1 fun hle => ?_⟩
  rw [lift_of_le hle] at h1
  norm_num at h1

namespace IsCapped

variable (hC : IsCapped oS ι ν p Φ η σ sgn G x v)
include hC

theorem mem_slab_zero (k : Fin m) (a : Space3) : point4 0 a ∈ slab (η (p k)) :=
  ⟨by simp [point4], hC.pos _⟩

theorem isOpen_image (e : E) : IsOpen (Φ e '' slab (η e)) ∧
    ContDiffOn ℝ ∞ (invFunOn (Φ e) (slab (η e))) (Φ e '' slab (η e)) :=
  isOpen_image_and_contDiffOn_invFunOn (isOpen_slab _) (hC.smooth_collar e) (hC.injective_collar e)
    fun z hz h => (hC.det_pos e z hz).ne' (by rw [h, mul_zero])

theorem invFunOn_apply (e : E) {z : R4} (hz : z ∈ slab (η e)) :
    invFunOn (Φ e) (slab (η e)) (Φ e z) = z :=
  (hC.injective_collar e).leftInvOn_invFunOn hz

theorem mem_image (k : Fin m) (t : ℝ) : ι (G k t) ∈ Φ (p k) '' slab (η (p k)) :=
  ⟨_, hC.mem_slab_zero k _, hC.apply_curve k t⟩

theorem invFunOn_loop (k : Fin m) (t : ℝ) :
    invFunOn (Φ (p k)) (slab (η (p k))) (ι (G k t)) = point4 0 (x k t) := by
  rw [← hC.apply_curve k t, hC.invFunOn_apply _ (hC.mem_slab_zero k _)]

theorem continuous_loop (k : Fin m) : Continuous (G k) :=
  continuous_iff_continuousAt.2 fun t => (hC.loops.velocity k t).1.continuousAt

theorem pushedTop_zero (k : Fin m) (t : ℝ) :
    pushedTop ι ν p Φ η G 0 k t = point4 0 (x k t) := by
  rw [pushedTop, pushoff_zero, hC.invFunOn_loop]

theorem continuousAt_pushedTop (k : Fin m) (t : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => pushedTop ι ν p Φ η G z.1 k z.2) (0, t) := by
  have hc : Continuous fun z : ℝ × ℝ => pushoff ι ν z.1 (G k z.2) :=
    (continuous_pushoff hC.smooth.continuous hC.smooth_field.continuous).comp
      (continuous_fst.prodMk ((hC.continuous_loop k).comp continuous_snd))
  refine ContinuousAt.comp' ?_ hc.continuousAt
  exact (hC.isOpen_image _).2.continuousOn.continuousAt ((hC.isOpen_image _).1.mem_nhds
    (by simpa using hC.mem_image k t))

/-- Where the surface is in the image of a collar its height is not negative. -/
theorem height_nonneg (k : Fin m) {s : S} (hs : ι s ∈ Φ (p k) '' slab (η (p k))) :
    0 ≤ invFunOn (Φ (p k)) (slab (η (p k))) (ι s) 0 := by
  set z := invFunOn (Φ (p k)) (slab (η (p k))) (ι s)
  by_contra h
  have hz : z ∈ slab (η (p k)) := invFunOn_mem hs
  have := hC.proper k s (z 0) (spatial z) ⟨hz.1, (not_le.1 h).le⟩
    (by rw [point4_spatial]; exact (invFunOn_eq hs).symm)
  exact h this.ge

theorem fderiv_invFunOn (k : Fin m) (t : ℝ) :
    fderiv ℝ (invFunOn (Φ (p k)) (slab (η (p k)))) (ι (G k t)) (ν (G k t)) =
      point4 0 (v k t) := by
  set z := point4 0 (x k t)
  have hz : z ∈ slab (η (p k)) := hC.mem_slab_zero k _
  have hn := (isOpen_slab (η (p k))).mem_nhds hz
  have hΦ := ((hC.smooth_collar (p k)).differentiableOn (by simp) z hz).differentiableAt hn
  have hΨ : DifferentiableAt ℝ (invFunOn (Φ (p k)) (slab (η (p k)))) (Φ (p k) z) :=
    ((hC.isOpen_image (p k)).2.differentiableOn (by simp) _ ⟨z, hz, rfl⟩).differentiableAt
      ((hC.isOpen_image (p k)).1.mem_nhds ⟨z, hz, rfl⟩)
  have h := fderiv_comp z hΨ hΦ
  rw [show fderiv ℝ (invFunOn (Φ (p k)) (slab (η (p k))) ∘ Φ (p k)) z =
      ContinuousLinearMap.id ℝ R4 by
    have he : invFunOn (Φ (p k)) (slab (η (p k))) ∘ Φ (p k) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem hn fun y hy => hC.invFunOn_apply _ hy
    rw [he.fderiv_eq]
    exact fderiv_id] at h
  rw [← hC.apply_field k t, ← hC.apply_curve k t]
  exact (congrArg (fun T => T (point4 0 (v k t))) h).symm

/-- Near a boundary point: the first order of the push-off in the collar, and the distance of
pushed points. -/
theorem exists_local (k : Fin m) (t₀ : ℝ) :
    ∃ U ∈ 𝓝 (G k t₀), ∃ τ > 0, ∃ c > 0, ∀ s ∈ U, ∀ a : ℝ, |a| < τ →
      pushoff ι ν a s ∈ Φ (p k) '' slab (η (p k)) ∧
      ‖invFunOn (Φ (p k)) (slab (η (p k))) (pushoff ι ν a s) -
          invFunOn (Φ (p k)) (slab (η (p k))) (ι s) - a • point4 0 (v k t₀)‖ ≤ c / 4 * |a| ∧
      ∀ s' ∈ U, ∀ b : ℝ, |b| < τ → c * |a - b| ≤
        ‖invFunOn (Φ (p k)) (slab (η (p k))) (pushoff ι ν a s) -
          invFunOn (Φ (p k)) (slab (η (p k))) (pushoff ι ν b s')‖ := by
  set V := Φ (p k) '' slab (η (p k))
  set Ψ := invFunOn (Φ (p k)) (slab (η (p k)))
  set z₀ := point4 0 (x k t₀)
  obtain ⟨U₁, hU₁, c₁, hc₁, τ₁, hτ₁, h₁⟩ := exists_nhds_mul_abs_le hC.smooth hC.smooth_field
    (hC.immersion (G k t₀)) (hC.transverse _)
  obtain ⟨K, W, hW, hK⟩ := (((hC.smooth_collar (p k)).contDiffAt
    ((isOpen_slab _).mem_nhds (hC.mem_slab_zero k (x k t₀)))).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  set c := c₁ / (K + 1) with hc
  have hcp : 0 < c := div_pos hc₁ (by positivity)
  obtain ⟨U₂, hU₂, τ₂, hτ₂, h₂⟩ := exists_nhds_pushoff_approx hC.smooth.continuous
    hC.smooth_field.continuous (hC.isOpen_image (p k)).1 (hC.isOpen_image (p k)).2
    (hC.mem_image k t₀) (η := c / 4) (by positivity)
  have hΨc : ContinuousAt (fun z : ℝ × S => Ψ (pushoff ι ν z.1 z.2)) (0, G k t₀) := by
    refine ContinuousAt.comp' ?_
      (continuous_pushoff hC.smooth.continuous hC.smooth_field.continuous).continuousAt
    exact (hC.isOpen_image _).2.continuousOn.continuousAt ((hC.isOpen_image _).1.mem_nhds
      (by simpa using hC.mem_image k t₀))
  have hW' : ∀ᶠ z : ℝ × S in 𝓝 (0, G k t₀), Ψ (pushoff ι ν z.1 z.2) ∈ W :=
    hΨc.preimage_mem_nhds (by simpa [Ψ, hC.invFunOn_loop] using hW)
  obtain ⟨A, hA, U₃, hU₃, h₃⟩ := mem_nhds_prod_iff.1 hW'
  obtain ⟨τ₃, hτ₃, hA'⟩ := Metric.mem_nhds_iff.1 hA
  refine ⟨U₁ ∩ U₂ ∩ U₃, inter_mem (inter_mem hU₁ hU₂) hU₃, min τ₁ (min τ₂ τ₃),
    lt_min hτ₁ (lt_min hτ₂ hτ₃), c, hcp, fun s hs a ha => ?_⟩
  have hlt : ∀ {a : ℝ}, |a| < min τ₁ (min τ₂ τ₃) → |a| < τ₁ ∧ |a| < τ₂ ∧ |a| < τ₃ :=
    fun h => ⟨h.trans_le (min_le_left _ _),
      h.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have ha' := hlt ha
  obtain ⟨hm, happ⟩ := h₂ s hs.1.2 a ha'.2.1
  refine ⟨hm, ?_, fun s' hs' b hb => ?_⟩
  · rw [← hC.fderiv_invFunOn k t₀]
    exact happ
  have hb' := hlt hb
  obtain ⟨hm', -⟩ := h₂ s' hs'.1.2 b hb'.2.1
  have hball : ∀ {a : ℝ}, |a| < τ₃ → a ∈ A := fun h => hA' (by simpa [mem_ball] using h)
  have hl := hK.dist_le_mul _ (h₃ (mk_mem_prod (hball ha'.2.2) hs.2)) _
    (h₃ (mk_mem_prod (hball hb'.2.2) hs'.2))
  rw [invFunOn_eq hm, invFunOn_eq hm', dist_eq_norm, dist_eq_norm] at hl
  have h := ((h₁ s hs.1.1 s' hs'.1.1 a b ha'.1 hb'.1).1).trans hl
  rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (Ψ (pushoff ι ν a s) - Ψ (pushoff ι ν b s'))]

/-- Statements on a loop hold for all angles if for those of one period. -/
theorem forall_angle (k : Fin m) {P : S → Space3 → Space3 → Prop}
    (h : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), P (G k t) (x k t) (v k t)) (t : ℝ) :
    P (G k t) (x k t) (v k t) := by
  have hp : Periodic (fun t => (G k t, x k t, v k t)) (2 * Real.pi) := fun t => by
    simp [hC.loops.periodic k t, (hC.periodic_curve k).1 t, (hC.periodic_curve k).2 t]
  obtain ⟨u, hu, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
  simp only [Prod.mk.injEq] at e
  rw [e.1, e.2.1, e.2.2]
  exact h u (Ico_subset_Icc_self hu)

/-- The pushed tops are defined, close to the slice and away from a point off the curves. -/
theorem eventually_top (k : Fin m) {c : Space3} (hc : ∀ t, x k t ≠ c) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t, pushoff ι ν a (G k t) ∈ Φ (p k) '' slab (η (p k)) ∧
      |pushedTop ι ν p Φ η G a k t 0| < min (η (p k)) (1 / 4) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        (1 - u) • spatial (pushedTop ι ν p Φ η G a k t) + u • (x k t + a • v k t) ≠ c := by
  suffices h : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1,
      pushoff ι ν a (G k y.1) ∈ Φ (p k) '' slab (η (p k)) ∧
        |pushedTop ι ν p Φ η G a k y.1 0| < min (η (p k)) (1 / 4) ∧
        (1 - y.2) • spatial (pushedTop ι ν p Φ η G a k y.1) +
          y.2 • (x k y.1 + a • v k y.1) ≠ c by
    refine h.mono fun a ha t => hC.forall_angle k (P := fun s y w =>
      pushoff ι ν a s ∈ Φ (p k) '' slab (η (p k)) ∧
        |invFunOn (Φ (p k)) (slab (η (p k))) (pushoff ι ν a s) 0| < min (η (p k)) (1 / 4) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • spatial (invFunOn (Φ (p k)) (slab (η (p k)))
          (pushoff ι ν a s)) + u • (y + a • w) ≠ c) (fun t ht => ?_) t
    exact ⟨(ha (t, 0) ⟨ht, left_mem_Icc.2 zero_le_one⟩).1,
      (ha (t, 0) ⟨ht, left_mem_Icc.2 zero_le_one⟩).2.1, fun u hu => (ha (t, u) ⟨ht, hu⟩).2.2⟩
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y _ => ?_
  have hc1 : Continuous fun z : ℝ × ℝ × ℝ => pushoff ι ν z.1 (G k z.2.1) :=
    (continuous_pushoff hC.smooth.continuous hC.smooth_field.continuous).comp
      (continuous_fst.prodMk ((hC.continuous_loop k).comp (continuous_fst.comp continuous_snd)))
  have hc2 : ContinuousAt (fun z : ℝ × ℝ × ℝ => pushedTop ι ν p Φ η G z.1 k z.2.1) (0, y) :=
    ContinuousAt.comp' (g := fun z : ℝ × ℝ => pushedTop ι ν p Φ η G z.1 k z.2)
      (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (hC.continuousAt_pushedTop k y.1)
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have cu : Continuous fun z : ℝ × ℝ × ℝ => z.2.2 := continuous_snd.comp continuous_snd
  have cw : Continuous fun z : ℝ × ℝ × ℝ => x k z.2.1 + z.1 • v k z.2.1 :=
    ((hC.smooth_curve k).1.continuous.comp (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul
        ((hC.smooth_curve k).2.continuous.comp (continuous_fst.comp continuous_snd)))
  refine Eventually.and (hc1.continuousAt.preimage_mem_nhds
    ((hC.isOpen_image (p k)).1.mem_nhds ?_)) (Eventually.and ?_ ?_)
  · show pushoff ι ν 0 (G k y.1) ∈ _
    rw [pushoff_zero]
    exact hC.mem_image k y.1
  · refine ((continuous_coord 0).continuousAt.comp' hc2).abs.preimage_mem_nhds (Iio_mem_nhds ?_)
    simp [hC.pushedTop_zero, hC.pos]
  · refine ContinuousAt.eventually_ne (((continuous_const.sub cu).continuousAt.smul
      (spatial.continuous.continuousAt.comp' hc2)).add (cu.smul cw).continuousAt) ?_
    simpa [hC.pushedTop_zero, ← add_smul] using hc y.1

/-- **The surface misses the lifted cones.** -/
theorem eventually_surface_ne [CompactSpace S] (k : Fin m) {c : Space3} :
    ∀ᶠ a in 𝓝 (0 : ℝ), a ≠ 0 → ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
      ι s ≠ Φ (p k) (pushedCone ι ν p Φ η G c a k (r, t)) := by
  suffices h : ∀ᶠ a in 𝓝 (0 : ℝ),
      ∀ y ∈ (univ : Set S) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)), a ≠ 0 →
        ι y.1 ≠ Φ (p k) (pushedCone ι ν p Φ η G c a k y.2) by
    refine h.mono fun a ha h0 s r hr t => hC.forall_angle k (P := fun s' _ _ => ι s ≠ Φ (p k)
      (point4 (-3 / 4 * (1 - lift r) +
          lift r * invFunOn (Φ (p k)) (slab (η (p k))) (pushoff ι ν a s') 0)
        (c + spread r • (spatial (invFunOn (Φ (p k)) (slab (η (p k))) (pushoff ι ν a s')) - c))))
      (fun t ht => ha (s, r, t) ⟨mem_univ _, hr, ht⟩ h0) t
  refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
    |>.eventually_forall_of_forall_eventually fun y _ => ?_
  obtain ⟨s₀, r₀, t₀⟩ := y
  have h1 : pushedCone ι ν p Φ η G c 0 k (r₀, t₀) = flatCone (-3 / 4) c (x k) (r₀, t₀) := by
    simp [pushedCone, liftedCone, flatCone, hC.pushedTop_zero, point4_zero]
  by_cases hne : ι s₀ = Φ (p k) (flatCone (-3 / 4) c (x k) (r₀, t₀))
  swap
  · have hin : flatCone (-3 / 4) c (x k) (r₀, t₀) ∈ slab (η (p k)) :=
      flatCone_mem_slab (by norm_num) (by norm_num) (hC.pos _) c _ _
    have hcone : ContinuousAt (fun z : ℝ × S × ℝ × ℝ =>
        pushedCone ι ν p Φ η G c z.1 k z.2.2) (0, s₀, r₀, t₀) := by
      have hr : Continuous fun z : ℝ × S × ℝ × ℝ => z.2.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_snd)
      have hT : ContinuousAt (fun z : ℝ × S × ℝ × ℝ => pushedTop ι ν p Φ η G z.1 k z.2.2.2)
          (0, s₀, r₀, t₀) :=
        ContinuousAt.comp' (g := fun z : ℝ × ℝ => pushedTop ι ν p Φ η G z.1 k z.2)
          (f := fun z : ℝ × S × ℝ × ℝ => (z.1, z.2.2.2)) (hC.continuousAt_pushedTop k t₀)
          (continuous_fst.prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
      have hl := (contDiff_lift.continuous.comp hr).continuousAt (x := (0, s₀, r₀, t₀))
      exact (contDiff_point4 (n := 0)).continuous.continuousAt.comp'
        (((continuousAt_const.mul (continuousAt_const.sub hl)).add
          (hl.mul ((continuous_coord 0).continuousAt.comp' hT))).prodMk
        (continuousAt_const.add ((contDiff_spread.continuous.comp hr).continuousAt.smul
          ((spatial.continuous.continuousAt.comp' hT).sub continuousAt_const))))
    have hΦc : ContinuousAt (Φ (p k)) (pushedCone ι ν p Φ η G c 0 k (r₀, t₀)) := by
      rw [h1]
      exact (hC.smooth_collar _).continuousOn.continuousAt ((isOpen_slab _).mem_nhds hin)
    have c1 : Continuous fun z : ℝ × S × ℝ × ℝ => ι z.2.1 :=
      hC.smooth.continuous.comp (continuous_fst.comp continuous_snd)
    refine ((c1.continuousAt.sub (ContinuousAt.comp' (g := Φ (p k)) hΦc hcone)).eventually_ne
      (?_ : _ ≠ (0 : R4))).mono fun _ h _ e => h (sub_eq_zero.2 e)
    simp only [Pi.sub_apply, sub_ne_zero, h1]
    exact hne
  · have hh : -3 / 4 * (1 - lift r₀) = 0 := hC.proper k s₀ _ _
      ⟨by nlinarith [(lift_mem_Icc r₀).1, (lift_mem_Icc r₀).2],
        by nlinarith [(lift_mem_Icc r₀).1, (lift_mem_Icc r₀).2]⟩ hne
    obtain ⟨hl, hr₀⟩ := lift_eq_one_of_height (by norm_num) hh
    have hs₀ : s₀ = G k t₀ := hC.injective (hne.trans (by
      rw [← hC.apply_curve k t₀]
      simp [flatCone, hl, spread_of_ge (show (3 / 8 : ℝ) ≤ r₀ by linarith)]))
    subst hs₀
    obtain ⟨U, hU, τ, hτ, d, hd, hloc⟩ := hC.exists_local k t₀
    have hG : ∀ᶠ t in 𝓝 t₀, G k t ∈ U := (hC.continuous_loop k).continuousAt.preimage_mem_nhds hU
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0 : ℝ) hτ)
      (prod_mem_nhds hU (prod_mem_nhds (Ioi_mem_nhds hr₀) hG)),
      (ContinuousAt.comp' (g := fun z : ℝ × ℝ => pushedTop ι ν p Φ η G z.1 k z.2)
        (f := fun z : ℝ × S × ℝ × ℝ => (z.1, z.2.2.2)) (hC.continuousAt_pushedTop k t₀)
        (continuous_fst.prodMk (continuous_snd.comp
          (continuous_snd.comp continuous_snd))).continuousAt).preimage_mem_nhds
        (((continuous_coord 0).continuousAt.abs).preimage_mem_nhds
          (Iio_mem_nhds (show |pushedTop ι ν p Φ η G 0 k t₀ 0| < min (η (p k)) (3 / 4) by
            simp [hC.pushedTop_zero, point4_zero, hC.pos])))]
      with ⟨a, s, r, t⟩ ⟨ha, hs, hr, ht⟩ hk h0 e
    have hk : |pushedTop ι ν p Φ η G a k t 0| < min (η (p k)) (3 / 4) := hk
    have ha' : |a| < τ := by simpa [mem_ball] using ha
    have h0τ : |(0 : ℝ)| < τ := by simpa using hτ
    set z := pushedTop ι ν p Φ η G a k t
    obtain ⟨-, happ, -⟩ := hloc _ ht a ha'
    rw [hC.invFunOn_loop] at happ
    have hz0 : |z 0| ≤ d / 4 * |a| := by
      have := (abs_coord_le_norm _ 0).trans happ
      simpa [z, pushedTop, point4_zero] using this
    have hsp : spread r = 1 := spread_of_ge (by linarith [show (5 : ℝ) / 8 < r from hr])
    set h' := -3 / 4 * (1 - lift r) + lift r * z 0
    have hcone : pushedCone ι ν p Φ η G c a k (r, t) = point4 h' (spatial z) := by
      simp [pushedCone, liftedCone, hsp, z, h']
    have hin : point4 h' (spatial z) ∈ slab (η (p k)) := hcone ▸
      liftedCone_mem_slab (by norm_num) (by norm_num) c _ _
        (hk.trans_le (min_le_min le_rfl (by norm_num)))
    have hs' : ι s = Φ (p k) (point4 h' (spatial z)) := e.trans (congrArg _ hcone)
    have hh' : 0 ≤ h' := by
      have := hC.height_nonneg k (s := s) ⟨_, hin, hs'.symm⟩
      rwa [hs', hC.invFunOn_apply _ hin] at this
    have hgap : |h' - z 0| ≤ |z 0| := by
      obtain ⟨h1, -⟩ := abs_lt.1 (hk.trans_le (min_le_right _ _))
      have hl := lift_mem_Icc r
      have hle : 0 ≤ (1 - lift r) * (z 0 + 3 / 4) :=
        mul_nonneg (sub_nonneg.2 hl.2) (by linarith)
      have e : h' - z 0 = -((1 - lift r) * (z 0 + 3 / 4)) := by simp only [h']; ring
      rw [abs_le]
      constructor <;> linarith [le_abs_self (z 0), neg_abs_le (z 0)]
    obtain ⟨-, -, hdist⟩ := hloc s hs 0 h0τ
    have hd' := hdist _ ht a ha'
    rw [pushoff_zero, hs', hC.invFunOn_apply _ hin, zero_sub, abs_neg] at hd'
    have hlast : d * |a| ≤ |h' - z 0| := by
      refine hd'.trans ?_
      show ‖point4 h' (spatial z) - z‖ ≤ _
      conv_lhs => arg 1; arg 2; rw [← point4_spatial z]
      rw [point4_sub, sub_self]
      exact point4_zero_right_norm_le _
    nlinarith [abs_pos.2 h0]

/-- **The push-off misses the flat cones.** -/
theorem eventually_pushoff_ne_cone [CompactSpace S] (k : Fin m) {c : Space3} :
    ∀ᶠ a in 𝓝 (0 : ℝ), a ≠ 0 → ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
      pushoff ι ν a s ≠ Φ (p k) (flatCone (-1 / 2) c (x k) (r, t)) := by
  suffices h : ∀ᶠ a in 𝓝 (0 : ℝ),
      ∀ y ∈ (univ : Set S) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)), a ≠ 0 →
        pushoff ι ν a y.1 ≠ Φ (p k) (flatCone (-1 / 2) c (x k) y.2) by
    exact h.mono fun a ha h0 s r hr t => hC.forall_angle k (P := fun _ y _ =>
      pushoff ι ν a s ≠ Φ (p k) (point4 (-1 / 2 * (1 - lift r)) (c + spread r • (y - c))))
      (fun t ht => ha (s, r, t) ⟨mem_univ _, hr, ht⟩ h0) t
  refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
    |>.eventually_forall_of_forall_eventually fun y _ => ?_
  obtain ⟨s₀, r₀, t₀⟩ := y
  by_cases hne : ι s₀ = Φ (p k) (flatCone (-1 / 2) c (x k) (r₀, t₀))
  swap
  · have hin : flatCone (-1 / 2) c (x k) (r₀, t₀) ∈ slab (η (p k)) :=
      flatCone_mem_slab (by norm_num) (by norm_num) (hC.pos _) c _ _
    have c1 : ContinuousAt (fun z : ℝ × S × ℝ × ℝ => pushoff ι ν z.1 z.2.1) (0, s₀, r₀, t₀) :=
      ((continuous_pushoff hC.smooth.continuous hC.smooth_field.continuous).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
    have hflat : Continuous (flatCone (-1 / 2) c (x k)) :=
      (contDiff_flatCone (n := 1) (-1 / 2) c
        ((hC.smooth_curve k).1.of_le (by simp))).continuous
    have hΦc : ContinuousAt (Φ (p k)) (flatCone (-1 / 2) c (x k) (r₀, t₀)) :=
      (hC.smooth_collar (p k)).continuousOn.continuousAt ((isOpen_slab _).mem_nhds hin)
    have c3 : ContinuousAt (fun z : ℝ × S × ℝ × ℝ => flatCone (-1 / 2) c (x k) z.2.2)
        (0, s₀, r₀, t₀) := (hflat.comp (continuous_snd.comp continuous_snd)).continuousAt
    have c2 : ContinuousAt (fun z : ℝ × S × ℝ × ℝ =>
        Φ (p k) (flatCone (-1 / 2) c (x k) z.2.2)) (0, s₀, r₀, t₀) :=
      ContinuousAt.comp' (g := Φ (p k))
        (f := fun z : ℝ × S × ℝ × ℝ => flatCone (-1 / 2) c (x k) z.2.2) hΦc c3
    refine ((c1.sub c2).eventually_ne (?_ : _ ≠ (0 : R4))).mono fun _ h _ e => h (sub_eq_zero.2 e)
    simp only [Pi.sub_apply, sub_ne_zero, pushoff_zero]
    exact hne
  · have hh : -1 / 2 * (1 - lift r₀) = 0 := hC.proper k s₀ _ _
      ⟨by nlinarith [(lift_mem_Icc r₀).1, (lift_mem_Icc r₀).2],
        by nlinarith [(lift_mem_Icc r₀).1, (lift_mem_Icc r₀).2]⟩ hne
    obtain ⟨hl, hr₀⟩ := lift_eq_one_of_height (by norm_num) hh
    have hs₀ : s₀ = G k t₀ := hC.injective (hne.trans (by
      rw [← hC.apply_curve k t₀]
      simp [flatCone, hl, spread_of_ge (show (3 / 8 : ℝ) ≤ r₀ by linarith)]))
    subst hs₀
    obtain ⟨U, hU, τ, hτ, d, hd, hloc⟩ := hC.exists_local k t₀
    have hG : ∀ᶠ t in 𝓝 t₀, G k t ∈ U := (hC.continuous_loop k).continuousAt.preimage_mem_nhds hU
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0 : ℝ) hτ)
      (prod_mem_nhds hU (prod_mem_nhds (Ioi_mem_nhds hr₀) hG))]
      with ⟨a, s, r, t⟩ ⟨ha, hs, hr, ht⟩ h0 e
    have ha' : |a| < τ := by simpa [mem_ball] using ha
    have h0τ : |(0 : ℝ)| < τ := by simpa using hτ
    have hsp : spread r = 1 := spread_of_ge (by linarith [show (5 : ℝ) / 8 < r from hr])
    set h := -1 / 2 * (1 - lift r)
    have hcone : flatCone (-1 / 2) c (x k) (r, t) = point4 h (x k t) := by
      simp [flatCone, hsp, h]
    have hin : point4 h (x k t) ∈ slab (η (p k)) := hcone ▸
      flatCone_mem_slab (by norm_num) (by norm_num) (hC.pos _) c _ _
    have hs' : pushoff ι ν a s = Φ (p k) (point4 h (x k t)) := e.trans (congrArg _ hcone)
    obtain ⟨hm, -, -⟩ := hloc s hs 0 h0τ
    rw [pushoff_zero] at hm
    obtain ⟨-, happ, hdist⟩ := hloc s hs a ha'
    rw [hs', hC.invFunOn_apply _ hin] at happ hdist
    have hlow : -(d / 4 * |a|) ≤ h := by
      have h1 := (abs_coord_le_norm _ 0).trans happ
      simp only [PiLp.sub_apply, PiLp.smul_apply, point4_zero, smul_zero, sub_zero] at h1
      linarith [hC.height_nonneg k hm, (abs_le.1 h1).1]
    have hhigh : h ≤ 0 := by
      show -1 / 2 * (1 - lift r) ≤ 0
      linarith [(lift_mem_Icc r).2]
    have hd' := hdist _ ht 0 h0τ
    rw [pushoff_zero, hC.invFunOn_loop, sub_zero, point4_sub, sub_self, sub_zero] at hd'
    have := hd'.trans (point4_zero_right_norm_le h)
    rw [abs_of_nonpos hhigh] at this
    nlinarith [abs_pos.2 h0]

/-- **The segments from a pushed loop to the linear push-off miss the loops.** -/
theorem eventually_segment_ne (k l : Fin m) (he : p k = p l) :
    ∀ᶠ a in 𝓝 (0 : ℝ), a ≠ 0 → ∀ s t, ∀ u ∈ Icc (0 : ℝ) 1,
      x k s ≠ (1 - u) • spatial (pushedTop ι ν p Φ η G a l t) + u • (x l t + a • v l t) := by
  suffices h : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1), a ≠ 0 →
        x k y.1 ≠ (1 - y.2.2) • spatial (pushedTop ι ν p Φ η G a l y.2.1) +
          y.2.2 • (x l y.2.1 + a • v l y.2.1) by
    refine h.mono fun a ha h0 s t u hu => hC.forall_angle l (P := fun g y w => x k s ≠
      (1 - u) • spatial (invFunOn (Φ (p l)) (slab (η (p l))) (pushoff ι ν a g)) +
        u • (y + a • w)) (fun t ht => hC.forall_angle k (P := fun _ y _ => y ≠
      (1 - u) • spatial (invFunOn (Φ (p l)) (slab (η (p l))) (pushoff ι ν a (G l t))) +
        u • (x l t + a • v l t)) (fun s hs => ha (s, t, u) ⟨hs, ht, hu⟩ h0) s) t
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    |>.eventually_forall_of_forall_eventually fun y hy => ?_
  obtain ⟨s₀, t₀, u₀⟩ := y
  by_cases hne : x k s₀ = x l t₀
  swap
  · have ct : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have cu : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hT : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => pushedTop ι ν p Φ η G z.1 l z.2.2.1)
        (0, s₀, t₀, u₀) :=
      ContinuousAt.comp' (g := fun z : ℝ × ℝ => pushedTop ι ν p Φ η G z.1 l z.2)
        (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.2.1)) (hC.continuousAt_pushedTop l t₀)
        (continuous_fst.prodMk ct).continuousAt
    have hcz : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => x k z.2.1 -
        ((1 - z.2.2.2) • spatial (pushedTop ι ν p Φ η G z.1 l z.2.2.1) +
          z.2.2.2 • (x l z.2.2.1 + z.1 • v l z.2.2.1))) (0, s₀, t₀, u₀) :=
      (((hC.smooth_curve k).1.continuous.comp
        (continuous_fst.comp continuous_snd)).continuousAt).sub
        (((continuous_const.sub cu).continuousAt.smul
          (spatial.continuous.continuousAt.comp' hT)).add
          (cu.smul (((hC.smooth_curve l).1.continuous.comp ct).add (continuous_fst.smul
            ((hC.smooth_curve l).2.continuous.comp ct)))).continuousAt)
    refine (hcz.eventually_ne (?_ : _ ≠ (0 : Space3))).mono fun _ h _ e => h (sub_eq_zero.2 e)
    simpa [hC.pushedTop_zero, ← add_smul, sub_eq_zero] using hne
  · have hG₀ : G k s₀ = G l t₀ := hC.injective (by
      rw [← hC.apply_curve k s₀, ← hC.apply_curve l t₀, he, hne])
    obtain ⟨U, hU, τ, hτ, d, hd, hloc⟩ := hC.exists_local l t₀
    have hk : ∀ᶠ s in 𝓝 s₀, G k s ∈ U :=
      (hC.continuous_loop k).continuousAt.preimage_mem_nhds (hG₀ ▸ hU)
    have hl : ∀ᶠ t in 𝓝 t₀, G l t ∈ U ∧ ‖v l t₀ - v l t‖ ≤ d / 4 := by
      refine Eventually.and ((hC.continuous_loop l).continuousAt.preimage_mem_nhds hU) ?_
      filter_upwards [(hC.smooth_curve l).2.continuous.continuousAt.preimage_mem_nhds
        (closedBall_mem_nhds (v l t₀) (show 0 < d / 4 by positivity))] with t ht
      rw [norm_sub_rev, ← dist_eq_norm]
      exact ht
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0 : ℝ) hτ)
      (prod_mem_nhds hk (prod_mem_nhds hl (continuous_abs.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show |u₀| < 5 / 4 by
          rw [abs_of_nonneg hy.2.2.1]; linarith [hy.2.2.2])))))]
      with ⟨a, s, t, u⟩ ⟨ha, hs, ht, hu54⟩ h0 e
    have ha' : |a| < τ := by simpa [mem_ball] using ha
    have h0τ : |(0 : ℝ)| < τ := by simpa using hτ
    set z := pushedTop ι ν p Φ η G a l t
    obtain ⟨-, happ, hdist⟩ := hloc _ ht.1 a ha'
    rw [hC.invFunOn_loop] at happ
    change ‖z - point4 0 (x l t) - a • point4 0 (v l t₀)‖ ≤ _ at happ
    have hd' := hdist _ hs 0 h0τ
    rw [pushoff_zero, sub_zero, ← he, hC.invFunOn_loop, he] at hd'
    change d * |a| ≤ ‖z - point4 0 (x k s)‖ at hd'
    have hz0 : |z 0| ≤ d / 4 * |a| := by
      have := (abs_coord_le_norm _ 0).trans happ
      simpa [point4_zero] using this
    have hzx : ‖spatial z - x l t - a • v l t₀‖ ≤ d / 4 * |a| := by
      have := (norm_spatial_le _).trans happ
      simpa using this
    -- the pushed point is within three quarters of the distance it must keep
    set B := (1 - u) • spatial z + u • (x l t + a • v l t)
    have hu : ‖u • (spatial z - x l t - a • v l t₀) + (u * a) • (v l t₀ - v l t)‖ ≤
        |u| * (d / 2 * |a|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg u, abs_nonneg a,
        mul_le_mul_of_nonneg_left hzx (abs_nonneg u),
        mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (abs_nonneg u) (abs_nonneg a))]
    have hnorm : ‖z - point4 0 (x k s)‖ ≤ |z 0| + ‖spatial z - B‖ := by
      conv_lhs => arg 1; arg 1; rw [← point4_spatial z]
      rw [point4_sub, sub_zero, show x k s = B from e]
      exact norm_point4_le _ _
    have heq : spatial z - B =
        u • (spatial z - x l t - a • v l t₀) + (u * a) • (v l t₀ - v l t) := by
      simp only [B]
      module
    rw [heq] at hnorm
    have hu1 : |u| * (d / 2 * |a|) ≤ 5 / 4 * (d / 2 * |a|) :=
      mul_le_mul_of_nonneg_right (le_of_lt hu54) (by positivity)
    nlinarith [abs_pos.2 h0]

end IsCapped

end Lasagna.GlTwo

end

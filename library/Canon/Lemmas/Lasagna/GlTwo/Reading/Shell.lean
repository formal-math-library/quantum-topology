/-
A reading of a cobordism put in a shell about the origin.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile
import Canon.Lemmas.Lasagna.GlTwo.Reading.SkyFrame
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Readings of shells

A diagram whose one ball is the ball of radius `r` about the origin and whose surface consists of
the points `((1 - t) r + t) • skyPoint x`, for `(x, t)` on a cobordism, is read by a cone point at
height `-1`: near it the inner sphere is seen in directions from the point, from the height `-3/4`
the space is the sphere and between the heights `-21/32` and `-3/32` the shell is crossed.

## Main definitions and results

* `Lasagna.GlTwo.IsShellOver E r S`: such diagrams.
* `Lasagna.GlTwo.shellMap`: the map, with `IsShellOver.shellMap_mem_iff`: its preimage of the
  surface.
* `IsShellOver.reading`: the reading.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-! ### The heights -/

/-- The time of the cobordism at a height of the reading. -/
def shellTime (t : ℝ) : ℝ := restProfile (4 * t / 3 + 1)

/-- The factor by which space is scaled at a height of the reading. -/
def shellScale (t : ℝ) : ℝ := t + 1 + Knot.smoothStep (-7 / 8) (-3 / 4) t * -t

theorem contDiff_shellTime : ContDiff ℝ ∞ shellTime :=
  contDiff_restProfile.comp (((contDiff_const.mul contDiff_id).div_const 3).add contDiff_const)

theorem shellTime_mem_Icc (t : ℝ) : shellTime t ∈ Icc (0 : ℝ) 1 := restProfile_mem_Icc _

theorem shellTime_of_le {t : ℝ} (ht : t ≤ -21 / 32) : shellTime t = 0 :=
  restProfile_of_le (by linarith)

theorem shellTime_of_ge {t : ℝ} (ht : -3 / 32 ≤ t) : shellTime t = 1 :=
  restProfile_of_ge (by linarith)

theorem hasDerivAt_shellTime (t : ℝ) :
    HasDerivAt shellTime (4 / 3 * deriv restProfile (4 * t / 3 + 1)) t :=
  (((contDiff_restProfile.differentiable (by simp) _).hasDerivAt.comp t
    ((((hasDerivAt_id' t).const_mul 4).div_const 3).add_const 1))).congr_deriv (by ring)

theorem deriv_shellTime_nonneg (t : ℝ) : 0 ≤ deriv shellTime t := by
  rw [(hasDerivAt_shellTime t).deriv]
  exact mul_nonneg (by norm_num) (deriv_restProfile_nonneg _)

/-- Either the time moves or the height lies in one of the rests. -/
theorem deriv_shellTime_ne_or (t : ℝ) :
    deriv shellTime t ≠ 0 ∨ t ≤ -21 / 32 ∨ -3 / 32 ≤ t := by
  by_cases h : t ≤ -21 / 32 ∨ -3 / 32 ≤ t
  · exact Or.inr h
  · push Not at h
    rw [(hasDerivAt_shellTime t).deriv]
    exact Or.inl (mul_ne_zero (by norm_num)
      (deriv_restProfile_pos (by linarith) (by linarith)).ne')

theorem contDiff_shellScale : ContDiff ℝ ∞ shellScale :=
  (contDiff_id.add contDiff_const).add ((Knot.contDiff_smoothStep _ _).mul contDiff_id.neg)

theorem shellScale_of_le {t : ℝ} (ht : t ≤ -7 / 8) : shellScale t = t + 1 := by
  rw [shellScale, Knot.smoothStep_of_le (by norm_num) ht, zero_mul, add_zero]

theorem shellScale_of_ge {t : ℝ} (ht : -3 / 4 ≤ t) : shellScale t = 1 := by
  rw [shellScale, Knot.smoothStep_of_ge (by norm_num) ht]
  ring

theorem shellScale_pos {t : ℝ} (ht : -1 < t) : 0 < shellScale t := by
  rcases le_or_gt (-3 / 4) t with h | h
  · rw [shellScale_of_ge h]; norm_num
  · rw [shellScale]
    nlinarith [Knot.smoothStep_nonneg (-7 / 8 : ℝ) (-3 / 4) t]

theorem shellScale_le_one (t : ℝ) : shellScale t ≤ 1 := by
  rcases le_or_gt (-3 / 4) t with h | h
  · rw [shellScale_of_ge h]
  · rw [shellScale]
    nlinarith [Knot.smoothStep_le_one (-7 / 8 : ℝ) (-3 / 4) t]

/-! ### The map -/

/-- The map of the reading. -/
def shellMap (r : ℝ) (z : R3 × ℝ) : E4 :=
  ((1 - shellTime z.2) * r + shellTime z.2) • (skyPoint ((shellScale z.2)⁻¹ • z.1) : E4)

theorem contDiffOn_shellMap (r : ℝ) : ContDiffOn ℝ ∞ (shellMap r) {z | -1 < z.2} := by
  have h1 : ContDiff ℝ ∞ fun z : R3 × ℝ => shellTime z.2 := contDiff_shellTime.comp contDiff_snd
  have h2 : ContDiffOn ℝ ∞ (fun z : R3 × ℝ => (shellScale z.2)⁻¹) {z | -1 < z.2} :=
    (contDiff_shellScale.comp contDiff_snd).contDiffOn.inv fun z hz => (shellScale_pos hz).ne'
  exact (((contDiff_const.sub h1).mul contDiff_const).add h1).contDiffOn.smul
    (contDiff_coe_skyPoint.comp_contDiffOn (h2.smul contDiff_fst.contDiffOn))

/-- The differential of the map: a radial part and one along the sphere. -/
theorem exists_fderiv_shellMap (r : ℝ) {z : R3 × ℝ} (hz : -1 < z.2) :
    ∃ w : R3, ∀ v : R3 × ℝ, fderiv ℝ (shellMap r) z v =
      (deriv shellTime z.2 * (1 - r) * v.2) • (skyPoint ((shellScale z.2)⁻¹ • z.1) : E4) +
        ((1 - shellTime z.2) * r + shellTime z.2) •
          fderiv ℝ (fun u : R3 => (skyPoint u : E4)) ((shellScale z.2)⁻¹ • z.1)
            ((shellScale z.2)⁻¹ • v.1 + v.2 • w) := by
  set c' : ℝ := -deriv shellScale z.2 / shellScale z.2 ^ 2
  refine ⟨c' • z.1, fun v => ?_⟩
  have hσ : HasFDerivAt (fun y : R3 × ℝ => (shellScale y.2)⁻¹)
      (c' • ContinuousLinearMap.snd ℝ R3 ℝ) z :=
    (((contDiff_shellScale.differentiable (by simp) z.2).hasDerivAt.inv
      (shellScale_pos hz).ne').comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z)) :)
  have hτ : HasFDerivAt (fun y : R3 × ℝ => (1 - shellTime y.2) * r + shellTime y.2)
      ((deriv shellTime z.2 * (1 - r)) • ContinuousLinearMap.snd ℝ R3 ℝ) z :=
    ((((((contDiff_shellTime.differentiable (by simp) z.2).hasDerivAt.const_sub 1).mul_const
      r).add (contDiff_shellTime.differentiable (by simp) z.2).hasDerivAt).congr_deriv
        (show _ = deriv shellTime z.2 * (1 - r) by ring)).comp_hasFDerivAt z
          (hasFDerivAt_snd (𝕜 := ℝ) (p := z)) :)
  have h : HasFDerivAt (shellMap r) _ z := hτ.smul
    ((contDiff_coe_skyPoint.differentiable (by simp) _).hasFDerivAt.comp z
      (hσ.smul hasFDerivAt_fst))
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, smul_smul]
  rw [add_comm]
  congr 3
  rw [mul_comm]

/-- Horizontal vectors go along the sphere. -/
theorem fderiv_shellMap_horizontal (r : ℝ) {z : R3 × ℝ} (hz : -1 < z.2) (a : R3) :
    fderiv ℝ (shellMap r) z (a, 0) = ((1 - shellTime z.2) * r + shellTime z.2) •
      fderiv ℝ (fun u : R3 => (skyPoint u : E4)) ((shellScale z.2)⁻¹ • z.1)
        ((shellScale z.2)⁻¹ • a) := by
  obtain ⟨w, hw⟩ := exists_fderiv_shellMap r hz
  simp [hw]

/-! ### Shells -/

/-- The diagram is a shell over the cobordism: its ball is the ball of radius `r` about the origin
and its surface consists of the points of the shell that stand for the points of the cobordism. -/
structure IsShellOver {K T : SphereLink} (E : Lasagna.Diagram (fun _ : Unit => K) T) (r : ℝ)
    {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- It is less than one. -/
  radius_lt : r < 1
  /-- The ball scales by the radius. -/
  ball_eq : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p
  /-- The points of the surface. -/
  carrier_eq : E.surface.carrier =
    (fun z : R3 × ℝ => ((1 - z.2) * r + z.2) • (skyPoint z.1 : E4)) '' S.surface

namespace IsShellOver

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S)
include h

theorem weight_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * r + t := by
  nlinarith [h.radius_pos, h.radius_lt, ht.1, ht.2]

/-- The point of the shell at a time and a point of space is on the surface just for the points
of the cobordism. -/
theorem smul_skyPoint_mem_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : R3) :
    ((1 - t) * r + t) • (skyPoint x : E4) ∈ E.surface.carrier ↔ (x, t) ∈ S.carrier := by
  rw [h.carrier_eq]
  refine ⟨?_, fun hx => ⟨(x, t), ⟨hx, ht⟩, rfl⟩⟩
  rintro ⟨⟨y, u⟩, ⟨hy, hu⟩, e⟩
  have hn : ∀ v : R3, ‖(skyPoint v : E4)‖ = 1 := fun v =>
    mem_sphere_zero_iff_norm.1 (skyPoint v).2
  have hw : (1 - u) * r + u = (1 - t) * r + t := by
    have := congrArg (fun v => ‖v‖) e
    simpa [norm_smul, hn, abs_of_pos (h.weight_pos ht), abs_of_pos (h.weight_pos hu)] using this
  obtain rfl : u = t := by nlinarith [h.radius_lt]
  obtain rfl : y = x :=
    skyPoint_injective (Subtype.ext (smul_right_injective E4 (h.weight_pos ht).ne' e))
  exact hy

/-- The inner link runs along the first link of the cobordism. -/
theorem skyPoint_mem_inner_iff (x : R3) : skyPoint x ∈ K.carrier ↔ x ∈ L.2.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  rw [← (hb 0 hε).1 x, ← h.smul_skyPoint_mem_iff (left_mem_Icc.2 zero_le_one) x,
    show ((1 - (0 : ℝ)) * r + 0) = r by ring]
  have e : (E.ball ()).sphereMap (skyPoint x) = r • (skyPoint x : E4) :=
    h.ball_eq _ (sphere_subset_closedBall (skyPoint x).2)
  refine ⟨fun hx => e ▸ ((E.inter_image' ()).symm.subset ⟨_, hx, rfl⟩).1, fun hx => ?_⟩
  obtain ⟨q, hq, hqe⟩ := (E.inter_image' ()).subset
    ⟨hx, _, sphere_subset_closedBall (skyPoint x).2, e⟩
  rw [show (E.ball ()).sphereMap q = r • (q : E4) from
    h.ball_eq _ (sphere_subset_closedBall q.2)] at hqe
  rwa [← Subtype.ext (smul_right_injective E4 h.radius_pos.ne' hqe)]

/-- The outer link runs along the second link of the cobordism. -/
theorem skyPoint_mem_outer_iff (x : R3) : skyPoint x ∈ T.carrier ↔ x ∈ M.2.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.top'
  rw [← (hb 1 (by linarith)).1 x, ← h.smul_skyPoint_mem_iff (right_mem_Icc.2 zero_le_one) x,
    show ((1 - (1 : ℝ)) * r + 1) = 1 by ring, one_smul]
  refine ⟨fun hx => (E.crosses_standard'.1.symm.subset ⟨_, hx, rfl⟩).1, fun hx => ?_⟩
  obtain ⟨q, hq, hqe⟩ := E.crosses_standard'.1.subset ⟨hx, ⟨skyPoint x, rfl⟩⟩
  rwa [← Subtype.ext (show (q : E4) = (skyPoint x : E4) from hqe)]

/-- **The preimage of the surface.** -/
theorem shellMap_mem_iff (z : R3 × ℝ) : shellMap r z ∈ E.surface.carrier ↔
    ((shellScale z.2)⁻¹ • z.1, shellTime z.2) ∈ S.carrier :=
  h.smul_skyPoint_mem_iff (shellTime_mem_Icc _) _

/-- Below the first rest the preimage is the cone on the first link. -/
theorem shellMap_mem_iff_of_le {z : R3 × ℝ} (hz : z.2 ≤ -21 / 32) :
    shellMap r z ∈ E.surface.carrier ↔ (shellScale z.2)⁻¹ • z.1 ∈ L.2.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  rw [h.shellMap_mem_iff, shellTime_of_le hz, (hb 0 hε).1]

/-- Above the second rest the preimage is the product on the second link. -/
theorem shellMap_mem_iff_of_ge {z : R3 × ℝ} (hz : -3 / 32 ≤ z.2) :
    shellMap r z ∈ E.surface.carrier ↔ z.1 ∈ M.2.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.top'
  rw [h.shellMap_mem_iff, shellTime_of_ge hz, shellScale_of_ge (by linarith), inv_one, one_smul,
    (hb 1 (by linarith)).1]

theorem shellMap_mem_region (z : R3 × ℝ) : shellMap r z ∈ diagramRegion E := by
  have ht := shellTime_mem_Icc z.2
  have hn : ‖shellMap r z‖ = (1 - shellTime z.2) * r + shellTime z.2 := by
    rw [shellMap, norm_smul, Real.norm_of_nonneg (h.weight_pos ht).le,
      mem_sphere_zero_iff_norm.1 (skyPoint _).2, mul_one]
  refine ⟨?_, fun hm => ?_⟩
  · rw [mem_closedBall_zero_iff, hn]
    nlinarith [h.radius_lt, ht.2]
  · obtain ⟨⟨⟩, p, hp, hpe⟩ := mem_iUnion.1 hm
    rw [h.ball_eq p (ball_subset_closedBall hp)] at hpe
    rw [mem_ball_zero_iff] at hp
    rw [← hpe, norm_smul, Real.norm_of_nonneg h.radius_pos.le] at hn
    nlinarith [h.radius_pos, h.radius_lt, ht.1]

/-- At both ends the surface has a frame that is transverse to the sphere. -/
theorem exists_frame_of_end {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) {x : R3}
    (hs : ((1 - θ) * r + θ) • (skyPoint x : E4) ∈ E.surface.carrier) :
    ∃ p ∈ E.surface.frames, p.1.proj = ((1 - θ) * r + θ) • (skyPoint x : E4) ∧
      ⟪(skyPoint x : E4), vec p.1⟫ ≠ 0 := by
  set N : E4 := (skyPoint x : E4)
  have hN : ‖N‖ = 1 := mem_sphere_zero_iff_norm.1 (skyPoint _).2
  rcases hθ with rfl | rfl
  · have e : ((1 - (0 : ℝ)) * r + 0) • N = (E.ball ()).toFun N := by
      rw [h.ball_eq N (mem_closedBall_zero_iff.2 hN.le), sub_zero, one_mul, add_zero]
    obtain ⟨p, hp, hpe, a, ha, hpa⟩ := exists_frame_inner E hN (e ▸ hs)
    refine ⟨p, hp, hpe.trans e.symm, ?_⟩
    rw [hpa, fderiv_ball_eq_smul h.ball_eq (mem_closedBall_zero_iff.2 hN.le)]
    show ⟪N, r • a⟫ ≠ 0
    rw [inner_smul_right]
    exact mul_ne_zero h.radius_pos.ne' ha
  · have e : ((1 - (1 : ℝ)) * r + 1) • N = N := by simp
    obtain ⟨p, hp, hpe, ha⟩ := exists_frame_outer E (e ▸ hs) hN
    exact ⟨p, hp, hpe.trans e.symm, ha⟩

/-- At a rest the surface has a frame that is transverse to the sphere. -/
theorem exists_frame_of_rest {z : R3 × ℝ} (hs : shellMap r z ∈ E.surface.carrier)
    (ht : z.2 ≤ -21 / 32 ∨ -3 / 32 ≤ z.2) :
    ∃ p ∈ E.surface.frames, p.1.proj = shellMap r z ∧
      ⟪(skyPoint ((shellScale z.2)⁻¹ • z.1) : E4), vec p.1⟫ ≠ 0 :=
  h.exists_frame_of_end (ht.imp shellTime_of_le shellTime_of_ge) hs

/-- At a rest equations are surjective on horizontal vectors. -/
theorem surjective_horizontal {z : R3 × ℝ} (hz : -1 < z.2) {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation E.surface (diagramRegion E) U g) (hU : shellMap r z ∈ U)
    (hs : shellMap r z ∈ E.surface.carrier) (ht : z.2 ≤ -21 / 32 ∨ -3 / 32 ≤ z.2) :
    Surjective fun a : R3 => fderiv ℝ g (shellMap r z) (fderiv ℝ (shellMap r) z (a, 0)) := by
  intro y
  obtain ⟨p, hp, hpe, hv⟩ := h.exists_frame_of_rest hs ht
  obtain ⟨a, ha⟩ := exists_horizontal_preimage hg hp (hpe ▸ hs) (hpe ▸ hU) hv
    (h.weight_pos (shellTime_mem_Icc z.2)).ne' y
  refine ⟨shellScale z.2 • a, ?_⟩
  show fderiv ℝ g (shellMap r z) (fderiv ℝ (shellMap r) z (shellScale z.2 • a, 0)) = y
  rw [fderiv_shellMap_horizontal r hz, inv_smul_smul₀ (shellScale_pos hz).ne']
  rwa [hpe] at ha

/-- Equations are surjective on the map. -/
theorem surjective_fderiv_shellMap {z : R3 × ℝ} (hz : -1 < z.2) {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation E.surface (diagramRegion E) U g) (hU : shellMap r z ∈ U)
    (hs : shellMap r z ∈ E.surface.carrier) :
    Surjective fun v : R3 × ℝ => fderiv ℝ g (shellMap r z) (fderiv ℝ (shellMap r) z v) := by
  intro y
  rcases deriv_shellTime_ne_or z.2 with hd | ht
  · obtain ⟨b, hb⟩ := hg.surjective _ hU hs y
    obtain ⟨w, hw⟩ := exists_fderiv_shellMap r hz
    set x := (shellScale z.2)⁻¹ • z.1
    set N : E4 := (skyPoint x : E4)
    set ρ := (1 - shellTime z.2) * r + shellTime z.2
    set s := ⟪N, b⟫ / (deriv shellTime z.2 * (1 - r))
    have hN : ‖N‖ = 1 := mem_sphere_zero_iff_norm.1 (skyPoint _).2
    have hρ : ρ ≠ 0 := (h.weight_pos (shellTime_mem_Icc z.2)).ne'
    obtain ⟨u, hu⟩ := exists_fderiv_skyPoint_eq x (v := ρ⁻¹ • (b - ⟪N, b⟫ • N)) (by
      simp [inner_sub_right, inner_smul_right, hN, N])
    refine ⟨(shellScale z.2 • (u - s • w), s), ?_⟩
    show fderiv ℝ g (shellMap r z) (fderiv ℝ (shellMap r) z _) = y
    rw [hw]
    show fderiv ℝ g (shellMap r z) ((deriv shellTime z.2 * (1 - r) * s) • N + ρ •
      fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x
        ((shellScale z.2)⁻¹ • shellScale z.2 • (u - s • w) + s • w)) = y
    rw [inv_smul_smul₀ (shellScale_pos hz).ne', sub_add_cancel, hu, smul_inv_smul₀ hρ,
      mul_div_cancel₀ _ (mul_ne_zero hd (sub_pos.2 h.radius_lt).ne'), add_sub_cancel, hb]
  · obtain ⟨a, ha⟩ := h.surjective_horizontal hz hg hU hs ht y
    exact ⟨(a, 0), ha⟩

theorem isClosed_carrier : IsClosed E.surface.carrier := by
  rw [h.carrier_eq]
  exact (S.isCompact'.image ((((continuous_const.sub continuous_snd).mul continuous_const).add
    continuous_snd).smul
      (contDiff_coe_skyPoint.continuous.comp continuous_fst))).isClosed

omit h in
theorem exists_surface_bound (S : Knot.LinkCobordism L.2 M.2) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ S.surface, ‖z.1‖ ≤ R := by
  obtain ⟨R, hR⟩ := (S.isCompact'.image (continuous_norm.comp continuous_fst)).bddAbove
  exact ⟨max R 0, le_max_right _ _, fun z hz => (hR ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩

omit h in
/-- A bound for the places of the cobordism. -/
def surfaceBound (S : Knot.LinkCobordism L.2 M.2) : ℝ := (exists_surface_bound S).choose

omit h in
theorem surfaceBound_nonneg (S : Knot.LinkCobordism L.2 M.2) : 0 ≤ surfaceBound S :=
  (exists_surface_bound S).choose_spec.1

/-- The points of space that stand for points of the surface are bounded. -/
theorem norm_le_of_smul_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : R3}
    (hs : ((1 - t) * r + t) • (skyPoint x : E4) ∈ E.surface.carrier) :
    ‖x‖ ≤ surfaceBound S :=
  (exists_surface_bound S).choose_spec.2 (x, t) ⟨(h.smul_skyPoint_mem_iff ht x).1 hs, ht⟩

theorem norm_le_of_mem {z : R3 × ℝ} (hz : -1 < z.2) (hs : shellMap r z ∈ E.surface.carrier) :
    ‖z.1‖ ≤ shellScale z.2 * surfaceBound S := by
  have hb := h.norm_le_of_smul_mem (shellTime_mem_Icc z.2) hs
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (shellScale_pos hz).le,
    inv_mul_le_iff₀ (shellScale_pos hz)] at hb
  exact hb

/-- The map near the cone point is the inner sphere seen in the directions from it. -/
theorem shellMap_eq_of_le {z : R3 × ℝ} (hz : z.2 ≤ -7 / 8) :
    shellMap r z = (E.ball ()).sphereMap (skyPoint (slopeFrom (0, -1) z)) := by
  rw [show (E.ball ()).sphereMap (skyPoint (slopeFrom (0, -1) z)) =
      r • (skyPoint (slopeFrom (0, -1) z) : E4) from
    h.ball_eq _ (sphere_subset_closedBall (skyPoint _).2), shellMap,
    shellTime_of_le (by linarith), shellScale_of_le hz]
  simp [slopeFrom]

omit h in
theorem height_lt_of_dist_lt {z : R3 × ℝ} (hz : dist z ((0 : R3), (-1 : ℝ)) < 1 / 8) :
    z.2 < -7 / 8 := by
  have := abs_lt.1 ((le_max_right _ _).trans_lt hz : |z.2 - -1| < 1 / 8)
  linarith [this.2]

/-- With the cone point the preimage of the surface is closed. -/
theorem isClosed_preimage {P : Type*} [TopologicalSpace P] :
    IsClosed ({q : P × (R3 × ℝ) | -1 < q.2.2 ∧ shellMap r q.2 ∈ E.surface.carrier} ∪
      {q : P × (R3 × ℝ) | q.2 = ((0 : R3), (-1 : ℝ))}) := by
  set R := surfaceBound S
  have key : IsClosed ({z : R3 × ℝ | -1 < z.2 ∧ shellMap r z ∈ E.surface.carrier} ∪
      {((0 : R3), (-1 : ℝ))}) := by
    set A := {z : R3 × ℝ | -1 < z.2 ∧ shellMap r z ∈ E.surface.carrier}
    have hF : IsClosed {z : R3 × ℝ | -1 ≤ z.2 ∧ (-7 / 8 ≤ z.2 ∨ ‖z.1‖ ≤ (z.2 + 1) * R)} :=
      (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_const continuous_snd).union
          (isClosed_le (continuous_norm.comp continuous_fst)
            ((continuous_snd.add continuous_const).mul continuous_const)))
    have hsub : A ⊆ {z : R3 × ℝ | -1 ≤ z.2 ∧ (-7 / 8 ≤ z.2 ∨ ‖z.1‖ ≤ (z.2 + 1) * R)} :=
      fun z hz => ⟨hz.1.le, (le_or_gt (-7 / 8) z.2).imp id fun ht => by
        simpa [shellScale_of_le ht.le] using h.norm_le_of_mem hz.1 hz.2⟩
    refine isClosed_of_closure_subset ?_
    rw [closure_union, closure_singleton]
    refine union_subset (fun z hz => ?_) subset_union_right
    obtain ⟨h1, h2⟩ := closure_minimal hsub hF hz
    rcases h1.eq_or_lt with e | hlt
    · rcases h2 with h2 | h2
      · linarith
      · rw [← e, neg_add_cancel, zero_mul] at h2
        exact Or.inr (Prod.ext (norm_le_zero_iff.1 h2) e.symm)
    · refine Or.inl ⟨hlt, ?_⟩
      have hc : ContinuousAt (shellMap r) z := (contDiffOn_shellMap r).continuousOn.continuousAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hlt)
      exact h.isClosed_carrier.closure_subset_iff.2 (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
        (mem_closure_image hc hz)
  exact key.preimage continuous_snd

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The reading of a shell.** -/
def reading : Reading P E where
  dom := {q | -1 < q.2.2}
  isOpen_dom' := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  toFun q := shellMap r q.2
  contDiffOn' := (contDiffOn_shellMap r).comp contDiff_snd.contDiffOn fun q hq => hq
  mem_region' q _ := h.shellMap_mem_region q.2
  transversal' q hq hs U g hg hU y := by
    obtain ⟨v, hv⟩ := h.surjective_fderiv_shellMap hq hg hU hs y
    refine ⟨v, ?_⟩
    have hd : DifferentiableAt ℝ (shellMap r) q.2 := ((contDiffOn_shellMap r).contDiffAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)).differentiableAt (by simp)
    show fderiv ℝ g _ (fderiv ℝ (fun q : P × (R3 × ℝ) => shellMap r q.2) q (0, v)) = y
    rw [show fderiv ℝ (fun q : P × (R3 × ℝ) => shellMap r q.2) q = _ from
      (hd.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).fderiv]
    exact hv
  centre _ _ := (0, -1)
  centre_contDiff' _ := contDiff_const
  eta _ := 1 / 8
  eta_continuous' := continuous_const
  eta_pos' _ := by norm_num
  separated' _ i j hij := absurd (Subsingleton.elim i j) hij
  centre_add_neg' _ _ := by norm_num
  tilt _ := (1 + surfaceBound S)⁻¹
  tilt_contDiff' := contDiff_const
  tilt_pos' _ := inv_pos.2 (by linarith [surfaceBound_nonneg S])
  ne_centre' q hq _ i e := by
    have h1 : q.2.2 = -1 := congrArg Prod.snd e
    exact (ne_of_gt (show (-1 : ℝ) < q.2.2 from hq)) h1
  isClosed' := by
    have e : {q : P × (R3 × ℝ) | ∃ _ : Unit, q.2 = ((0 : R3), (-1 : ℝ))} =
        {q | q.2 = ((0 : R3), (-1 : ℝ))} := Set.ext fun q => ⟨fun ⟨_, e⟩ => e, fun e => ⟨(), e⟩⟩
    show IsClosed ({q : P × (R3 × ℝ) | -1 < q.2.2 ∧ shellMap r q.2 ∈ E.surface.carrier} ∪
      {q : P × (R3 × ℝ) | ∃ _ : Unit, q.2 = ((0 : R3), (-1 : ℝ))})
    rw [e]
    exact h.isClosed_preimage
  bounded' p₀ := by
    refine ⟨univ, univ_mem, ⟨-1, fun p _ t ht x hx _ => absurd hx (not_lt.2 ht)⟩,
      fun R' => ⟨surfaceBound S, fun p _ t _ x hx hs => ?_⟩⟩
    refine (h.norm_le_of_mem (z := (x, t)) hx hs).trans (mul_le_of_le_one_left ?_ ?_)
    · exact surfaceBound_nonneg S
    · exact shellScale_le_one t
  above' p i z hz hs hd := by
    have hR : 0 < 1 + surfaceBound S := by linarith [surfaceBound_nonneg S]
    have ht : z.2 < -7 / 8 := height_lt_of_dist_lt hd
    have hb := h.norm_le_of_mem hz hs
    rw [shellScale_of_le ht.le] at hb
    have hz' : -1 < z.2 := hz
    show (1 + surfaceBound S)⁻¹ * dist z ((0 : R3), (-1 : ℝ)) ≤ z.2 - -1
    rw [inv_mul_le_iff₀ hR, Prod.dist_eq, max_le_iff, dist_zero_right, Real.dist_eq,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ z.2 - -1)]
    constructor <;> nlinarith [surfaceBound_nonneg S, hb]
  input _ _ := Diffeomorph.refl (𝓡 3) S3 ∞
  input_preserves' _ _ := Manifold.Orientation.preserves_diffeomorph_refl _
  input_contMDiff' _ := contMDiff_snd
  input_symm_contMDiff' _ := contMDiff_snd
  mem_germ' p i z hd := by
    have ht := height_lt_of_dist_lt hd
    show (-1 < z.2 ∧ shellMap r z ∈ E.surface.carrier) ↔
      (-1 < z.2 ∧ skyPoint (slopeFrom ((0 : R3), (-1 : ℝ)) z) ∈ K.carrier)
    refine and_congr_right fun _ => ?_
    rw [h.shellMap_mem_iff_of_le (by linarith), shellScale_of_le ht.le, h.skyPoint_mem_inner_iff]
    simp [slopeFrom]
  germ' p i z hd _ _ := by
    have hz : z.2 < -7 / 8 := height_lt_of_dist_lt hd
    have hc : Continuous fun q : P × (R3 × ℝ) => q.2.2 := continuous_snd.comp continuous_snd
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hz] with q hq
    exact h.shellMap_eq_of_le (le_of_lt hq)
  output _ := Diffeomorph.refl (𝓡 3) S3 ∞
  output_preserves' _ := Manifold.Orientation.preserves_diffeomorph_refl _
  output_contMDiff' := contMDiff_snd
  output_symm_contMDiff' := contMDiff_snd
  mem_top' p z hz := by
    show (-1 < z.2 ∧ _) ↔ skyPoint z.1 ∈ T.carrier
    rw [h.skyPoint_mem_outer_iff, h.shellMap_mem_iff_of_ge (by linarith)]
    exact and_iff_right (by linarith)
  top' p z hz _ _ := by
    have hc : Continuous fun q : P × (R3 × ℝ) => q.2.2 := continuous_snd.comp continuous_snd
    have hz' : (p, z) ∈ {q : P × (R3 × ℝ) | 0 < q.2.2} := hz
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hz'] with q hq
    have hq' : (0 : ℝ) < q.2.2 := hq
    show shellMap r q.2 = (skyPoint q.2.1 : E4)
    rw [shellMap, shellTime_of_ge (by linarith), shellScale_of_ge (by linarith), inv_one, one_smul]
    simp

end IsShellOver

end Lasagna.GlTwo

end

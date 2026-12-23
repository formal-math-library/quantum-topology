import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionMaps
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentFrames

/-!
# The local shape of regions with horizontal walls

A region with horizontal walls that is a bounded manifold contains a neighbourhood of each of its
points off the walls.  Near a point of a wall it is the whole space, one side of a horizontal plane
or this plane alone, and the wall is the plane.

## Main results

* `HigherFusion.Region.IsBoundedManifold.eventually_mem_space`: the shape off the walls.
* `HigherFusion.Region.IsBoundedManifold.exists_shape`: the shape at the walls.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- A function with a derivative that is not zero changes its sign at a hyperplane if it is not zero
off this hyperplane. -/
theorem exists_sign_eq_mul_sign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ}
    {h' l : E →L[ℝ] ℝ} {x : E} (hd : HasFDerivAt h h' x) (h0 : h' ≠ 0) (hl : l ≠ 0) (hx : h x = 0)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y) (hz : ∀ᶠ y in 𝓝 x, h y = 0 → l y = l x) :
    ∃ e : SignType, e ≠ 0 ∧ ∀ᶠ y in 𝓝 x, SignType.sign (h y) = e * SignType.sign (l y - l x) := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and hz)
  obtain ⟨w, hw⟩ : ∃ w, l w = 1 := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hl
    exact ⟨(l w)⁻¹ • w, by simpa using inv_mul_cancel₀ hw⟩
  -- the sign on each side of the hyperplane
  have key (s : ℝ) : ∃ e : SignType, e ≠ 0 ∧
      ∀ y ∈ Metric.ball x r, 0 < s * (l y - l x) → SignType.sign (h y) = e := by
    by_cases H : ∃ y ∈ Metric.ball x r, 0 < s * (l y - l x)
    · obtain ⟨y₀, hy₀, hs₀⟩ := H
      have hne {y} (hy : y ∈ Metric.ball x r) (hs : 0 < s * (l y - l x)) : h y ≠ 0 := fun e => by
        rw [(hB y hy).2 e, sub_self, mul_zero] at hs
        exact hs.false
      refine ⟨SignType.sign (h y₀), sign_ne_zero.2 (hne hy₀ hs₀), fun y hy hs => ?_⟩
      have hconv : Convex ℝ (Metric.ball x r ∩ {y | 0 < s * (l y - l x)}) := by
        refine (convex_ball x r).inter fun a ha b hb u v hu hv huv => ?_
        have e : s * (l (u • a + v • b) - l x) = u * (s * (l a - l x)) + v * (s * (l b - l x)) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linear_combination (s * l x) * huv
        change 0 < s * (l (u • a + v • b) - l x)
        rw [e]
        rcases hu.eq_or_lt with rfl | hu
        · rw [zero_add] at huv
          simpa [huv] using hb
        · exact add_pos_of_pos_of_nonneg (mul_pos hu ha) (mul_nonneg hv hb.le)
      exact hconv.isPreconnected.constant (fun z hz => ((continuousAt_sign_of_ne_zero
        (hne hz.1 hz.2)).comp (hB z hz.1).1).continuousWithinAt) ⟨hy, hs⟩ ⟨hy₀, hs₀⟩
    · exact ⟨1, one_ne_zero, fun y hy hs => (H ⟨y, hy, hs⟩).elim⟩
  obtain ⟨e, he, hp⟩ := key 1
  obtain ⟨e', he', hm⟩ := key (-1)
  -- where the function is not zero on the hyperplane, it has the signs of both sides
  have side {y} (hy : y ∈ Metric.ball x r) (hl : l y = l x) (hne : h y ≠ 0) :
      SignType.sign (h y) = e ∧ SignType.sign (h y) = e' := by
    have hyc : Tendsto (fun t : ℝ => y + t • w) (𝓝 0) (𝓝 y) :=
      (by fun_prop : Continuous fun t : ℝ => y + t • w).tendsto' 0 y (by simp)
    have hs := hyc.eventually ((((continuousAt_sign_of_ne_zero hne).comp (hB y hy).1).eventually
      ((isOpen_discrete {SignType.sign (h y)}).mem_nhds rfl)).and (Metric.isOpen_ball.mem_nhds hy))
    obtain ⟨t, ht, ht0⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨t', ht', ht0'⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    refine ⟨ht.1.symm.trans (hp _ ht.2 ?_), ht'.1.symm.trans (hm _ ht'.2 ?_)⟩
    · simpa [hl, hw] using ht0
    · simpa [hl, hw] using ht0'
  have hne : e' ≠ e := by
    rintro rfl
    have hs : ∀ᶠ y in 𝓝 x, h y = 0 ∨ SignType.sign (h y) = e' := by
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      rcases lt_trichotomy (l y) (l x) with h | h | h
      · exact .inr (hm y hy (by simpa using h))
      · exact or_iff_not_imp_left.2 fun h0 => (side hy h h0).1
      · exact .inr (hp y hy (by simpa using h))
    refine h0 (IsLocalExtr.hasFDerivAt_eq_zero ?_ hd)
    obtain rfl | rfl := (by decide : ∀ e : SignType, e ≠ 0 → e = 1 ∨ e = -1) e' he'
    · exact .inl (hs.mono fun y hy => hx.trans_le (hy.elim (·.ge) fun h =>
        (sign_eq_one_iff.1 h).le))
    · exact .inr (hs.mono fun y hy => (hy.elim (·.le) fun h =>
        (sign_eq_neg_one_iff.1 h).le).trans_eq hx.symm)
  have hneg := (by decide : ∀ e e' : SignType, e ≠ 0 → e' ≠ 0 → e' ≠ e → e' = -e) e e' he he' hne
  refine ⟨e, he, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rcases lt_trichotomy (l y) (l x) with hlt | heq | hgt
  · rw [hm y hy (by simpa using hlt), hneg, sign_neg (sub_neg.2 hlt), mul_neg_one]
  · have h0 : h y = 0 := by
      by_contra h0
      exact hne ((side hy heq h0).2.symm.trans (side hy heq h0).1)
    rw [h0, heq, sub_self, sign_zero, mul_zero]
  · rw [hp y hy (by simpa using hgt), sign_pos (sub_pos.2 hgt), mul_one]

/-- In spaces of finite dimension smooth left inverses are inverses. -/
theorem eventually_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ κ : E → E} {a : E} (hκ : ContDiffAt ℝ 1 κ a)
    (hφ : DifferentiableAt ℝ φ (κ a)) (h : ∀ᶠ b in 𝓝 a, φ (κ b) = b) :
    ∀ᶠ y in 𝓝 (κ a), κ (φ y) = y := by
  have := FiniteDimensional.complete ℝ E
  have hK := hκ.hasStrictFDerivAt one_ne_zero
  have h' := (hφ.hasFDerivAt.comp a hK.hasFDerivAt).unique
    ((hasFDerivAt_id a).congr_of_eventuallyEq h)
  rw [← hK.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    (Function.LeftInverse.injective (DFunLike.congr_fun h')))), eventually_map]
  exact h.mono fun b hb => congrArg κ hb

/-- The heights in the standard manifolds are determined by their signs. -/
theorem mem_wallModels_iff {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) {t t' : ℝ}
    (h : SignType.sign t = SignType.sign t') : t ∈ m.1 ↔ t' ∈ m.1 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · rw [mem_Ici, mem_Ici, ← sign_nonneg_iff, h, sign_nonneg_iff]
  · rw [mem_Iic, mem_Iic, ← sign_nonpos_iff, h, sign_nonpos_iff]
  · rw [mem_singleton_iff, mem_singleton_iff, ← sign_eq_zero_iff, h, sign_eq_zero_iff]

namespace Region

variable {P : ParameterSpace} {D : Region P} {x : P.Space}

/-- Near every point a region that is a bounded manifold has coordinates of which the last one
determines the region and its walls. -/
theorem IsBoundedManifold.exists_coordinates (hD : D.IsBoundedManifold) (hx : x ∈ D.space) :
    ∃ m ∈ wallModels, ∃ φ κ : (Fin 3 → ℝ) → Fin 3 → ℝ, κ (φ x.1) = x.1 ∧
      (∀ᶠ y in 𝓝 x.1, ContDiffAt ℝ ∞ φ y) ∧
        (∀ᶠ a in 𝓝 (φ x.1), ContDiffAt ℝ ∞ κ a ∧ φ (κ a) = a) ∧
          ∀ᶠ y in 𝓝 x.1, κ (φ y) = y ∧ ((y, x.2) ∈ D.space ↔ φ y 2 ∈ m.1) ∧
            ((y, x.2) ∈ D.family.wall ↔ φ y 2 ∈ m.1 ∩ m.2) := by
  obtain ⟨m, φ, κ, h⟩ := hD.isManifold.exists_isChartAt x hx
  have hκx : κ (φ (P.toVec x), P.vec x.2) = x.1 := (h.mem_space.self_of_nhds.1 hx).2.2
  have hφ : Tendsto (fun y : Fin 3 → ℝ => (y, P.vec x.2)) (𝓝 x.1) (𝓝 (P.toVec x)) :=
    (Continuous.prodMk_left _).tendsto _
  have hκ : Tendsto (fun a : Fin 3 → ℝ => (a, P.vec x.2)) (𝓝 (φ (P.toVec x)))
      (𝓝 (φ (P.toVec x), P.vec x.2)) := (Continuous.prodMk_left _).tendsto _
  have hp : Tendsto (fun y : Fin 3 → ℝ => (y, x.2)) (𝓝 x.1) (𝓝 x) :=
    (Continuous.prodMk_left _).tendsto _
  have hφs : ∀ᶠ y in 𝓝 x.1, ContDiffAt ℝ ∞ (fun y => φ (y, P.vec x.2)) y :=
    (hφ.eventually h.contDiffAt).mono fun y hy =>
      ContDiffAt.comp (f := fun y => (y, P.vec x.2)) y hy (contDiffAt_id.prodMk contDiffAt_const)
  have hκs : ∀ᶠ a in 𝓝 (φ (P.toVec x)), ContDiffAt ℝ ∞ (fun a => κ (a, P.vec x.2)) a :=
    (hκ.eventually h.contDiffAt_symm).mono fun a ha =>
      ContDiffAt.comp (f := fun a => (a, P.vec x.2)) a ha (contDiffAt_id.prodMk contDiffAt_const)
  have hl : ∀ᶠ a in 𝓝 (φ (P.toVec x)), φ (κ (a, P.vec x.2), P.vec x.2) = a :=
    hκ.eventually h.left_inv
  have hr := eventually_leftInverse (φ := fun y => φ (y, P.vec x.2))
    (κ := fun a => κ (a, P.vec x.2)) (hκs.self_of_nhds.of_le (by simp))
      (hκx.symm ▸ hφs.self_of_nhds.differentiableAt (by simp)) hl
  rw [hκx] at hr
  refine ⟨m, h.mem_wallModels, fun y => φ (y, P.vec x.2), fun a => κ (a, P.vec x.2), hκx, hφs,
    hκs.and hl, ?_⟩
  filter_upwards [hr, hp.eventually h.mem_space, hp.eventually h.mem_wall] with y h1 h2 h3
  have h2' : (y, x.2) ∈ D.space ↔ φ (y, P.vec x.2) 2 ∈ m.1 :=
    h2.trans ⟨fun h => h.2.1, fun h => ⟨mem_univ _, h, h1⟩⟩
  exact ⟨h1, h2', h3.trans (and_congr_left' h2')⟩

/-- **Off the walls a region is open** in the space of its parameter. -/
theorem IsBoundedManifold.eventually_mem_space (hD : D.IsBoundedManifold) (hx : x ∈ D.space)
    (hw : x ∉ D.wall) : ∀ᶠ y in 𝓝 x.1, (y, x.2) ∈ D.space ∧ (y, x.2) ∉ D.family.wall := by
  obtain ⟨m, hm, φ, κ, -, hφ, -, h⟩ := hD.exists_coordinates hx
  have hxm : φ x.1 2 ∈ m.1 \ m.2 := ⟨h.self_of_nhds.2.1.1 hx, fun h' =>
    hw (h.self_of_nhds.2.2.2 ⟨h.self_of_nhds.2.1.1 hx, h'⟩).2⟩
  have ho : IsOpen (m.1 \ m.2) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact isOpen_univ.sdiff isClosed_empty
    · exact isOpen_univ.sdiff isClosed_singleton
    · exact Ici_sdiff_left (a := (0 : ℝ)) ▸ isOpen_Ioi
    · exact Iic_sdiff_right (a := (0 : ℝ)) ▸ isOpen_Iio
    · exact (sdiff_self (a := ({0} : Set ℝ))) ▸ isOpen_empty
  have hc : ContinuousAt (fun y => φ y 2) x.1 :=
    (continuous_apply 2).continuousAt.comp hφ.self_of_nhds.continuousAt
  filter_upwards [h, hc.eventually (ho.mem_nhds hxm)] with y hy hym
  exact ⟨hy.2.1.2 hym.1, fun h => hym.2 (hy.2.2.1 h).2⟩

/-- The vectors tangent to the walls are horizontal. -/
theorem IsBoundedManifold.eq_zero_of_mem_tangentConeAt (hD : D.IsBoundedManifold)
    (hx : x ∈ D.family.wall) {v : Fin 3 → ℝ}
    (hv : v ∈ tangentConeAt ℝ {y | (y, x.2) ∈ D.family.wall} x.1) : v 2 = 0 := by
  have h : D.family.frame x = 1 := indicator_of_mem hx.1 1
  have h' : (D.family.frame x *ᵥ v) 2 = 0 :=
    (hD.wallPlane_eq x hx.1 hx.2).le (mem_image_of_mem (D.family.frame x *ᵥ ·) hv)
  rwa [h, Matrix.one_mulVec] at h'

/-- The walls lie in horizontal planes. -/
theorem IsBoundedManifold.eventually_eq_of_mem_wall (hD : D.IsBoundedManifold)
    (hx : x ∈ D.family.wall) : ∀ᶠ y in 𝓝 x.1, (y, x.2) ∈ D.family.wall → y 2 = x.1 2 := by
  obtain ⟨m, hm, φ, κ, hκx, hφ, hκ, h⟩ := hD.exists_coordinates hx.1
  have hx2 := h.self_of_nhds.2.2.1 hx
  have hm0 : m.2 = {0} ∧ 0 ∈ m.1 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    exacts [hx2.2.elim, ⟨rfl, trivial⟩, ⟨rfl, self_mem_Ici⟩, ⟨rfl, self_mem_Iic⟩, ⟨rfl, rfl⟩]
  have hφx : φ x.1 2 = 0 := hm0.1.le hx2.2
  let π : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := .pi ![.proj 0, .proj 1, 0]
  have hπ : ∀ a, a 2 = 0 → π a = a := fun a ha => funext fun i => by
    fin_cases i
    exacts [rfl, rfl, ha.symm]
  have hκc : Tendsto κ (𝓝 (φ x.1)) (𝓝 x.1) :=
    hκ.self_of_nhds.1.continuousAt.tendsto.trans_eq (congrArg 𝓝 hκx)
  have hw : ∀ᶠ a in 𝓝 (φ x.1), ContDiffAt ℝ ∞ κ a ∧ (a 2 = 0 → (κ a, x.2) ∈ D.family.wall) := by
    filter_upwards [hκ, hκc.eventually h] with a ha ha'
    refine ⟨ha.1, fun h0 => ha'.2.2.2 ?_⟩
    rw [ha.2, h0]
    exact ⟨hm0.2, hm0.1.ge rfl⟩
  have hπc : Tendsto π (𝓝 (φ x.1)) (𝓝 (φ x.1)) := π.continuous.tendsto' _ _ (hπ _ hφx)
  have hd : ∀ᶠ a in 𝓝 (φ x.1), HasFDerivAt (fun a => κ (π a) 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) a := by
    filter_upwards [hπc.eventually (eventually_eventually_nhds.2 hw)] with a ha
    have h1 := (ha.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    refine ((hasFDerivAt_pi'.1 (h1.comp a π.hasFDerivAt)) 2).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨N, hN, hNw⟩ := eventually_iff_exists_mem.1 ha
    have hv : π v ∈ tangentConeAt ℝ ({b | b 2 ∈ ({0} : Set ℝ)} ∩ N) (π a) := by
      rw [tangentConeAt_inter_nhds hN, FramedFamily.tangentConeAt_wallModels (m := ({0}, {0}))
        (by simp [wallModels]) rfl]
      exact fun _ => rfl
    refine hD.eq_zero_of_mem_tangentConeAt (x := (κ (π a), x.2)) (ha.self_of_nhds.2 rfl)
      (tangentConeAt_mono ?_ (h1.hasFDerivWithinAt.mapsTo_tangent_cone hv))
    rintro _ ⟨b, hb, rfl⟩
    exact (hNw b hb.2).2 hb.1
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hd
  filter_upwards [h, hφ.self_of_nhds.continuousAt.eventually (Metric.ball_mem_nhds _ hr)]
    with y hy hyr hyw
  have hy2 : φ y 2 = 0 := hm0.1.le (hy.2.2.1 hyw).2
  have hc := (convex_ball (φ x.1) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (fun a ha => (hB a ha).hasFDerivWithinAt) (fun a _ => norm_zero.le)
      (Metric.mem_ball_self hr) hyr
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hπ _ hy2, hπ _ hφx, hy.1, hκx] at hc
  exact hc

/-- **The shape of a region at a wall**: near the point it is the whole space, one side of a
horizontal plane or this plane, and the wall is this plane. -/
theorem IsBoundedManifold.exists_shape (hD : D.IsBoundedManifold) (hx : x ∈ D.family.wall) :
    ∃ m : Set ℝ, (m, {0}) ∈ wallModels ∧ ∀ᶠ y in 𝓝 x.1,
      ((y, x.2) ∈ D.space ↔ y 2 - x.1 2 ∈ m) ∧ ((y, x.2) ∈ D.family.wall ↔ y 2 = x.1 2) := by
  obtain ⟨m, hm, φ, κ, hκx, hφ, hκ, h⟩ := hD.exists_coordinates hx.1
  have hx2 := h.self_of_nhds.2.2.1 hx
  have hm2 : m.2 = {0} := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    exacts [hx2.2.elim, rfl, rfl, rfl, rfl]
  have hm0 : (0 : ℝ) ∈ m.1 := hm2.le hx2.2 ▸ hx2.1
  have hw : ∀ y, φ y 2 ∈ m.1 ∩ m.2 ↔ φ y 2 = 0 := fun y =>
    ⟨fun hy => hm2.le hy.2, fun hy => hy ▸ ⟨hm0, hm2.ge rfl⟩⟩
  have hd := (hφ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hid := ((hκx.symm ▸ hd).comp _
    (hκ.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (hκ.mono fun a ha => ha.2))
  rw [hκx] at hid
  obtain ⟨e, he, hs⟩ := exists_sign_eq_mul_sign (l := .proj 2) (hasFDerivAt_pi'.1 hd 2)
    (fun h0 => zero_ne_one (α := ℝ) ((DFunLike.congr_fun h0 _).symm.trans
      ((congrFun (DFunLike.congr_fun hid (Pi.single 2 1)) 2).trans (Pi.single_eq_same 2 1))))
    (fun h0 => by simpa using DFunLike.congr_fun h0 (Pi.single 2 1)) ((hw _).1 hx2)
    (hφ.mono fun y hy => (continuous_apply 2).continuousAt.comp hy.continuousAt)
    (((hD.eventually_eq_of_mem_wall hx).and h).mono fun y hy h0 =>
      hy.1 (hy.2.2.2.2 ((hw y).2 h0)))
  have h0 {y : Fin 3 → ℝ} (h : SignType.sign (φ y 2) = e * SignType.sign (y 2 - x.1 2)) :
      φ y 2 = 0 ↔ y 2 = x.1 2 := by
    rw [← sign_eq_zero_iff, h, mul_eq_zero, or_iff_right he, sign_eq_zero_iff, sub_eq_zero]
  obtain rfl | rfl := (by decide : ∀ e : SignType, e ≠ 0 → e = 1 ∨ e = -1) e he
  · refine ⟨m.1, hm2 ▸ hm, ?_⟩
    filter_upwards [h, hs] with y hy hsy
    exact ⟨hy.2.1.trans (mem_wallModels_iff hm (hsy.trans (one_mul _))),
      hy.2.2.trans ((hw y).trans (h0 hsy))⟩
  · refine ⟨Neg.neg ⁻¹' m.1, ?_, ?_⟩
    · rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [wallModels] at hm2 ⊢
    filter_upwards [h, hs] with y hy hsy
    exact ⟨hy.2.1.trans (mem_wallModels_iff hm (hsy.trans ((neg_one_mul _).trans
      (Left.sign_neg _).symm))), hy.2.2.trans ((hw y).trans (h0 hsy))⟩

end Region

end HigherFusion

end

/-
Pieces of the page about the annuli of a Lefschetz flow.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutTorus
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PagePieces
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Proofs.TurnField

/-!
# Pieces of the page about the annuli of a Lefschetz flow

The core of an annulus of a Lefschetz flow consists of the points of the page of angle `π` whose
orbits, turned near the zero fibre to the ray of a critical value, end at the critical point.  It
does not cut a piece off the page that stays away from the binding.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.exists_apply_eq_inPoint_zero`: an orbit that stays in
  the domain ends at a critical point.
* `FurtherProofs.ContactClass.LefschetzFlow.nonempty_closure_inter_cutAnnulus`: every piece of the
  page off a core reaches the binding.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} {f : LefschetzFlow ρ c F C} {k s δ : ℝ} {p x : V}

/-- An orbit that comes from the zero fibre does not come from a critical point. -/
theorem not_tendsto_of_norm_lt (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C) (hp : p ∈ C)
    (hx : ρ x ≤ c) (hs : s ≤ 0) (h : ‖F (f s x)‖ < f.depth) :
    ¬Tendsto (fun t => f t x) atBot (𝓝 p) := fun hlim => by
  refine (depth_le_norm hF hp).not_gt (lt_of_le_of_lt (le_of_tendsto
    ((hF.contMDiff.continuous.norm.tendsto p).comp hlim) ?_) h)
  filter_upwards [eventually_le_atBot s] with t ht
  have := f.isRadialFlow.norm_apply_le hρ (f.isRadialFlow.apply_le hρ hx hs) (sub_nonpos.2 ht)
  rwa [← f.isRadialFlow.map_add, sub_add_cancel] at this

/-- An orbit that comes from no critical point on its ray comes from the zero fibre. -/
theorem exists_norm_lt_depth_of_ray (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hx : ρ x ≤ c)
    (h : ∀ p ∈ C, F p * ‖F x‖ = ‖F p‖ * F x → ¬Tendsto (fun t => f t x) atBot (𝓝 p)) :
    ∃ s ≤ 0, ‖F (f s x)‖ < f.depth := by
  by_contra! hle
  obtain ⟨p, hp, hlim, hray⟩ := f.isRadialFlow.exists_tendsto_atBot hρ.2.1 hρ.1.continuous hF hx
    f.depth_pos hle
  exact h p hp hray hlim

/-- The values of `F` on an orbit lie on one ray. -/
theorem apply_mul_norm_of_ray (hρ : Continuous ρ) {t : ℝ} {w : ℂ} (hx : ρ x ≤ c)
    (hx' : ρ (f t x) ≤ c) (hFx : F x ≠ 0) (hray : F x * ‖w‖ = ‖F x‖ * w) :
    F (f t x) * ‖w‖ = ‖F (f t x)‖ * w := by
  have h1 := apply_div_norm hρ hx hx'
  by_cases h0 : F (f t x) = 0
  · rw [h0, norm_zero, Complex.ofReal_zero, zero_mul, zero_mul]
  have hn : (‖F x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hFx
  have hn' : (‖F (f t x)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  rw [div_eq_div_iff hn' hn] at h1
  refine mul_left_cancel₀ hn ?_
  linear_combination (‖w‖ : ℂ) * h1 + (‖F (f t x)‖ : ℂ) * hray

/-- The points of the bidisc on the axis that shrinks. -/
theorem inPoint_zero (f : LefschetzFlow ρ c F C) (p : V) (u : ℂ) :
    f.inPoint p u 0 = saddlePoint (f.chart p) 0 (f.size / 2 * u) := by
  rw [inPoint, map_zero, zero_mul, zero_div]

/-- **Where the orbits end.**  An orbit on the ray of a critical value that stays in the domain
ends at the critical point. -/
theorem exists_apply_eq_inPoint_zero (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hp : p ∈ C) (hx : ρ x ≤ c) (hxp : x ≠ p) (hFx : F x ≠ 0)
    (hray : F x * ‖F p‖ = ‖F x‖ * F p) (hstay : ∀ t, 0 ≤ t → ρ (f t x) ≠ c) :
    ∃ t u, ‖u‖ = 1 ∧ f t x = f.inPoint p u 0 := by
  have h := f.isRadialFlow
  have hρc := hρ.1.continuous
  have hFc := hF.contMDiff.continuous
  have hx0 := norm_pos_iff.2 hFx
  have hp0 : 0 < ‖F p‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
  have hfx : Continuous fun t => f t x :=
    h.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, x))
  have hin : ∀ t, ρ (f t x) ≤ c := fun t => by
    rcases le_total t 0 with ht | ht
    · exact h.apply_le hρc hx ht
    · by_contra! hlt
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht (hρc.comp hfx).continuousOn
        ⟨by simpa [h.map_zero] using hx, hlt.le⟩
      exact hstay s hs.1 hs'
  have hmono : Monotone fun t => ‖F (f t x)‖ := fun s t hst => by
    have := h.norm_apply_le hρc (hin t) (sub_nonpos.2 hst)
    rwa [← h.map_add, sub_add_cancel] at this
  have hbdd : BddAbove (range fun t => ‖F (f t x)‖) :=
    (hρ.2.1.bddAbove_image hFc.norm.continuousOn).mono (by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, hin t, rfl⟩)
  have hm : 0 < ⨆ t, ‖F (f t x)‖ :=
    hx0.trans_le (by simpa [h.map_zero] using le_ciSup hbdd 0)
  obtain ⟨z, hz, hzm, hz'⟩ := h.exists_mapClusterPt hρ.2.1 hρc hFc
    (tendsto_atTop_add_const_left _ _ tendsto_id) hm (tendsto_atTop_ciSup hmono hbdd)
    (Eventually.of_forall hin)
  obtain rfl : z = p := hF.eq_of_mul_norm_eq hp hz (IsRadialFlow.mul_norm_eq_of_mapClusterPt hFc
    (Eventually.of_forall fun t => apply_mul_norm_of_ray hρc hx (hin t) hFx hray) hz')
  have hle : ∀ t, ‖F (f t x)‖ ≤ ‖F z‖ := fun t => (le_ciSup hbdd t).trans_eq hzm.symm
  have hR := half_pos f.size_pos
  have hRs := half_lt_self f.size_pos
  have hn : ∀ (s : ℝ) (w : ℂ), ‖(Real.exp s : ℂ) * w‖ = Real.exp s * ‖w‖ := fun s w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg s)]
  obtain ⟨hps, hz0⟩ := f.mem_source z hz
  have hev : ∀ᶠ q in 𝓝 z, q ∈ (f.chart z).source ∧ ‖saddleCoord (f.chart z) q‖ < f.size / 2 := by
    refine (eventually_mem_set.2 ((f.chart z).open_source.mem_nhds hps)).and ?_
    refine (contMDiffAt_saddleCoord (f.chart_mem z hz) hps).continuousAt.norm.eventually
      (gt_mem_nhds ?_)
    simpa [saddleCoord, hz0] using hR
  obtain ⟨T, hTs, hT⟩ := (hz'.frequently hev).exists
  have hTx := (saddlePoint_saddleCoord hTs).symm
  obtain ⟨ha, hb⟩ := (⟨(norm_fst_le _).trans_lt hT, (norm_snd_le _).trans_lt hT⟩ :
    ‖(saddleCoord (f.chart z) (f T x)).1‖ < f.size / 2 ∧
      ‖(saddleCoord (f.chart z) (f T x)).2‖ < f.size / 2)
  generalize saddleCoord (f.chart z) (f T x) = w at hTx ha hb
  obtain ⟨a, b⟩ := w
  -- otherwise the norm of `F` would grow beyond the critical value
  have ha0 : a = 0 := by
    by_contra ha0
    have ha1 : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have he : Real.exp (Real.log (f.size / 2 / ‖a‖)) * ‖a‖ = f.size / 2 := by
      rw [Real.exp_log (div_pos hR ha1), div_mul_cancel₀ _ ha1.ne']
    have hs0 : 0 < Real.log (f.size / 2 / ‖a‖) := Real.log_pos ((one_lt_div ha1).2 ha)
    generalize Real.log (f.size / 2 / ‖a‖) = s at he hs0
    have hb' : Real.exp (-s) * ‖b‖ < f.size / 2 :=
      (mul_le_of_le_one_left (norm_nonneg b) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs0.le))).trans_lt
        hb
    refine (hle (s + T)).not_gt ?_
    rw [h.map_add, hTx, f.apply_saddlePoint z hz a b s (ha.trans hRs) (hb.trans hRs)
      (he.trans_lt hRs) (hb'.trans hRs), f.norm_apply_saddlePoint hz (by rwa [hn, he])
      (by rw [hn]; exact hb'.trans hRs), hn, hn, he]
    refine lt_mul_of_one_lt_left hp0 (Real.one_lt_exp_iff.2 (sub_pos.2 ?_))
    exact pow_lt_pow_left₀ hb' (by positivity) two_ne_zero
  subst ha0
  have hb0 : b ≠ 0 := fun hb0 => hxp <| by
    have h1 := (f.chart z).left_inv hps
    rw [hz0] at h1
    have hTp : f T x = z := by
      rw [hTx, hb0, saddlePoint]
      simpa [← Prod.zero_eq_mk] using h1
    have h2 := h.fixed z (hF.lt z hz).le (Or.inl hz) (-T)
    rwa [← hTp, ← h.map_add, neg_add_cancel, h.map_zero, hTp] at h2
  have hb1 : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have he : Real.exp (Real.log (f.size / 2 / ‖b‖)) * ‖b‖ = f.size / 2 := by
    rw [Real.exp_log (div_pos hR hb1), div_mul_cancel₀ _ hb1.ne']
  refine ⟨-Real.log (f.size / 2 / ‖b‖) + T, b / ‖b‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self hb1.ne']
  · rw [h.map_add, hTx, f.apply_saddlePoint z hz 0 b _ (by simpa using f.size_pos) (hb.trans hRs)
      (by simpa using f.size_pos) (by rwa [neg_neg, he]), inPoint_zero, mul_zero, neg_neg]
    congr 1
    have hb2 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb1.ne'
    have he' : (Real.exp (Real.log (f.size / 2 / ‖b‖)) : ℂ) * ‖b‖ = f.size / 2 := by
      exact_mod_cast congrArg Complex.ofReal he
    rw [← he', mul_assoc, mul_div_cancel₀ _ hb2]

variable {u : ℂ}

/-- The value of `F` at a point of the bidisc on the axis that shrinks. -/
theorem apply_inPoint_zero (f : LefschetzFlow ρ c F C) (hp : p ∈ C) (hu : ‖u‖ = 1) :
    F (f.inPoint p u 0) = Real.exp (-(f.size / 2) ^ 2) * F p := by
  have h := f.norm_half_size_mul hu
  rw [inPoint_zero, f.apply_saddlePoint_eq hp (by simpa using f.size_pos)
    (h.trans_lt (half_lt_self f.size_pos)), h]
  simp

/-- The value of `F` at a point of the bidisc on the axis that shrinks is not zero. -/
theorem apply_inPoint_zero_ne_zero (f : LefschetzFlow ρ c F C) (hF : IsLefschetzFunction ρ c F C)
    (hp : p ∈ C) (hu : ‖u‖ = 1) : F (f.inPoint p u 0) ≠ 0 := by
  rw [f.apply_inPoint_zero hp hu]
  exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne')
    (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))

/-- The points of the bidisc on the axis that shrinks lie in the interior of the domain. -/
theorem level_inPoint_zero_lt (f : LefschetzFlow ρ c F C) (hp : p ∈ C) (hu : ‖u‖ = 1) :
    ρ (f.inPoint p u 0) < c := by
  rw [inPoint_zero]
  exact f.level_saddlePoint_lt p hp _ _ (by simpa using f.size_pos)
    ((f.norm_half_size_mul hu).trans_lt (half_lt_self f.size_pos))

/-- The orbits that end at a critical point do not leave the domain. -/
theorem level_apply_inPoint_zero_ne (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C)
    (hp : p ∈ C) (hu : ‖u‖ = 1) (t : ℝ) : ρ (f t (f.inPoint p u 0)) ≠ c := fun hc => by
  have hs := f.size_pos
  have ht := f.isRadialFlow.pos_of_apply_eq hρ (f.level_inPoint_zero_lt hp hu) hc
    (f.isRadialFlow.apply_ne_zero (f.apply_inPoint_zero_ne_zero hF hp hu) hc.le)
  have h1 : Real.exp (-t) * ‖(f.size / 2 * u : ℂ)‖ < f.size := by
    rw [f.norm_half_size_mul hu]
    exact (mul_le_of_le_one_left (half_pos hs).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.le))).trans_lt (half_lt_self hs)
  rw [inPoint_zero, f.apply_saddlePoint p hp 0 _ t (by simpa using hs)
    ((f.norm_half_size_mul hu).trans_lt (half_lt_self hs)) (by simpa using hs) h1] at hc
  refine (f.level_saddlePoint_lt p hp _ _ (by simpa using hs) ?_).ne hc
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M]
  {ι : M → V}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The core of an annulus consists of the points to which the orbits that end at the critical point
are carried. -/
theorem image_cutAnnulus (f : LefschetzFlow ρ c F C) (ι : M → V) (k : ℝ) (p : V) :
    f.cutAnnulus ι k p '' Metric.sphere 0 (3 / 2) =
      (fun u => f.page ι (f.inPoint p u 0)) '' Metric.sphere 0 1 := by
  have key : ∀ z : ℂ, ‖z‖ = 3 / 2 → f.cutAnnulus ι k p z = f.page ι (f.inPoint p (z / ‖z‖) 0) :=
    fun z hz => by simp [cutAnnulus, hz]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := mem_sphere_zero_iff_norm.1 hz
    refine ⟨z / ‖z‖, ?_, (key z hz').symm⟩
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, hz']
    norm_num
  · rintro ⟨u, hu, rfl⟩
    have hu' := mem_sphere_zero_iff_norm.1 hu
    have h1 : ‖(3 / 2 * u : ℂ)‖ = 3 / 2 := by
      rw [norm_mul, hu', mul_one]
      norm_num
    refine ⟨3 / 2 * u, mem_sphere_zero_iff_norm.2 h1, ?_⟩
    rw [key _ h1, h1]
    congr 2
    push_cast
    field_simp

/-- The cores are closed. -/
theorem isClosed_image_cutAnnulus [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] [T2Space M]
    (hρ : IsSteinFillable.IsSteinDomain ρ c) (hF : IsLefschetzFunction ρ c F C)
    (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ) (hp : p ∈ C) :
    IsClosed (f.cutAnnulus ι k p '' Metric.sphere 0 (3 / 2)) := by
  rw [image_cutAnnulus]
  refine ((isCompact_sphere 0 1).image_of_continuousOn fun u hu => ?_).isClosed
  have hu' := mem_sphere_zero_iff_norm.1 hu
  have hlt := (f.norm_half_size_mul hu').trans_lt (half_lt_self f.size_pos)
  have hs : ‖(0 : ℂ)‖ < f.size := by simpa using f.size_pos
  refine ContinuousAt.continuousWithinAt (ContMDiffAt.continuousAt (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 3)
    (n := ∞) ?_)
  refine contMDiffAt_page hρ hF hι (s := s) ?_ ?_ (f.apply_inPoint_zero_ne_zero hF hp hu')
    h.time_nonpos
    (h.norm_lt_depth p hp u 0 hu' (by simpa using h.scale_pos.le) (by simpa using
      (mul_pos h.scale_pos h.width_pos).le))
  · simp only [inPoint_zero]
    refine ContMDiffAt.comp (g := fun z : ℂ × ℂ => saddlePoint (f.chart p) z.1 z.2)
      (f := fun v : ℂ => ((0 : ℂ), (f.size / 2 * v : ℂ))) u
      (contMDiffAt_saddlePoint (f.chart_mem p hp) (f.mem_target p hp _ _ hs hlt)) ?_
    exact (contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt
  · have hc : Continuous fun u : ℂ => ‖(f.size / 2 * u : ℂ)‖ := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with v hv
    rw [inPoint_zero]
    exact (f.level_saddlePoint_lt p hp _ _ hs hv).le

/-- Near the binding the points of the boundary are carried by little. -/
theorem tendsto_page (hρ : Continuous ρ) (hF : Continuous F) (hι : IsLevelMap ρ c ι) {l : M}
    (hl : F (ι l) = 0) :
    Tendsto (fun y => f.page ι (ι y)) (𝓝[{y | F (ι y) ≠ 0}] l) (𝓝 l) := by
  have hιc := hι.isEmbedding.continuous
  have hlc := hι.apply_eq l
  have hld := f.tube.mem_domain _ hl hlc.le
  have hcc : Continuous fun y => f.tube.centre (ι y) :=
    f.tube.contMDiff_centre.continuous.comp hιc
  have hcl : c - f.tube.depth < ρ (f.tube.centre (ι l)) := by
    by_contra! hle
    have h1 := f.tube.level_toFun_lt _ (f.tube.centre_mem _ hld) (f.tube.apply_centre _ hld) hle 0
      (by simpa using f.tube.radius_pos)
    rw [← hl, f.tube.toFun_centre _ hld] at h1
    exact h1.ne hlc
  have hev : ∀ᶠ y in 𝓝[{y | F (ι y) ≠ 0}] l,
      ι (f.page ι (ι y)) = f.tube (f.tube.centre (ι y), -(‖F (ι y)‖ / F (ι y)) * F (ι y)) := by
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(hρ.comp hcc).continuousAt.eventually (lt_mem_nhds hcl),
      (hF.comp hιc).norm.continuousAt.eventually (gt_mem_nhds
        (show ‖F (ι l)‖ < f.depth by simpa [hl] using f.depth_pos))] with y h1 h2 hFy
    have hyc := hι.apply_eq y
    have hyd := f.mem_domain _ hyc.le h2
    have hn := norm_neg_div hFy
    have h3 : ρ (f.turn (-(‖F (ι y)‖ / F (ι y))) (ι y)) = c := by
      have h4 := f.tube.level_toFun _ (f.tube.centre_mem _ hyd) (f.tube.apply_centre _ hyd) h1
      have h5 := h4 _ (f.tube.norm_lt _ hyd)
      rw [f.tube.toFun_centre _ hyd, hyc] at h5
      rw [turn, h4 _ (norm_mul_lt hyc.le h2 hn.le), norm_mul, hn, one_mul, ← h5]
    obtain ⟨y', hy'⟩ : f.turn (-(‖F (ι y)‖ / F (ι y))) (ι y) ∈ range ι := by
      rw [hι.range_eq]
      exact h3
    have h6 : F (ι y') ≠ 0 := by
      rw [hy', apply_turn hyc.le h2 hn.le]
      exact mul_ne_zero (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)) hFy
    rw [page, carry_eq hρ hι hyc.le le_rfl (by rwa [f.isRadialFlow.map_zero]) hn.le (t := 0)
      (by rw [f.isRadialFlow.map_zero, f.isRadialFlow.map_zero, hy']) h6, hy', turn]
  refine hι.isEmbedding.isInducing.tendsto_nhds_iff.2
    (Tendsto.congr' (hev.mono fun y hy => hy.symm) ?_)
  have h0 : f.tube (f.tube.centre (ι l), 0) = ι l := by
    rw [← hl]
    exact f.tube.toFun_centre _ hld
  rw [← h0]
  refine (f.tube.contMDiff_toFun.continuous.tendsto _).comp ((hcc.tendsto l).mono_left
    nhdsWithin_le_nhds |>.prodMk_nhds ?_)
  refine squeeze_zero_norm' (a := fun y => ‖F (ι y)‖) (eventually_nhdsWithin_iff.2
    (Eventually.of_forall fun y hFy => ?_)) ?_
  · rw [norm_mul, norm_neg_div hFy, one_mul]
  · have := ((hF.comp hιc).norm.tendsto l).mono_left
      (nhdsWithin_le_nhds : 𝓝[{y | F (ι y) ≠ 0}] l ≤ 𝓝 l)
    simpa [hl] using this

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- Near a point of the boundary that is carried to the page off a closed set all points are carried
to the same piece of the page. -/
theorem exists_mem_nhds_page (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) {Z K : Set M} (hK : IsClosed K)
    (hZ : ∀ a, F (ι a) ≠ 0 → F (ι a) = -(‖F (ι a)‖ : ℂ) → a ∈ Z) {y : M} (hFy : F (ι y) ≠ 0)
    (hs : s ≤ 0) (h : ‖F (f s (ι y))‖ < f.depth) (hyK : f.page ι (ι y) ∉ K) (q : M) :
    ∃ N ∈ 𝓝 y, ∀ a ∈ N, ∀ b ∈ N, f.page ι (ι a) ∈ connectedComponentIn (Z \ K) q →
      f.page ι (ι b) ∈ connectedComponentIn (Z \ K) q := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hιc := hι.isEmbedding.continuous
  have hFι := hF.contMDiff.continuous.comp hιc
  have hfι : Continuous fun a => ‖F (f s (ι a))‖ := (hF.contMDiff.continuous.comp
    (f.isRadialFlow.contMDiff.continuous.comp (continuous_const.prodMk hιc))).norm
  have hr : ∀ a, F (ι a) ≠ 0 → ‖F (f s (ι a))‖ < f.depth →
      ContinuousAt (fun a => f.page ι (ι a)) a := fun a h0 h1 =>
    (contMDiffAt_page hρ hF hι hι.contMDiff.contMDiffAt
      (Eventually.of_forall fun z => (hι.apply_eq z).le) h0 hs h1).continuousAt
  obtain ⟨N, hN, hNo, hyN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    this y _ ((hFι.continuousAt.eventually_ne hFy).and
      ((hfι.continuousAt.eventually (gt_mem_nhds h)).and
        ((hr y hFy h).eventually (hK.isOpen_compl.eventually_mem hyK))))
  refine ⟨N, hNo.mem_nhds hyN, fun a ha b hb haP => ?_⟩
  rw [connectedComponentIn_eq haP]
  refine (hNc.isPreconnected.image (fun a => f.page ι (ι a)) fun a ha =>
    (hr a (hN ha).1 (hN ha).2.1).continuousWithinAt).subset_connectedComponentIn
      (mem_image_of_mem _ ha) ?_ (mem_image_of_mem _ hb)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨t, -, h1, h2⟩ := exists_apply_eq_page hρ hF hι (hι.apply_eq a).le (hN ha).1 hs
    (hN ha).2.1
  exact ⟨hZ _ h2 h1, (hN ha).2.2⟩

variable {y q : M}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- A point of the page of a critical value whose orbit comes from the zero fibre is not carried to
the core. -/
theorem page_notMem_cutAnnulus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (hFy : F (ι y) ≠ 0) (hray : F (ι y) * ‖F p‖ = ‖F (ι y)‖ * F p) {r : ℝ}
    (hr : r ≤ 0) (hyr : ‖F (f r (ι y))‖ < f.depth) :
    f.page ι (ι y) ∉ f.cutAnnulus ι k p '' Metric.sphere 0 (3 / 2) := by
  rw [image_cutAnnulus]
  rintro ⟨u, hu, e⟩
  have hu' := mem_sphere_zero_iff_norm.1 hu
  obtain ⟨t, ht⟩ := exists_apply_eq_of_page_eq hρ hF hι (x := f.inPoint p u 0)
    (f.level_inPoint_zero_lt hp hu').le (hι.apply_eq y).le
    (f.apply_inPoint_zero_ne_zero hF hp hu') h.time_nonpos hr
    (h.norm_lt_depth p hp u 0 hu' (by simpa using h.scale_pos.le) (by simpa using
      (mul_pos h.scale_pos h.width_pos).le)) hyr (by
        rw [f.apply_inPoint_zero hp hu', norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        push_cast
        linear_combination (Complex.exp (-(f.size / 2) ^ 2)) * hray) hFy e.symm
  exact level_apply_inPoint_zero_ne hρ.1.continuous hF hp hu' t (by rw [ht, hι.apply_eq])

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The points of the page of angle `π` off the core are carried there from the page of the critical
value. -/
theorem exists_page_eq (hρ : IsSteinFillable.IsSteinDomain ρ c) (hF : IsLefschetzFunction ρ c F C)
    (hι : IsLevelMap ρ c ι) (hp : p ∈ C) (hFq : F (ι q) ≠ 0) (hq : F (ι q) = -(‖F (ι q)‖ : ℂ))
    (hqK : q ∉ f.cutAnnulus ι k p '' Metric.sphere 0 (3 / 2)) :
    ∃ y, F (ι y) ≠ 0 ∧ F (ι y) * ‖F p‖ = ‖F (ι y)‖ * F p ∧
      (∃ r ≤ 0, ‖F (f r (ι y))‖ < f.depth) ∧ f.page ι (ι y) = q := by
  have hρc := hρ.1.continuous
  have hp0 := norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
  have hpn : (‖F p‖ : ℂ) ≠ 0 := by exact_mod_cast hp0
  have hqc := (hι.apply_eq q).le
  have hqn : (‖F (ι q)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hFq
  obtain ⟨r, hr, hqr⟩ := exists_norm_lt_depth_of_ray (f := f) hρ hF hqc fun z hz hray => by
    have h1 : F z = ((-‖F z‖ : ℝ) : ℂ) := by
      refine mul_right_cancel₀ hqn ?_
      push_cast
      linear_combination hray + (‖F z‖ : ℂ) * hq
    have h2 := hF.mem_slitPlane z hz
    rw [h1, Complex.ofReal_mem_slitPlane] at h2
    exact absurd (norm_nonneg (F z)) (by linarith)
  have hrc := f.isRadialFlow.apply_le hρc hqc hr
  have hl : ‖-(F p / ‖F p‖)‖ = 1 := by
    rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self hp0]
  -- the orbit of `q`, turned to the ray of the critical value
  set x := f.turn (-(F p / ‖F p‖)) (f r (ι q)) with hx
  have hxc : ρ x ≤ c := level_turn hrc hqr hl.le
  have hxr : ‖F x‖ < f.depth := norm_turn_lt hrc hqr hl.le
  have hxr' : ‖F (f 0 x)‖ < f.depth := by rwa [f.isRadialFlow.map_zero]
  have hFr : F (f r (ι q)) = -(‖F (f r (ι q))‖ : ℂ) := by
    have h1 := f.isRadialFlow.apply_mul_norm hρc hqc hr
    refine mul_right_cancel₀ hqn ?_
    linear_combination h1 + (‖F (f r (ι q))‖ : ℂ) * hq
  have hFr0 := f.isRadialFlow.apply_ne_zero hFq hrc
  have hFx : F x = -(F p / ‖F p‖) * F (f r (ι q)) := apply_turn hrc hqr hl.le
  have hx0 : F x ≠ 0 := hFx ▸ mul_ne_zero (norm_ne_zero_iff.1 (hl ▸ one_ne_zero)) hFr0
  have hxray : F x * ‖F p‖ = ‖F x‖ * F p := by
    rw [hFx, norm_mul, hl, one_mul]
    field_simp
    linear_combination -F p * hFr
  have hpage : f.page ι x = q := by
    rw [page_eq_of_turn hρ hF hι hqc hxc hFq hr le_rfl hqr hl (f.isRadialFlow.map_zero x),
      page_self hρ hF hι hFq hq]
  obtain ⟨t, ht, htc⟩ : ∃ t, 0 ≤ t ∧ ρ (f t x) = c := by
    by_contra! hstay
    obtain ⟨t, u, hu, e⟩ := exists_apply_eq_inPoint_zero hρ hF hp hxc
      (fun hxp => (depth_le_norm hF hp).not_gt (hxp ▸ hxr)) hx0 hxray hstay
    rw [image_cutAnnulus] at hqK
    refine hqK ⟨u, mem_sphere_zero_iff_norm.2 hu, ?_⟩
    change f.page ι (f.inPoint p u 0) = q
    rw [← e, page_apply hρ hF hι hxc hx0 le_rfl hxr'
      (by rw [e]; exact (f.level_inPoint_zero_lt hp hu).le), hpage]
  obtain ⟨y, hy⟩ : f t x ∈ range ι := by
    rw [hι.range_eq]
    exact htc
  have hback : f (-t) (ι y) = x := by
    rw [hy, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]
  refine ⟨y, ?_, ?_, ⟨-t, neg_nonpos.2 ht, by rwa [hback]⟩, ?_⟩
  · rw [hy]
    exact f.isRadialFlow.apply_ne_zero hx0 htc.le
  · rw [hy]
    exact apply_mul_norm_of_ray hρc hxc htc.le hx0 hxray
  · rw [hy, page_apply hρ hF hι hxc hx0 le_rfl hxr' htc.le, hpage]

/-- **No core cuts off a piece.**  Every piece of the page of angle `π` off the core of an annulus
reaches the binding. -/
theorem nonempty_closure_inter_cutAnnulus [T2Space V] [T2Space M]
    (hρ : IsSteinFillable.IsSteinDomain ρ c) (hF : IsLefschetzFunction ρ c F C)
    (hι : IsLevelMap ρ c ι) {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ)) (hL : L.carrier = {x | F (ι x) = 0})
    (h : f.IsCutScale k s δ) (hp : p ∈ C)
    (hq : q ∈ ({q | π q = -1} \ L.carrier) \ f.cutAnnulus ι k p '' Metric.sphere 0 (3 / 2)) :
    (closure (connectedComponentIn
      (({q | π q = -1} \ L.carrier) \ f.cutAnnulus ι k p '' Metric.sphere 0 (3 / 2)) q) ∩
        L.carrier).Nonempty := by
  have hρc := hρ.1.continuous
  have hFc := hF.contMDiff.continuous
  have hιc := hι.isEmbedding.continuous
  have hK := isClosed_image_cutAnnulus hρ hF hι h hp
  have hZ : ∀ a, a ∈ {q | π q = -1} \ L.carrier ↔
      F (ι a) ≠ 0 ∧ F (ι a) = -(‖F (ι a)‖ : ℂ) := fun a => by
    rw [hL, Set.mem_sdiff, and_comm]
    refine and_congr_right fun ha => ?_
    have h1 : (‖F (ι a)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
    change π a = -1 ↔ _
    rw [hπ, div_eq_iff h1, neg_one_mul]
  have hnhds := fun {y : M} {r : ℝ} => exists_mem_nhds_page (f := f) (s := r) (y := y) hρ hF hι hK
    fun a h1 h2 => (hZ a).2 ⟨h1, h2⟩
  set P := connectedComponentIn (({q | π q = -1} \ L.carrier) \
    f.cutAnnulus ι k p '' Metric.sphere 0 (3 / 2)) q
  -- the points of the page of the critical value that are carried to the piece
  set Q : Set M := {y | F (ι y) ≠ 0 ∧ F (ι y) * ‖F p‖ = ‖F (ι y)‖ * F p ∧
    (∃ s ≤ 0, ‖F (f s (ι y))‖ < f.depth) ∧ f.page ι (ι y) ∈ P}
  have hne : Q.Nonempty := by
    obtain ⟨hq0, hqn⟩ := (hZ q).1 hq.1
    obtain ⟨y, h1, h2, h3, h4⟩ := exists_page_eq hρ hF hι hp hq0 hqn hq.2
    exact ⟨y, h1, h2, h3, h4 ▸ mem_connectedComponentIn hq⟩
  have hQopen : ∀ y ∈ Q, ∀ᶠ a in 𝓝 y, F (ι a) * ‖F p‖ = ‖F (ι a)‖ * F p → a ∈ Q := by
    rintro y ⟨h0, hray, ⟨s, hs, hy⟩, hyP⟩
    obtain ⟨N, hN, hNP⟩ := hnhds h0 hs hy (page_notMem_cutAnnulus hρ hF hι h hp h0 hray hs hy) q
    have hc : Continuous fun a => ‖F (f s (ι a))‖ := (hFc.comp
      (f.isRadialFlow.contMDiff.continuous.comp (continuous_const.prodMk hιc))).norm
    filter_upwards [hN, hc.continuousAt.eventually (gt_mem_nhds hy),
      (hFc.comp hιc).continuousAt.eventually_ne h0] with a h1 h2 h3 h4
    exact ⟨h3, h4, ⟨s, hs, h2⟩, hNP y (mem_of_mem_nhds hN) a h1 hyP⟩
  have hQclosed : ∀ y ∈ closure Q, F (ι y) ≠ 0 →
      ¬Tendsto (fun t => f t (ι y)) atBot (𝓝 p) → y ∈ Q := fun y hy h0 hlim => by
    have hyn : (‖F (ι y)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    have hray : F (ι y) * ‖F p‖ = ‖F (ι y)‖ * F p :=
      closure_minimal (s := Q) (t := {y | F (ι y) * ‖F p‖ = ‖F (ι y)‖ * F p}) (fun a ha => ha.2.1)
        (isClosed_eq (by fun_prop) (by fun_prop)) hy
    obtain ⟨r, hr, hyr⟩ := exists_norm_lt_depth_of_ray (f := f) hρ hF (hι.apply_eq y).le
      fun z hz hz' => by
        rwa [hF.eq_of_mul_norm_eq hp hz (mul_right_cancel₀ hyn (by
          linear_combination (‖F p‖ : ℂ) * hz' + (‖F z‖ : ℂ) * hray))]
    obtain ⟨N, hN, hNP⟩ := hnhds h0 hr hyr (page_notMem_cutAnnulus hρ hF hι h hp h0 hray hr hyr) q
    obtain ⟨a, haN, haQ⟩ := mem_closure_iff_nhds.1 hy N hN
    exact ⟨h0, hray, ⟨r, hr, hyr⟩, hNP a haN y (mem_of_mem_nhds hN) haQ.2.2.2⟩
  have hcl : ∀ y ∈ closure (ι '' Q), ∃ a ∈ closure Q, ι a = y := fun y hy => by
    obtain ⟨a, rfl⟩ : y ∈ range ι := by
      rw [hι.range_eq]
      refine closure_minimal ?_ (isClosed_eq hρc continuous_const) hy
      rintro _ ⟨a, -, rfl⟩
      exact hι.apply_eq a
    exact ⟨a, by rwa [hι.isEmbedding.closure_eq_preimage_closure_image], rfl⟩
  obtain ⟨y, hy, hFy⟩ := f.isRadialFlow.exists_mem_closure_eq_zero hρ.2.1 hρc hF hp (hne.image ι)
    (by
      rintro _ ⟨y, -, rfl⟩
      exact hι.apply_eq y)
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2.1)
    (by
      rintro _ ⟨y, ⟨-, -, ⟨s, hs, hy⟩, -⟩, rfl⟩
      exact not_tendsto_of_norm_lt hρc hF hp (hι.apply_eq y).le hs hy)
    (by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hQopen y hy
      rw [hι.isEmbedding.isInducing.nhds_eq_comap, eventually_comap] at h1
      filter_upwards [h1] with z hz hzc hzr
      obtain ⟨a, rfl⟩ : z ∈ range ι := by
        rw [hι.range_eq]
        exact hzc
      exact ⟨a, hz a rfl hzr, rfl⟩)
    (by
      rintro y hy h0 hlim
      obtain ⟨a, ha, rfl⟩ := hcl y hy
      exact ⟨a, hQclosed a ha h0 hlim, rfl⟩)
  obtain ⟨l, hl, rfl⟩ := hcl y hy
  have := mem_closure_iff_nhdsWithin_neBot.1 hl
  have hQF : Q ⊆ {y | F (ι y) ≠ 0} := fun a ha => ha.1
  have hQP : ∀ a ∈ Q, f.page ι (ι a) ∈ P := fun a ha => ha.2.2.2
  exact ⟨l, mem_closure_of_tendsto ((tendsto_page (f := f) hρc hFc hι hFy).mono_left
    (nhdsWithin_mono l hQF)) (eventually_nhdsWithin_of_forall hQP), hL ▸ hFy⟩

end FurtherProofs.ContactClass.LefschetzFlow

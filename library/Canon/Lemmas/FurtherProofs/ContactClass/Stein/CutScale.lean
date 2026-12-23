/-
Constants for the solid tori and the annuli of a Lefschetz flow.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutAnnuli

/-!
# The constants of the cut trivialisation

The orbits that come from a critical point leave the domain, those that end at one come from the
zero fibre, and small turns near the zero fibre move the latter by little.  By compactness the same
holds for the orbits beside them.

## Main result

* `FurtherProofs.ContactClass.LefschetzFlow.exists_isCutScale`: the constants for the solid tori
  and the annuli exist.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Metric Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} {k s : ℝ} {p : V}

/-- On the ray of a critical value there is no other critical value. -/
theorem _root_.FurtherProofs.ContactClass.IsLefschetzFunction.eq_of_eq_mul
    (hF : IsLefschetzFunction ρ c F C) (hp : p ∈ C) {q x : V} (hq : q ∈ C) {a : ℝ} (ha : 0 < a)
    (hx : F x = a * F p) (e : F q * ‖F x‖ = ‖F q‖ * F x) : q = p := by
  refine hF.eq_of_mul_norm_eq hp hq ?_
  rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at e
  refine mul_left_cancel₀ (show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne') ?_
  push_cast at e
  linear_combination e

/-- The orbits near the ones that come from a critical point leave the domain. -/
theorem eventually_exists_level_eq (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (f : LefschetzFlow ρ c F C) (hp : p ∈ C) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ u ∈ sphere (0 : ℂ) 1, ∃ t, ρ (f t (f.outPoint p u z)) = c := by
  have hρc := hρ.1.continuous
  have hr := half_lt_self f.size_pos
  have hr0 := half_pos f.size_pos
  have hp0 := Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)
  refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun u hu => ?_
  rw [mem_sphere_zero_iff_norm] at hu
  have hx : ‖(f.size / 2 * u : ℂ)‖ < f.size := (norm_half_size_mul f hu).trans_lt hr
  have h0 : f.outPoint p u 0 = saddlePoint (f.chart p) (f.size / 2 * u) 0 := by simp [outPoint]
  have hn : 1 < Real.exp ((f.size / 2) ^ 2) := Real.one_lt_exp_iff.2 (by positivity)
  have hFx : F (f.outPoint p u 0) = (Real.exp ((f.size / 2) ^ 2) : ℝ) * F p := by
    rw [h0, f.apply_saddlePoint_eq hp hx (by simpa using f.size_pos), norm_half_size_mul f hu]
    simp
  have hray : ∀ q ∈ C, F q * ‖F (f.outPoint p u 0)‖ = ‖F q‖ * F (f.outPoint p u 0) → q = p :=
    fun q hq e => hF.eq_of_eq_mul hp hq (Real.exp_pos _) hFx e
  have hlt : ‖F p‖ < ‖F (f.outPoint p u 0)‖ := by
    rw [hFx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact lt_mul_of_one_lt_left (norm_pos_iff.2 hp0) hn
  obtain ⟨t, ht0, ht⟩ := f.isRadialFlow.exists_leaves hρ.2.1 hρc hF.contMDiff.continuous
    (h0 ▸ (f.level_saddlePoint_lt p hp _ _ hx (by simpa using f.size_pos)).le)
    (fun h => by
      have h1 := hray _ h (by ring)
      rw [h1] at hlt
      exact hlt.false) (norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)) fun q hq e => by
        rw [hray q hq e]
        exact hlt.le
  have hFt : F (f t (f.outPoint p u 0)) ≠ 0 := by
    have h1 := f.isRadialFlow.norm_apply_le hρc ht.le (neg_nonpos.2 ht0)
    rw [← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero] at h1
    exact norm_pos_iff.1 (((norm_nonneg _).trans_lt hlt).trans_le h1)
  have hc : ContinuousAt (fun q : ℂ × ℂ => f.outPoint p q.2 q.1) (0, u) := by
    refine ContinuousAt.comp (g := fun z : ℂ × ℂ => saddlePoint (f.chart p) z.1 z.2)
      (f := fun q : ℂ × ℂ => (f.size / 2 * q.2, q.1 * q.2 / (f.size / 2))) ?_ (by fun_prop)
    exact (contMDiffAt_saddlePoint (f.chart_mem p hp) (f.mem_target p hp _ _ hx
      (by simpa using f.size_pos))).continuousAt
  have hct : ContinuousAt (fun q : ℂ × ℂ => f t (f.outPoint p q.2 q.1)) (0, u) :=
    (f.isRadialFlow.contMDiff.continuous.comp (Continuous.prodMk_right t)).continuousAt.comp hc
  filter_upwards [hct.eventually (f.isRadialFlow.eventually_exists_apply_eq hρc ht hFt univ_mem
    one_pos)] with q ⟨r, _, hr, _⟩
  exact ⟨r + t, by rw [f.isRadialFlow.map_add, hr]⟩

/-- The orbits that end at a critical point come from the zero fibre, and so do the ones beside them
on the same ray, all within one time. -/
theorem exists_forall_norm_lt_depth (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (f : LefschetzFlow ρ c F C)
    (hk : 2 * k < (f.size / 2) ^ 2) :
    ∃ s ≤ 0, ∀ p ∈ C, ∀ u ∈ sphere (0 : ℂ) 1, ∀ w ∈ Icc (-(2 * k)) (2 * k),
      ‖F (f s (f.inPoint p u (w * Complex.I)))‖ < f.depth := by
  have hρc := hρ.1.continuous
  have hFc := hF.contMDiff.continuous
  have hr := half_lt_self f.size_pos
  have hfc : ∀ t : ℝ, Continuous (f t) := fun t =>
    f.isRadialFlow.contMDiff.continuous.comp (Continuous.prodMk_right t)
  have hxy : ∀ {u : ℂ} {w : ℝ}, u ∈ sphere (0 : ℂ) 1 → w ∈ Icc (-(2 * k)) (2 * k) →
      ‖conj (w * Complex.I) * u / (f.size / 2)‖ < f.size / 2 ∧
        ‖(f.size / 2 * u : ℂ)‖ = f.size / 2 := fun {u w} hu hw => by
    rw [mem_sphere_zero_iff_norm] at hu
    exact ⟨norm_conj_mul_div_lt f hk hu (by simpa using abs_le.2 hw), norm_half_size_mul f hu⟩
  set K : Set V := ⋃ p ∈ C, (fun q : ℂ × ℝ => f.inPoint p q.1 (q.2 * Complex.I)) ''
    (sphere (0 : ℂ) 1 ×ˢ Icc (-(2 * k)) (2 * k)) with hK
  have hKc : IsCompact K := by
    refine C.isCompact_biUnion fun p hp => ((isCompact_sphere _ _).prod
      isCompact_Icc).image_of_continuousOn fun q hq => ContinuousAt.continuousWithinAt ?_
    obtain ⟨h1, h2⟩ := hxy hq.1 hq.2
    refine ContinuousAt.comp (g := fun z : ℂ × ℂ => saddlePoint (f.chart p) z.1 z.2)
      (f := fun q : ℂ × ℝ => (conj (q.2 * Complex.I) * q.1 / (f.size / 2), f.size / 2 * q.1)) ?_
      (by fun_prop)
    exact (contMDiffAt_saddlePoint (f.chart_mem p hp) (f.mem_target p hp _ _ (h1.trans hr)
      (h2.trans_lt hr))).continuousAt
  obtain ⟨n, hn⟩ := hKc.elim_directed_cover
    (fun n : ℕ => ⋃ m : ℕ, ⋃ _ : m ≤ n, {x | ‖F (f (-m) x)‖ < f.depth})
    (fun n => isOpen_iUnion fun m => isOpen_iUnion fun _ =>
      isOpen_lt (hFc.comp (hfc _)).norm continuous_const) (fun x hx => by
      obtain ⟨p, hp, ⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨h1, h2⟩ := hxy hu hw
      have hp0 := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
      have hle := (f.level_saddlePoint_lt p hp _ _ (h1.trans hr) (h2.trans_lt hr)).le
      have hFx := f.apply_saddlePoint_eq hp (h1.trans hr) (h2.trans_lt hr)
      rw [conj_mul_inPoint f (mem_sphere_zero_iff_norm.1 hu)] at hFx
      have hFx' : F (f.inPoint p u (w * Complex.I)) = (Real.exp (‖conj (w * Complex.I) * u /
          (f.size / 2)‖ ^ 2 - ‖(f.size / 2 * u : ℂ)‖ ^ 2) : ℝ) * F p := hFx.trans (by simp)
      have hFn := f.norm_apply_saddlePoint hp (h1.trans hr) (h2.trans_lt hr)
      have hlt : ‖F (f.inPoint p u (w * Complex.I))‖ < ‖F p‖ := by
        refine hFn.trans_lt (mul_lt_of_lt_one_left hp0 (Real.exp_lt_one_iff.2 (sub_neg.2 ?_)))
        rw [h2]
        exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
      have hray : ∀ q ∈ C, F q * ‖F (f.inPoint p u (w * Complex.I))‖ =
          ‖F q‖ * F (f.inPoint p u (w * Complex.I)) → q = p := fun q hq e =>
        hF.eq_of_eq_mul hp hq (Real.exp_pos _) hFx' e
      rcases f.exists_norm_lt_or_exists_eq_saddlePoint hρ hF hle (fun h => by
        have h3 := hray _ h (mul_comm _ _)
        rw [inPoint, h3] at hlt
        exact hlt.false) with ⟨s, hs, h⟩ | ⟨q, hq, s, hs, a, ha, ha', e⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge (-s)
        refine mem_iUnion.2 ⟨m, mem_iUnion₂.2 ⟨m, le_rfl, ?_⟩⟩
        have h3 := f.isRadialFlow.norm_apply_le hρc (f.isRadialFlow.apply_le hρc hle hs)
          (t := -(m + s)) (neg_nonpos.2 (neg_le_iff_add_nonneg.1 hm))
        rw [← f.isRadialFlow.map_add, show -(m + s) + s = -m by ring] at h3
        exact h3.trans_lt h
      · exfalso
        obtain ⟨b, hb, h3, -⟩ := f.isRadialFlow.exists_mul hρc hle hs
        have h4 := f.apply_saddlePoint_eq hq ha' (y := 0) (by simpa using f.size_pos)
        have h5 : 1 ≤ b * Real.exp (‖a‖ ^ 2) :=
          one_le_mul_of_one_le_of_one_le hb (Real.one_le_exp (sq_nonneg _))
        have h6 : F (f.inPoint p u (w * Complex.I)) = (b * Real.exp (‖a‖ ^ 2) : ℝ) * F q := by
          rw [inPoint, h3, e, h4]
          simp
          ring
        have h7 : ‖F (f.inPoint p u (w * Complex.I))‖ = b * Real.exp (‖a‖ ^ 2) * ‖F q‖ := by
          rw [h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h5)]
        rw [h7, hray q hq (by rw [h7, h6]; push_cast; ring)] at hlt
        exact hlt.not_ge (le_mul_of_one_le_left hp0.le h5))
    (directed_of_isDirected_le fun a b hab => iUnion_mono fun m =>
      iUnion_mono' fun hm => ⟨hm.trans hab, Subset.rfl⟩)
  refine ⟨-n, neg_nonpos.2 n.cast_nonneg, fun p hp u hu w hw => ?_⟩
  obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 (hn (mem_biUnion hp ⟨(u, w), ⟨hu, hw⟩, rfl⟩))
  obtain ⟨h1, h2⟩ := hxy hu hw
  have h3 := f.isRadialFlow.apply_le hρc
    (f.level_saddlePoint_lt p hp _ _ (h1.trans hr) (h2.trans_lt hr)).le
    (neg_nonpos.2 (m.cast_nonneg (α := ℝ)))
  have h4 := f.isRadialFlow.norm_apply_le hρc h3
    (t := -(n - m : ℝ)) (neg_nonpos.2 (sub_nonneg.2 (Nat.cast_le.2 hm)))
  rw [← f.isRadialFlow.map_add, show -(n - m : ℝ) + -m = -n by ring] at h4
  exact h4.trans_lt h

/-- Turning at a fixed time moves the points continuously. -/
theorem continuous_slide (hF : Continuous F) (f : LefschetzFlow ρ c F C) (s : ℝ) :
    Continuous fun q : ℂ × V => f.slide s q.1 q.2 := by
  have hfc : ∀ t : ℝ, Continuous (f t) := fun t =>
    f.isRadialFlow.contMDiff.continuous.comp (Continuous.prodMk_right t)
  have h1 : Continuous fun q : ℂ × V => f s q.2 := (hfc s).comp continuous_snd
  exact (hfc _).comp (f.tube.contMDiff_toFun.continuous.comp
    ((f.tube.contMDiff_centre.continuous.comp h1).prodMk (continuous_fst.mul (hF.comp h1))))

/-- Near the orbits that end at a critical point small turns move the orbits by little. -/
theorem eventually_exists_slide_eq (hρ : Continuous ρ) (hF : Continuous F)
    (f : LefschetzFlow ρ c F C) (hk0 : 0 < k) (hk : 2 * k < (f.size / 2) ^ 2) (hs : s ≤ 0)
    (hp : p ∈ C) (h : ∀ u ∈ sphere (0 : ℂ) 1, ∀ w ∈ Icc (-(2 * k)) (2 * k),
      ‖F (f s (f.inPoint p u (w * Complex.I)))‖ < f.depth) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ v ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-(2 * k)) (2 * k),
      ‖F (f s (f.inPoint p v.1 (q.1 + v.2 * Complex.I)))‖ < f.depth ∧
        ∃ x y : ℂ, ‖x‖ < f.size / 2 ∧ f.size / 4 < ‖y‖ ∧ ‖y‖ < f.size ∧
          |(conj x * y).im - v.2| < k / 8 ∧
            f.slide s (Circle.exp q.2) (f.inPoint p v.1 (q.1 + v.2 * Complex.I)) =
              saddlePoint (f.chart p) x y := by
  refine ((isCompact_sphere _ _).prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  have hr := half_lt_self f.size_pos
  have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  have h0 : ((0 : ℝ × ℝ).1 : ℂ) + w * Complex.I = w * Complex.I := by simp
  have h1 := norm_conj_mul_div_lt f hk hu' (z := (0 : ℝ × ℝ).1 + w * Complex.I)
    (by simpa using abs_le.2 hw)
  have h2 := norm_half_size_mul f hu'
  have hlt := h u hu w hw
  rw [← h0] at hlt
  have hm := f.mem_target p hp _ _ (h1.trans hr) (h2.trans_lt hr)
  have hX : ContinuousAt (fun r : (ℝ × ℝ) × ℂ × ℝ =>
      f.inPoint p r.2.1 (r.1.1 + r.2.2 * Complex.I)) (0, u, w) :=
    ContinuousAt.comp (g := fun z : ℂ × ℂ => saddlePoint (f.chart p) z.1 z.2)
      (f := fun r : (ℝ × ℝ) × ℂ × ℝ => (conj (r.1.1 + r.2.2 * Complex.I) * r.2.1 / (f.size / 2),
        f.size / 2 * r.2.1)) (contMDiffAt_saddlePoint (f.chart_mem p hp) hm).continuousAt
        (by fun_prop)
  set S : (ℝ × ℝ) × ℂ × ℝ → V := fun r =>
    f.slide s (Circle.exp r.1.2) (f.inPoint p r.2.1 (r.1.1 + r.2.2 * Complex.I)) with hSd
  have hS : ContinuousAt S (0, u, w) :=
    (continuous_slide hF f s).continuousAt.comp (ContinuousAt.prodMk (by fun_prop) hX)
  have hS0 : S (0, u, w) = saddlePoint (f.chart p) (conj ((0 : ℝ × ℝ).1 + w * Complex.I) * u /
      (f.size / 2)) (f.size / 2 * u) := by
    rw [inPoint] at hlt
    simp only [hSd]
    rw [slide, Prod.snd_zero, Circle.exp_zero, Circle.coe_one, inPoint,
      turn_one (f.isRadialFlow.apply_le hρ (f.level_saddlePoint_lt p hp _ _ (h1.trans hr)
        (h2.trans_lt hr)).le hs) hlt, ← f.isRadialFlow.map_add, neg_add_cancel,
      f.isRadialFlow.map_zero]
  have hsrc : S (0, u, w) ∈ (f.chart p).source := hS0 ▸ saddlePoint_mem_source hm
  have hc : ContinuousAt (fun r => (saddleCoord (f.chart p) (S r), r.2.2)) (0, u, w) :=
    (ContinuousAt.comp (g := saddleCoord (f.chart p))
      (contMDiffAt_saddleCoord (f.chart_mem p hp) hsrc).continuousAt hS).prodMk (by fun_prop)
  have hO : IsOpen {q : (ℂ × ℂ) × ℝ | ‖q.1.1‖ < f.size / 2 ∧ f.size / 4 < ‖q.1.2‖ ∧
      ‖q.1.2‖ < f.size ∧ |(conj q.1.1 * q.1.2).im - q.2| < k / 8} :=
    (isOpen_lt continuous_fst.fst.norm continuous_const).and
      ((isOpen_lt continuous_const continuous_fst.snd.norm).and
        ((isOpen_lt continuous_fst.snd.norm continuous_const).and
          (isOpen_lt ((Complex.continuous_im.comp ((Complex.continuous_conj.comp
            continuous_fst.fst).mul continuous_fst.snd)).sub continuous_snd).abs continuous_const)))
  filter_upwards [((hF.comp (f.isRadialFlow.contMDiff.continuous.comp
      (Continuous.prodMk_right s))).continuousAt.comp hX).norm.eventually (gt_mem_nhds hlt),
    hS.eventually_mem ((f.chart p).open_source.mem_nhds hsrc), hc.eventually_mem (hO.mem_nhds (by
      rw [hS0, saddleCoord_saddlePoint hm]
      refine ⟨h1, ?_⟩
      dsimp only
      rw [conj_mul_inPoint f hu', h2]
      have := f.size_pos
      exact ⟨by linarith, hr, by simpa using hk0⟩))] with r g1 g2 ⟨g3, g4, g5, g6⟩
  exact ⟨g1, _, _, g3, g4, g5, g6, (saddlePoint_saddleCoord g2).symm⟩

/-- **The solid tori and the annuli of a Lefschetz flow exist for suitable constants.** -/
theorem exists_isCutScale (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (f : LefschetzFlow ρ c F C) :
    ∃ k s δ, f.IsCutScale k s δ := by
  have hsq : 0 < (f.size / 2) ^ 2 := pow_pos (half_pos f.size_pos) 2
  -- the orbits near the ones that come from a critical point leave the domain
  obtain ⟨ε, hε, hout⟩ := Metric.eventually_nhds_iff_ball.1
    (C.eventually_all.2 fun p hp => f.eventually_exists_level_eq hρ hF hp)
  obtain ⟨k, hk0, hk⟩ := exists_between (half_pos (lt_min hsq hε))
  have hk' : 2 * k < min ((f.size / 2) ^ 2) ε := by linarith
  obtain ⟨hk1, hk2⟩ := lt_min_iff.1 hk'
  obtain ⟨s, hs, hin⟩ := f.exists_forall_norm_lt_depth hρ hF hk1
  -- small turns move the orbits that end at a critical point by little
  obtain ⟨η, hη, hslide⟩ := Metric.eventually_nhds_iff_ball.1
    (C.eventually_all.2 fun p hp => f.eventually_exists_slide_eq hρ.1.continuous
      hF.contMDiff.continuous hk0 hk1 hs hp (hin p hp))
  have hb : ∀ b : ℝ, 0 < b → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * k * δ < b := fun b hb =>
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds hb)
  obtain ⟨δ, hδ0, hδ1, hδη, hδπ, hδC⟩ := (eventually_mem_nhdsWithin.and <|
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)).and <| (hb η hη).and <|
      (C.eventually_all.2 fun p hp => hb (Real.pi - |(F p).arg|) (sub_pos.2 (abs_lt.2
        ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne
          (Complex.slitPlane_arg_ne_pi (hF.mem_slitPlane p hp))⟩))).and
        (C.eventually_all.2 fun p hp => C.eventually_all.2 fun q hq =>
          eventually_imp_distrib_left (p := p ≠ q).2 fun hpq => hb (|(F p).arg - (F q).arg| / 2)
            (half_pos (abs_sub_pos.2 fun e => hpq (hF.injOn_arg hp hq e))))).exists
  have hz : ∀ {p : V} {u z : ℂ} {α : ℝ}, p ∈ C → ‖u‖ = 1 → ‖z‖ ≤ 2 * k → |z.re| ≤ k * δ →
      |α| ≤ 2 * k * δ → _ := fun {p u z α} hp hu hz hre hα =>
    hslide (z.re, α) (by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      have := mul_pos hk0 hδ0
      exact ⟨hre.trans_lt (by linarith), hα.trans_lt hδη⟩) p hp (u, z.im)
        ⟨by simpa, abs_le.1 ((Complex.abs_im_le_norm z).trans hz)⟩
  exact ⟨k, s, δ, {
    scale_pos := hk0
    time_nonpos := hs
    width_pos := hδ0
    width_lt_one := hδ1
    lt_sq := hk1
    abs_arg_add_lt p hp := lt_sub_iff_add_lt'.1 (hδπ p hp)
    le_abs_sub p hp q hq hpq := by linarith [hδC p hp q hq hpq]
    exists_level_eq p hp u z hu hz := hout z (by simpa using hz.trans_lt hk2) p hp u (by simpa)
    norm_lt_depth p hp u z hu hz' hre := by
      have := (hz (α := 0) hp hu hz' hre (by
        simpa using (mul_pos (mul_pos two_pos hk0) hδ0).le)).1
      simpa using this
    exists_slide_eq p hp u z hu hz' hre α hα := by
      have := (hz hp hu hz' hre hα).2
      simpa using this }⟩

end FurtherProofs.ContactClass.LefschetzFlow

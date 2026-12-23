/-
The annuli of a Lefschetz flow.
-/
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutBlocks
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FrameSign
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.SaddleOrbit

/-!
# The annuli of a Lefschetz flow

The orbits of a Lefschetz flow that pass near a critical point on the side where they come in form
an annulus in the page of angle `π`.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.contMDiffOn_cutAnnulus`: the annulus is smooth.
* `FurtherProofs.ContactClass.LefschetzFlow.injOn_cutAnnulus`: it has no double points.
* `FurtherProofs.ContactClass.LefschetzFlow.apply_cutAnnulus`: it lies in the page.
* `FurtherProofs.ContactClass.LefschetzFlow.exists_carry_back`: near the annulus the boundary is
  carried back to the critical point.
* `FurtherProofs.ContactClass.LefschetzFlow.injective_mfderiv_cutAnnulus`: it is immersed.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Function Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} {f : LefschetzFlow ρ c F C} {k s δ : ℝ} {p : V} {u z : ℂ}

/-! ### The points where the orbits come in -/

/-- The stretched coordinate of a point where an orbit comes in is small. -/
theorem norm_conj_mul_div_lt (f : LefschetzFlow ρ c F C) (hk : 2 * k < (f.size / 2) ^ 2)
    (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 2 * k) : ‖conj z * u / (f.size / 2)‖ < f.size / 2 := by
  have h0 := half_pos f.size_pos
  have h1 : ‖(f.size / 2 : ℂ)‖ = f.size / 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
  rw [norm_div, norm_mul, hu, mul_one, Complex.norm_conj, h1, div_lt_iff₀ h0, ← sq]
  exact hz.trans_lt hk

/-- The stretched coordinate of a point where an orbit comes in is small. -/
theorem IsCutScale.norm_div_lt (h : f.IsCutScale k s δ) (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 2 * k) :
    ‖conj z * u / (f.size / 2)‖ < f.size / 2 :=
  norm_conj_mul_div_lt f h.lt_sq hu hz

/-- The shrunk coordinate of a point where an orbit comes in. -/
theorem norm_half_size_mul (f : LefschetzFlow ρ c F C) (hu : ‖u‖ = 1) :
    ‖(f.size / 2 * u : ℂ)‖ = f.size / 2 := by
  rw [norm_mul, hu, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (half_pos f.size_pos).le]

/-- The invariant of a point where an orbit comes in. -/
theorem conj_mul_inPoint (f : LefschetzFlow ρ c F C) (hu : ‖u‖ = 1) :
    conj (conj z * u / (f.size / 2)) * (f.size / 2 * u) = z := by
  have h0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast f.size_pos.ne'
  have h1 : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  simp only [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_ofNat]
  field_simp
  linear_combination z * h1

/-- A point where an orbit comes in lies in the interior of the domain. -/
theorem IsCutScale.level_inPoint_lt (h : f.IsCutScale k s δ) (hp : p ∈ C) (hu : ‖u‖ = 1)
    (hz : ‖z‖ ≤ 2 * k) : ρ (f.inPoint p u z) < c :=
  f.level_saddlePoint_lt p hp _ _ ((h.norm_div_lt hu hz).trans (half_lt_self f.size_pos))
    ((norm_half_size_mul f hu).trans_lt (half_lt_self f.size_pos))

/-- The value of `F` at a point where an orbit comes in. -/
theorem IsCutScale.exists_apply_inPoint (h : f.IsCutScale k s δ) (hp : p ∈ C) (hu : ‖u‖ = 1)
    (hz : ‖z‖ ≤ 2 * k) : ∃ a : ℝ, 0 < a ∧ F (f.inPoint p u z) =
      a * (F p * Complex.exp ((2 * z.re : ℝ) * Complex.I)) := by
  have h1 := f.apply_saddlePoint_eq hp ((h.norm_div_lt hu hz).trans (half_lt_self f.size_pos))
    ((norm_half_size_mul f hu).trans_lt (half_lt_self f.size_pos))
  rw [conj_mul_inPoint f hu] at h1
  exact ⟨_, Real.exp_pos _, h1⟩

/-- The coordinate in the annulus of the points on an orbit that comes in. -/
theorem blockCoord_eq (f : LefschetzFlow ρ c F C) (k : ℝ) (hu : ‖u‖ = 1) {x : V} {t : ℝ}
    (h1 : (saddleCoord (f.chart p) x).1 = Real.exp t * (conj z * u / (f.size / 2)))
    (h2 : (saddleCoord (f.chart p) x).2 = Real.exp (-t) * (f.size / 2 * u)) :
    f.blockCoord k p x = (3 / 2 - z.im / k : ℝ) * u := by
  have h3 : ((Real.exp t : ℝ) : ℂ) * (Real.exp (-t) : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have h4 : (f.size : ℂ) ≠ 0 := by exact_mod_cast f.size_pos.ne'
  have h5 : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have h6 := conj_mul_inPoint (z := z) f hu
  rw [blockCoord, h1, h2, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, h3, h6, one_mul, norm_mul,
    norm_half_size_mul f hu, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  congr 1
  push_cast
  field_simp

/-- There are no zeros of `F` among the points where the orbits come in. -/
theorem IsCutScale.apply_inPoint_ne_zero (h : f.IsCutScale k s δ) (hF : IsLefschetzFunction ρ c F C)
    (hp : p ∈ C) (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 2 * k) : F (f.inPoint p u z) ≠ 0 := by
  obtain ⟨a, ha, h1⟩ := h.exists_apply_inPoint hp hu hz
  rw [h1]
  exact mul_ne_zero (by exact_mod_cast ha.ne')
    (mul_ne_zero (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)) (Complex.exp_ne_zero _))

/-- The direction and the invariant of a point of the annulus. -/
theorem IsCutScale.norm_annulus (h : f.IsCutScale k s δ) (hz : 1 / 2 < ‖z‖) (hz' : ‖z‖ < 3) :
    ‖z / ‖z‖‖ = 1 ∧ ‖((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I : ℂ)‖ ≤ 2 * k ∧
      |((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I : ℂ).re| ≤ k * δ := by
  have h0 := h.scale_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self ((lt_of_le_of_lt (by norm_num) hz).ne')]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul, Real.norm_of_nonneg h0.le,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have := mul_pos h0 h.width_pos
    simpa using this.le

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Nonempty M] {ι : M → V}

/-- **The annulus lies in the page of angle `π`.** -/
theorem apply_cutAnnulus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (hz : 1 / 2 < ‖z‖) (hz' : ‖z‖ < 3) :
    F (ι (f.cutAnnulus ι k p z)) ≠ 0 ∧
      F (ι (f.cutAnnulus ι k p z)) = -(‖F (ι (f.cutAnnulus ι k p z))‖ : ℂ) := by
  obtain ⟨hu, hw, hre⟩ := h.norm_annulus hz hz'
  obtain ⟨t, -, h1, h2⟩ := exists_apply_eq_page hρ hF hι (h.level_inPoint_lt hp hu hw).le
    (h.apply_inPoint_ne_zero hF hp hu hw) h.time_nonpos (h.norm_lt_depth p hp _ _ hu hw hre)
  exact ⟨h2, h1⟩

/-- **The annulus has no double points.** -/
theorem injOn_cutAnnulus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) : InjOn (f.cutAnnulus ι k p) {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} := by
  rintro z ⟨hz1, hz2⟩ z' ⟨hz1', hz2'⟩ e
  obtain ⟨hu, hw, hre⟩ := h.norm_annulus hz1 hz2
  obtain ⟨hu', hw', hre'⟩ := h.norm_annulus hz1' hz2'
  obtain ⟨a, ha, h1⟩ := h.exists_apply_inPoint hp hu hw
  obtain ⟨a', ha', h1'⟩ := h.exists_apply_inPoint hp hu' hw'
  have hr := half_lt_self f.size_pos
  have hr0 := half_pos f.size_pos
  obtain ⟨t, ht⟩ := exists_apply_eq_of_page_eq hρ hF hι (h.level_inPoint_lt hp hu hw).le
    (h.level_inPoint_lt hp hu' hw').le (h.apply_inPoint_ne_zero hF hp hu hw) h.time_nonpos
    h.time_nonpos (h.norm_lt_depth p hp _ _ hu hw hre) (h.norm_lt_depth p hp _ _ hu' hw' hre') (by
      rw [h1, h1']
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg ha'.le]
      simp
      ring) (h.apply_inPoint_ne_zero hF hp hu' hw') e.symm
  obtain ⟨h2, h3⟩ := f.eq_of_apply_saddlePoint_eq hρ.1.continuous hF hp
    ((h.norm_div_lt hu hw).trans hr) ((norm_half_size_mul f hu).trans_lt hr)
    ((h.norm_div_lt hu' hw').trans hr) ((norm_half_size_mul f hu').trans_lt hr) ht
  have ht0 : t = 0 := by
    have h4 := congrArg norm h3
    rw [norm_half_size_mul f hu', norm_mul, norm_half_size_mul f hu, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), eq_comm, mul_eq_right₀ hr0.ne', Real.exp_eq_one_iff,
      neg_eq_zero] at h4
    exact h4
  subst ht0
  have h4 := conj_mul_inPoint (z := ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I : ℂ)) f hu
  have h5 := conj_mul_inPoint (z := ((k * (3 / 2 - ‖z'‖) : ℝ) * Complex.I : ℂ)) f hu'
  simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h2 h3
  rw [h2, h3, h4] at h5
  have h6 : ‖z‖ = ‖z'‖ := by
    have h7 := mul_right_cancel₀ Complex.I_ne_zero h5
    have h8 := mul_left_cancel₀ h.scale_pos.ne' (Complex.ofReal_injective h7)
    linarith
  have h7 : z' / ‖z'‖ = z / ‖z‖ :=
    mul_left_cancel₀ (by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
      exact_mod_cast hr0.ne') h3
  have h8 : (‖z'‖ : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ‖z'‖ := lt_of_le_of_lt (by norm_num) hz1'
    exact_mod_cast this.ne'
  rw [h6] at h7
  exact ((div_left_inj' h8).1 h7).symm

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The points where the orbits of the annulus come in depend smoothly on its points. -/
theorem IsCutScale.contMDiffAt_inPoint (h : f.IsCutScale k s δ) (hp : p ∈ C) (hz : 1 / 2 < ‖z‖)
    (hz' : ‖z‖ < 3) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun z : ℂ => f.inPoint p (z / ‖z‖) ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I)) z := by
  obtain ⟨hu, hw, -⟩ := h.norm_annulus hz hz'
  have hr := half_lt_self f.size_pos
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz0
  have h1 := PlanarDomain.contDiffAt_div_norm hz0
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => conj ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (contDiffAt_const.mul (contDiffAt_const.sub hn))).mul contDiffAt_const)
  exact ContMDiffAt.comp (g := fun z : ℂ × ℂ => saddlePoint (f.chart p) z.1 z.2) z
    (contMDiffAt_saddlePoint (f.chart_mem p hp) (f.mem_target p hp _ _
      ((h.norm_div_lt hu hw).trans hr) ((norm_half_size_mul f hu).trans_lt hr)))
    (((h2.mul h1).div_const _).prodMk (contDiffAt_const.mul h1)).contMDiffAt

/-- **The annulus is smooth.** -/
theorem contMDiffOn_cutAnnulus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (f.cutAnnulus ι k p)
      {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨hu, hw, hre⟩ := h.norm_annulus hz hz'
  refine (contMDiffAt_page hρ hF hι (h.contMDiffAt_inPoint hp hz hz') ?_
    (h.apply_inPoint_ne_zero hF hp hu hw) h.time_nonpos
    (h.norm_lt_depth p hp _ _ hu hw hre)).contMDiffWithinAt
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hz')] with w hw1 hw2
  obtain ⟨hu, hw, -⟩ := h.norm_annulus hw1 hw2
  exact (h.level_inPoint_lt hp hu hw).le

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The coordinate in the annulus is a smooth function off the axis. -/
theorem contMDiffAt_blockCoord (f : LefschetzFlow ρ c F C) (k : ℝ) (hp : p ∈ C) {x : V}
    (hx : x ∈ (f.chart p).source) (hy : (saddleCoord (f.chart p) x).2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (f.blockCoord k p) x := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2 / ‖q.2‖) (saddleCoord (f.chart p) x) :=
    (PlanarDomain.contDiffAt_div_norm hy).comp _ contDiffAt_snd
  have h2 : ContDiff ℝ ∞ (fun q : ℂ × ℂ => (conj q.1 * q.2).im) :=
    Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd)
  exact ContMDiffAt.comp (g := fun q : ℂ × ℂ => ((3 / 2 - (conj q.1 * q.2).im / k : ℝ) : ℂ) *
    (q.2 / ‖q.2‖)) x ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_const.sub (h2.contDiffAt.div_const k))).mul h1).contMDiffAt
    (contMDiffAt_saddleCoord (f.chart_mem p hp) hx)

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- An orbit leaves the domain after it has been there. -/
theorem _root_.FurtherProofs.ContactClass.IsRadialFlow.nonneg_of_apply_eq {Θ : ℝ → V → V}
    {C : Set V} (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {x : V} {t : ℝ} (hx : ρ x ≤ c)
    (ht : ρ (Θ t x) = c) (hFt : F (Θ t x) ≠ 0) : 0 ≤ t := by
  by_contra! ht0
  obtain ⟨r, hr, hr'⟩ := (((h.eventually_sign ht hFt).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)).and (Ioc_mem_nhdsGT ht0)).exists
  rw [sign_pos (sub_pos.2 hr'.1), sign_eq_one_iff, sub_pos] at hr
  exact hr.not_ge (h.apply_le hρ hx hr'.2)

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The points near a point of a bidisc lie in the bidisc. -/
theorem eventually_norm_saddleCoord_lt (f : LefschetzFlow ρ c F C) (hp : p ∈ C) {x y : ℂ}
    (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) :
    ∀ᶠ q in 𝓝 (saddlePoint (f.chart p) x y), q ∈ (f.chart p).source ∧
      ‖(saddleCoord (f.chart p) q).1‖ < f.size ∧ ‖(saddleCoord (f.chart p) q).2‖ < f.size := by
  have ht := f.mem_target p hp x y hx hy
  have hs := saddlePoint_mem_source ht
  have hc := (contMDiffAt_saddleCoord (f.chart_mem p hp) hs).continuousAt
  rw [ContinuousAt, saddleCoord_saddlePoint ht] at hc
  exact (eventually_mem_set.2 ((f.chart p).open_source.mem_nhds hs)).and
    ((hc.fst_nhds.norm.eventually (gt_mem_nhds hx)).and
      (hc.snd_nhds.norm.eventually (gt_mem_nhds hy)))

/-- Near a point of the annulus the boundary is carried back to the critical point. -/
theorem exists_carry_back (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (hz : 1 / 2 < ‖z‖) (hz' : ‖z‖ < 3) :
    ∃ Φ : V → V, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Φ (ι (f.cutAnnulus ι k p z)) ∧
      0 < jacobian Φ (ι (f.cutAnnulus ι k p z)) ∧
      (∀ t ≤ 0, Φ (f t (ι (f.cutAnnulus ι k p z))) =
        f t (f.inPoint p (z / ‖z‖) ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I))) ∧
      (∀ᶠ w in 𝓝 z, ∃ t, Φ (ι (f.cutAnnulus ι k p w)) =
        f t (f.inPoint p (w / ‖w‖) ((k * (3 / 2 - ‖w‖) : ℝ) * Complex.I))) ∧
      ∀ᶠ y in 𝓝 (f.cutAnnulus ι k p z), ∃ a : ℝ, 0 < a ∧ F (Φ (ι y)) = -(a * F p * F (ι y)) := by
  have hρc := hρ.1.continuous
  set X : ℂ → V := fun z => f.inPoint p (z / ‖z‖) ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I) with hX
  set l : ℂ := -(‖F p‖ / F p) with hl
  have hFp := Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)
  have hln : ‖l‖ = 1 := norm_neg_div hFp
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (hln ▸ one_ne_zero)
  -- the turn to the page is the same for all points of the annulus
  have hturn : ∀ {w : ℂ}, 1 / 2 < ‖w‖ → ‖w‖ < 3 → -((‖F (X w)‖ : ℂ) / F (X w)) = l := by
    intro w hw hw'
    obtain ⟨hu, hv, -⟩ := h.norm_annulus hw hw'
    obtain ⟨a, ha, h1⟩ := h.exists_apply_inPoint hp hu hv
    have h2 : F (X w) = a * F p := h1.trans (by simp)
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hl, Complex.ofReal_mul,
      mul_div_mul_left _ _ ha']
  have hexit : ∀ {w : ℂ}, 1 / 2 < ‖w‖ → ‖w‖ < 3 → ∃ t, 0 ≤ t ∧
      f t (f.turn l (f s (X w))) = ι (f.cutAnnulus ι k p w) := by
    intro w hw hw'
    obtain ⟨hu, hv, hre⟩ := h.norm_annulus hw hw'
    have hlt := h.norm_lt_depth p hp _ _ hu hv hre
    have hle := (h.level_inPoint_lt hp hu hv).le
    obtain ⟨t, h1, -, h2⟩ := exists_apply_eq_page hρ hF hι hle
      (h.apply_inPoint_ne_zero hF hp hu hv) h.time_nonpos hlt
    rw [hturn hw hw'] at h1
    exact ⟨t, f.isRadialFlow.nonneg_of_apply_eq hρc (level_turn (f.isRadialFlow.apply_le hρc hle
      h.time_nonpos) hlt hln.le) (by rw [h1, hι.apply_eq]) (by rwa [h1]), h1⟩
  obtain ⟨t₀, ht₀, e₀⟩ := hexit hz hz'
  -- the map back to the critical point
  set Φ : V → V := fun y => f (1 - s) (f.turn l⁻¹ (f (-t₀ - 1) y)) with hΦ
  have hΦX : ∀ {w : ℂ}, 1 / 2 < ‖w‖ → ‖w‖ < 3 → ∀ t, 0 ≤ t →
      f t (f.turn l (f s (X w))) = ι (f.cutAnnulus ι k p w) →
        ‖F (f (-t₀ - 1) (ι (f.cutAnnulus ι k p w)))‖ < f.depth →
          Φ (ι (f.cutAnnulus ι k p w)) = f (t - t₀) (X w) := by
    intro w hw hw' t ht e hlt
    obtain ⟨hu, hv, hre⟩ := h.norm_annulus hw hw'
    have h1 := h.norm_lt_depth p hp _ _ hu hv hre
    have h2 := f.isRadialFlow.apply_le hρc (h.level_inPoint_lt hp hu hv).le h.time_nonpos
    have h3 : f (-t) (ι (f.cutAnnulus ι k p w)) = f.turn l (f s (X w)) := by
      rw [← e, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]
    have h4 := turn_apply_eq (l := l⁻¹) hρc (hι.apply_eq (f.cutAnnulus ι k p w)).le
      (neg_nonpos.2 ht) (show -t₀ - 1 ≤ 0 from sub_nonpos.2 (neg_le.2 (le_trans (by norm_num) ht₀)))
          (by
        rw [h3]
        exact norm_turn_lt h2 h1 hln.le) hlt (by rw [norm_inv, hln, inv_one])
    rw [hΦ]
    dsimp only
    rw [h4, h3, turn_turn h2 h1 hln.le, inv_mul_cancel₀ hl0, turn_one h2 h1,
      ← f.isRadialFlow.map_add, ← f.isRadialFlow.map_add]
    congr 1
    ring
  obtain ⟨hu, hv, hre⟩ := h.norm_annulus hz hz'
  have ht1 : -t₀ - 1 ≤ 0 := by linarith
  have hlt₀ : ‖F (f (-t₀ - 1) (ι (f.cutAnnulus ι k p z)))‖ < f.depth := by
    have h1 := h.norm_lt_depth p hp _ _ hu hv hre
    have h2 := f.isRadialFlow.apply_le hρc (h.level_inPoint_lt hp hu hv).le h.time_nonpos
    rw [← e₀, ← f.isRadialFlow.map_add, show -t₀ - 1 + t₀ = -1 by ring]
    exact (f.isRadialFlow.norm_apply_le hρc (level_turn h2 h1 hln.le) (by norm_num)).trans_lt
      (norm_turn_lt h2 h1 hln.le)
  have hΦ₀ : Φ (ι (f.cutAnnulus ι k p z)) = X z := by
    rw [hΦX hz hz' t₀ ht₀ e₀ hlt₀, sub_self, f.isRadialFlow.map_zero]
  have hc₀ := (hι.apply_eq (f.cutAnnulus ι k p z)).le
  have hfs : ∀ t : ℝ, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (f t) := fun t =>
    f.isRadialFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hls : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (f.turn l⁻¹)
      (f (-t₀ - 1) (ι (f.cutAnnulus ι k p z))) :=
    contMDiffAt_turn hF.contMDiff contMDiffAt_id contMDiffAt_const
  have hlis : ‖l⁻¹‖ = 1 := by rw [norm_inv, hln, inv_one]
  have hΦs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Φ (ι (f.cutAnnulus ι k p z)) :=
    (hfs _).contMDiffAt.comp _ (hls.comp _ (hfs _).contMDiffAt)
  refine ⟨Φ, hΦs, ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := fun t x => (hfs t).mdifferentiableAt (x := x) (by simp)
    rw [show Φ = f (1 - s) ∘ f.turn l⁻¹ ∘ f (-t₀ - 1) from rfl, jacobian_comp _ (h1 _ _)
      ((hls.mdifferentiableAt (by simp)).comp _ (h1 _ _)), jacobian_comp _
      (hls.mdifferentiableAt (by simp)) (h1 _ _)]
    exact mul_pos (f.isRadialFlow.jacobian_pos _ _) (mul_pos (jacobian_turn_pos hF.contMDiff
      (f.mem_domain _ (f.isRadialFlow.apply_le hρc hc₀ ht1) hlt₀) hlis)
        (f.isRadialFlow.jacobian_pos _ _))
  · have h1 := f.isRadialFlow.apply_le hρc hc₀ ht1
    change Φ _ = f t (X z)
    rw [← hΦ₀, hΦ]
    dsimp only
    rw [← f.isRadialFlow.map_add, add_comm, f.isRadialFlow.map_add, ← apply_turn_eq h1 hlt₀ hlis.le
      ht, ← f.isRadialFlow.map_add, ← f.isRadialFlow.map_add, add_comm]
  · have hA : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (f.cutAnnulus ι k p) z :=
      (contMDiffOn_cutAnnulus hρ hF hι h hp).contMDiffAt
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz, hz'⟩)
    have h3 : ContinuousAt (fun w => ‖F (f (-t₀ - 1) (ι (f.cutAnnulus ι k p w)))‖) z :=
      (ContinuousAt.comp (g := fun y => F (f (-t₀ - 1) (ι y)))
        (hF.contMDiff.continuous.comp ((hfs _).continuous.comp
          hι.contMDiff.continuous)).continuousAt hA.continuousAt).norm
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hz'), h3.eventually (gt_mem_nhds hlt₀)]
      with w hw hw' hwlt
    obtain ⟨t, ht, e⟩ := hexit hw hw'
    exact ⟨_, hΦX hw hw' t ht e hwlt⟩
  · have h3 : Continuous fun y => ‖F (f (-t₀ - 1) (ι y))‖ :=
      (hF.contMDiff.continuous.comp ((hfs _).continuous.comp hι.contMDiff.continuous)).norm
    have h4 : ContinuousAt (fun y => ρ (Φ (ι y))) (f.cutAnnulus ι k p z) :=
      hρc.continuousAt.comp (hΦs.continuousAt.comp hι.contMDiff.continuous.continuousAt)
    filter_upwards [h3.continuousAt.eventually (gt_mem_nhds hlt₀), h4.eventually (gt_mem_nhds
      (show ρ (Φ (ι (f.cutAnnulus ι k p z))) < c from hΦ₀ ▸ h.level_inPoint_lt hp hu hv))]
      with y hy hyc
    have h5 := f.isRadialFlow.apply_le hρc (hι.apply_eq y).le ht1
    obtain ⟨a, ha, h6, -⟩ := f.isRadialFlow.exists_mul hρc (hι.apply_eq y).le ht1
    obtain ⟨b, hb, h7, -⟩ := f.isRadialFlow.exists_mul hρc hyc.le
      (show -(1 - s) ≤ 0 from neg_nonpos.2 (sub_nonneg.2 (h.time_nonpos.trans zero_le_one)))
    have h8 : f (-(1 - s)) (Φ (ι y)) = f.turn l⁻¹ (f (-t₀ - 1) (ι y)) := by
      rw [hΦ, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]
    have ha0 := zero_lt_one.trans_le ha
    have hb0 := zero_lt_one.trans_le hb
    have hn := norm_pos_iff.2 hFp
    refine ⟨b / (a * ‖F p‖), by positivity, ?_⟩
    rw [h7, h8, apply_turn h5 hy hlis.le, h6, hl]
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have hn' : (‖F p‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp

/-- **The annulus is immersed.** -/
theorem injective_mfderiv_cutAnnulus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (hz : 1 / 2 < ‖z‖) (hz' : ‖z‖ < 3) :
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f.cutAnnulus ι k p) z) := by
  obtain ⟨Φ, hΦ, -, hΦf, hΦA, -⟩ := exists_carry_back hρ hF hι h hp hz hz'
  obtain ⟨hu, hv, -⟩ := h.norm_annulus hz hz'
  have hr := half_lt_self f.size_pos
  have hx := (h.norm_div_lt hu hv).trans hr
  have hy := (norm_half_size_mul f hu).trans_lt hr
  have ht := f.mem_target p hp _ _ hx hy
  have hΦ0 := hΦf 0 le_rfl
  rw [f.isRadialFlow.map_zero, f.isRadialFlow.map_zero, inPoint] at hΦ0
  -- the coordinate of the point to which a point of the boundary is carried back
  have hA : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (f.cutAnnulus ι k p) z :=
    (contMDiffOn_cutAnnulus hρ hF hι h hp).contMDiffAt
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz, hz'⟩)
  have hW : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => Φ (ι y)) (f.cutAnnulus ι k p z) :=
    ContMDiffAt.comp (g := Φ) _ hΦ hι.contMDiff.contMDiffAt
  have hG : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => f.blockCoord k p (Φ (ι y)))
      (f.cutAnnulus ι k p z) := by
    refine ContMDiffAt.comp (g := f.blockCoord k p) _ ?_ hW
    rw [hΦ0]
    refine contMDiffAt_blockCoord f k hp (saddlePoint_mem_source ht) (norm_pos_iff.1 ?_)
    rw [saddleCoord_saddlePoint ht, norm_half_size_mul f hu]
    exact half_pos f.size_pos
  have hev : ∀ᶠ w in 𝓝 z, f.blockCoord k p (Φ (ι (f.cutAnnulus ι k p w))) = w := by
    have h2 := ContinuousAt.comp (g := fun y => Φ (ι y)) hW.continuousAt hA.continuousAt
    rw [ContinuousAt, comp_apply, hΦ0, comp_def] at h2
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hz'), hΦA,
      h2.eventually (f.eventually_norm_saddleCoord_lt hp hx hy)]
      with w hw hw' ⟨t, h4⟩ ⟨hws, hw1, hw2⟩
    obtain ⟨hu, hv, -⟩ := h.norm_annulus hw hw'
    rw [← saddlePoint_saddleCoord hws] at h4
    obtain ⟨h5, h6⟩ := f.eq_of_apply_saddlePoint_eq hρ.1.continuous hF hp
      ((h.norm_div_lt hu hv).trans hr) ((norm_half_size_mul f hu).trans_lt hr) hw1 hw2 h4.symm
    have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast ((by norm_num : (0 : ℝ) < 1 / 2).trans hw).ne'
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast h.scale_pos.ne'
    rw [blockCoord_eq f k hu h5 h6]
    simp
    field_simp
    ring
  -- it is a left inverse of the annulus
  have hid := (hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hA.mdifferentiableAt (by simp)).hasMFDerivAt
  have hid' := hasMFDerivAt_unique (hid.congr_of_eventuallyEq (hev.mono fun w hw => hw.symm))
    (hasMFDerivAt_id z)
  exact LeftInverse.injective (g := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => f.blockCoord k p (Φ (ι y)))
    (f.cutAnnulus ι k p z)) (DFunLike.congr_fun hid')

end FurtherProofs.ContactClass.LefschetzFlow

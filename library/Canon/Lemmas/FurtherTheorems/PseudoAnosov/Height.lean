/-
Heights on a flat cover and the vertical distance they define.
-/
import Canon.Lemmas.Surface.FlatCover.Segments
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# Heights and the vertical distance

A height is a continuous function on a flat cover which changes at most as fast as the imaginary
part of the natural coordinates.  The largest difference of heights of two points is their
vertical distance: it is a pseudometric, no longer than any path when only the vertical part is
measured, and it is multiplied by `c⁻¹` under a map which stretches the structure by `c`.

* `FurtherTheorems.PseudoAnosov.IsHeight`, `vdist`: the notions.
* `FurtherTheorems.PseudoAnosov.vdist_le_of_isNatural`: the bound in natural coordinates.
* `FurtherTheorems.PseudoAnosov.eventually_vdist_le`: small distances near a point.
* `FurtherTheorems.PseudoAnosov.vdist_smul`, `vdist_stretch_le`: the behaviour under maps.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

/-- A function on an interval which changes near each point at most at the rate `C` changes on
the interval at most at the rate `C`. -/
theorem abs_sub_le_of_eventually {φ : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, |φ s - φ t| ≤ C * |s - t|) :
    |φ b - φ a| ≤ C * (b - a) := by
  have hcont : ContinuousOn φ (Icc a b) := fun t ht => by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) (h t ht) ?_
    have : Tendsto (fun s => C * |s - t|) (𝓝 t) (𝓝 (C * |t - t|)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).abs).tendsto t
    simpa using this.mono_left nhdsWithin_le_nhds
  have hcl : IsClosed ({t | |φ t - φ a| ≤ C * (t - a)} ∩ Icc a b) := by
    have : ContinuousOn (fun t => C * (t - a) - |φ t - φ a|) (Icc a b) :=
      (by fun_prop : Continuous fun t : ℝ => C * (t - a)).continuousOn.sub
        (hcont.sub continuousOn_const).abs
    have h2 := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    rw [inter_comm] at h2
    convert h2 using 2
    ext t
    simp
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin (by simp) ?_ (right_mem_Icc.2 hab)
  rintro t ⟨ht, htab⟩
  have h1 := h t ⟨htab.1, htab.2.le⟩
  have h2 : ∀ᶠ s in 𝓝[>] t, |φ s - φ t| ≤ C * |s - t| := by
    refine h1.filter_mono (nhdsWithin_le_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsGT htab.2] with s hs
    exact ⟨htab.1.trans hs.1.le, hs.2.le⟩
  filter_upwards [h2, self_mem_nhdsWithin] with s hs hts
  rw [abs_of_pos (show 0 < s - t from sub_pos.2 hts)] at hs
  have h3 := abs_sub_le (φ s) (φ t) (φ a)
  simp only [mem_ofPred_eq] at ht ⊢
  linarith

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- A continuous function which near each regular point changes at most as much as the imaginary
part of the natural coordinates. -/
structure IsHeight (D : FlatCover G X) (u : X → ℝ) : Prop where
  continuous : Continuous u
  eventually_le : ∀ e ∈ D.charts, ∀ x ∈ e.source,
    ∀ᶠ y in 𝓝 x, |u y - u x| ≤ |(e y).im - (e x).im|

variable {D : FlatCover G X} {u : X → ℝ} {f : ℂ → X} {U : Set ℂ}

/-- In natural coordinates on a convex set a height changes at most as much as the imaginary
part. -/
theorem IsHeight.abs_sub_le (hu : IsHeight D u) (hf : IsNatural D.charts f U) (hU : Convex ℝ U)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : |u (f w) - u (f z)| ≤ |w.im - z.im| := by
  set p : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U := fun t ht => by
    have := hU.add_smul_sub_mem hz hw ht
    rwa [real_smul] at this
  have hpc : Continuous p := by fun_prop
  have h := abs_sub_le_of_eventually (φ := fun t => u (f (p t))) (C := |w.im - z.im|)
    zero_le_one fun t ht => ?_
  · simpa [p] using h
  obtain ⟨e, he, σ, c, hs, hev⟩ := hf (p t) (hp t ht)
  have hpt : Tendsto p (𝓝[Icc 0 1] t) (𝓝[U] (p t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hpc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun s hs => hp s hs)
  have h1 := ((hf.continuousWithinAt (hp t ht)).tendsto.comp hpt).eventually
    (hu.eventually_le e he _ hs)
  have h0 := (hev.self_of_nhdsWithin (hp t ht)).2
  filter_upwards [hpt.eventually hev, h1] with s hs1 hs2
  refine hs2.trans_eq ?_
  simp only [Function.comp_apply]
  rw [hs1.2, h0, ← sub_im, ← abs_mul]
  have h3 : ((σ : ℤ) : ℂ) * p s + c - (((σ : ℤ) : ℂ) * p t + c) =
      ((σ : ℤ) : ℂ) * (((s - t : ℝ) : ℂ) * (w - z)) := by
    simp only [p]; push_cast; ring
  rw [h3]
  have h4 : (((s - t : ℝ) : ℂ) * (w - z)).im = (w.im - z.im) * (s - t) := by
    rw [im_ofReal_mul, sub_im, mul_comm]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [← h4]

/-- The zero function is a height. -/
theorem isHeight_zero : IsHeight D 0 :=
  ⟨continuous_zero, fun e _ x _ => Eventually.of_forall fun y => by simp⟩

/-- A continuous function which changes at most as much as the imaginary part along natural maps
of open sets is a height. -/
theorem IsHeight.of_isNatural (hu : Continuous u) (h : ∀ (f : ℂ → X) (U : Set ℂ), IsOpen U →
    IsNatural D.charts f U → ∀ z ∈ U, ∀ᶠ w in 𝓝 z, |u (f w) - u (f z)| ≤ |w.im - z.im|) :
    IsHeight D u := by
  refine ⟨hu, fun e he x hx => ?_⟩
  have h1 := (e.continuousAt hx).tendsto.eventually
    (h e.symm e.target e.open_target (D.isNatural_symm he) (e x) (e.map_source hx))
  filter_upwards [h1, e.open_source.mem_nhds hx] with y hy hys
  rwa [e.left_inv hys, e.left_inv hx] at hy

/-- Near each point all heights change little together. -/
theorem eventually_forall_isHeight (D : FlatCover G X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ u, IsHeight D u → |u y - u x| ≤ ε := by
  by_cases hx : ∀ q, D.point q ≠ some x
  · obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxe)
    have h1 : ∀ᶠ y in 𝓝 x, e y ∈ Metric.ball (e x) (min r ε) :=
      (e.continuousAt hxe).tendsto.eventually (Metric.ball_mem_nhds _ (lt_min hr hε))
    filter_upwards [h1, e.open_source.mem_nhds hxe] with y hy hys u hu
    have hy' := Metric.mem_ball.1 hy
    have := hu.abs_sub_le ((D.isNatural_symm he).mono hball) (convex_ball _ _)
      (Metric.mem_ball_self hr) (Metric.ball_subset_ball (min_le_left _ _) hy)
    rw [e.left_inv hys, e.left_inv hxe, ← sub_im] at this
    exact this.trans ((abs_im_le_norm _).trans (by
      rw [← dist_eq_norm]; exact (hy'.trans_le (min_le_right _ _)).le))
  · push Not at hx
    obtain ⟨q, hq⟩ := hx
    set s := min (D.radius / 2) ε with hs
    have hs0 : 0 < s := lt_min (half_pos D.radius_pos) hε
    have hsr : s < D.radius := (min_le_left _ _).trans_lt (half_lt_self D.radius_pos)
    filter_upwards [D.mem_nhds_point q x hq s ⟨hs0, hsr⟩] with y hy u hu
    rcases hy with rfl | hy
    · simpa using hε.le
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hy
    have hzr : z ∈ quarterDisc D.radius := quarterDisc_mono hsr.le hz
    have hzn : ‖z‖ ≤ ε := hz.2.2.2.le.trans (min_le_right _ _)
    -- along the ray to the centre the height changes by at most the distance
    have hmem : ∀ r ∈ Ioc (0 : ℝ) 1, (r : ℂ) * z ∈ quarterDisc D.radius := fun r hr =>
      ⟨by rw [re_ofReal_mul]; exact mul_nonneg hr.1.le hz.1,
        by rw [im_ofReal_mul]; exact mul_nonneg hr.1.le hz.2.1,
        mul_ne_zero (ofReal_ne_zero.2 hr.1.ne') hz.2.2.1, by
          rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt hzr.2.2.2⟩
    have hI : ∀ w : ℂ, I ^ k * w / I ^ k = w := fun w =>
      mul_div_cancel_left₀ _ (zpow_ne_zero _ I_ne_zero)
    have h1 : ∀ r ∈ Ioc (0 : ℝ) 1,
        |u (D.quarter q k z) - u (D.quarter q k ((r : ℂ) * z))| ≤ ε := fun r hr => by
      have h2 := hu.abs_sub_le (D.quarter_natural q k) (((convex_quarterDisc D.radius).linear_image
        (LinearMap.mulLeft ℝ (I ^ k : ℂ)))) (mem_image_of_mem _ (hmem r hr))
        (mem_image_of_mem _ hzr)
      simp only [hI] at h2
      refine h2.trans ?_
      rw [← sub_im, ← mul_sub]
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_zpow, norm_I, one_zpow, one_mul]
      calc ‖z - r * z‖ = ‖((1 - r : ℝ) : ℂ) * z‖ := by push_cast; ring_nf
        _ = (1 - r) * ‖z‖ := by
            rw [norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
        _ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])
        _ ≤ ε := hzn
    have h3 : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[>] 0) (𝓝[quarterDisc D.radius] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * z)) :=
          (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * z).tendsto 0
        rw [ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using hmem r hr
    have h4 : Tendsto (fun r : ℝ => |u (D.quarter q k z) - u (D.quarter q k ((r : ℂ) * z))|)
        (𝓝[>] 0) (𝓝 |u (D.quarter q k z) - u x|) :=
      (tendsto_const_nhds.sub ((hu.continuous.tendsto x).comp
        ((D.tendsto_point q x hq k).comp h3))).abs
    exact le_of_tendsto h4 (by filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using h1 r hr)

/-- The largest difference of the heights of two points. -/
noncomputable def vdist (D : FlatCover G X) (x y : X) : ℝ :=
  ⨆ u : {u : X → ℝ // IsHeight D u}, |u.1 x - u.1 y|

/-- A common bound for the differences of heights bounds the vertical distance. -/
theorem vdist_le {x y : X} {r : ℝ} (h : ∀ u, IsHeight D u → |u x - u y| ≤ r) :
    vdist D x y ≤ r :=
  have : Nonempty {u : X → ℝ // IsHeight D u} := ⟨⟨0, isHeight_zero⟩⟩
  ciSup_le fun u => h u.1 u.2

/-- The vertical distance is symmetric. -/
theorem vdist_comm (D : FlatCover G X) (x y : X) : vdist D x y = vdist D y x := by
  simp only [vdist, abs_sub_comm]

/-- The vertical distance of a point from itself is zero. -/
@[simp]
theorem vdist_self (D : FlatCover G X) (x : X) : vdist D x x = 0 := by
  simp [vdist]

/-- The vertical distance is not negative. -/
theorem vdist_nonneg (D : FlatCover G X) (x y : X) : 0 ≤ vdist D x y :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- In natural coordinates on a convex set the vertical distance is at most the difference of the
imaginary parts. -/
theorem vdist_le_of_isNatural (hf : IsNatural D.charts f U) (hU : Convex ℝ U) {z w : ℂ}
    (hz : z ∈ U) (hw : w ∈ U) : vdist D (f z) (f w) ≤ |z.im - w.im| :=
  vdist_le fun _ hu => hu.abs_sub_le hf hU hw hz

/-- Near a point the vertical distance from it is small. -/
theorem eventually_vdist_le (D : FlatCover G X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, vdist D y x ≤ ε :=
  (eventually_forall_isHeight D x hε).mono fun _ h => vdist_le h

variable [PreconnectedSpace X]

/-- The heights of two points differ by a bounded amount. -/
theorem exists_forall_isHeight_le (D : FlatCover G X) (x y : X) :
    ∃ C, ∀ u, IsHeight D u → |u x - u y| ≤ C := by
  refine PreconnectedSpace.induction₂' (fun x y => ∃ C, ∀ u, IsHeight D u → |u x - u y| ≤ C)
    (fun x => ?_) ⟨?_⟩ x y
  · filter_upwards [eventually_forall_isHeight D x one_pos] with y hy
    exact ⟨⟨1, fun u hu => abs_sub_comm (u y) (u x) ▸ hy u hu⟩, 1, hy⟩
  · rintro x y z ⟨C, hC⟩ ⟨C', hC'⟩
    exact ⟨C + C', fun u hu => (abs_sub_le _ (u y) _).trans (add_le_add (hC u hu) (hC' u hu))⟩

/-- The vertical distance bounds the difference of every height. -/
theorem IsHeight.abs_sub_le_vdist (hu : IsHeight D u) (x y : X) : |u x - u y| ≤ vdist D x y := by
  obtain ⟨C, hC⟩ := exists_forall_isHeight_le D x y
  exact le_ciSup (f := fun v : {v : X → ℝ // IsHeight D v} => |v.1 x - v.1 y|)
    ⟨C, by rintro _ ⟨v, rfl⟩; exact hC v.1 v.2⟩ ⟨u, hu⟩

/-- The triangle inequality. -/
theorem vdist_triangle (D : FlatCover G X) (x y z : X) :
    vdist D x z ≤ vdist D x y + vdist D y z :=
  vdist_le fun u hu => (abs_sub_le _ (u y) _).trans
    (add_le_add (hu.abs_sub_le_vdist x y) (hu.abs_sub_le_vdist y z))

/-- The vertical distances from two points differ by at most their distance. -/
theorem abs_vdist_sub_le (D : FlatCover G X) (x y z : X) :
    |vdist D x y - vdist D x z| ≤ vdist D y z := by
  rw [abs_le]
  have h1 := vdist_triangle D x y z
  have h2 := vdist_triangle D x z y
  rw [vdist_comm D z y] at h2
  constructor <;> linarith

/-- The vertical distance is continuous. -/
theorem continuous_vdist (D : FlatCover G X) : Continuous fun p : X × X => vdist D p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨x, y⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  rw [nhds_prod_eq]
  filter_upwards [(eventually_vdist_le D x (ε := ε / 3) (by positivity)).prod_mk
    (eventually_vdist_le D y (ε := ε / 3) (by positivity))] with p hp
  have h1 := vdist_triangle D p.1 x p.2
  have h2 := vdist_triangle D x y p.2
  have h3 := vdist_triangle D x p.1 y
  have h4 := vdist_triangle D p.1 p.2 y
  rw [vdist_comm D y p.2] at h2
  rw [vdist_comm D x p.1] at h3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hp.1, hp.2]

/-- The vertical distance from a point is a height. -/
theorem isHeight_vdist (D : FlatCover G X) (x : X) : IsHeight D fun y => vdist D x y := by
  refine .of_isNatural ((continuous_vdist D).comp (continuous_const.prodMk continuous_id))
    fun f U hU hf z hz => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact (abs_vdist_sub_le D x _ _).trans (vdist_le_of_isNatural (hf.mono hball) (convex_ball _ _)
    hw (Metric.mem_ball_self hr))

/-- Deck transformations keep the vertical distance. -/
theorem vdist_smul [ContinuousConstSMul G X] (D : FlatCover G X) (γ : G) (x y : X) :
    vdist D (γ • x) (γ • y) = vdist D x y := by
  have key : ∀ (γ : G) (x y : X), vdist D (γ • x) (γ • y) ≤ vdist D x y := fun γ x y =>
    vdist_le fun u hu => by
      refine IsHeight.abs_sub_le_vdist (u := fun z => u (γ • z)) (.of_isNatural
        (hu.continuous.comp (continuous_const_smul γ)) fun f U hU hf z hz => ?_) x y
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
      filter_upwards [Metric.ball_mem_nhds z hr] with w hw
      exact hu.abs_sub_le ((D.natural_smul hf γ).mono hball) (convex_ball _ _)
        (Metric.mem_ball_self hr) hw
  refine (key γ x y).antisymm ?_
  simpa using key γ⁻¹ (γ • x) (γ • y)

/-- A map which stretches the structure by `c` multiplies the vertical distance by at most
`c⁻¹`. -/
theorem vdist_stretch_le {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hc : 0 < c) (h : D.IsStretch Φ θ c)
    (x y : X) : vdist D (Φ x) (Φ y) ≤ c⁻¹ * vdist D x y := by
  refine vdist_le fun u hu => ?_
  have hmul : ∀ a b : ℝ, |c * a - c * b| = c * |a - b| := fun a b => by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm, ← hmul]
  refine IsHeight.abs_sub_le_vdist (u := fun z => c * u (Φ z)) (.of_isNatural
    (continuous_const.mul (hu.continuous.comp Φ.continuous)) fun f U hU hf z hz => ?_) x y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  have h1 := h.2 f _ (hf.mono hball)
  set L : ℂ → ℂ := fun z => ⟨c * z.re, z.im / c⟩
  have hL : Convex ℝ (L '' Metric.ball z r) := by
    have : L = ⇑({ toFun := L
                   map_add' := fun a b => by
                    apply Complex.ext <;> simp [L] <;> ring
                   map_smul' := fun a b => by
                    apply Complex.ext <;> simp [L] <;> ring } : ℂ →ₗ[ℝ] ℂ) := rfl
    rw [this]
    exact (convex_ball _ _).linear_image _
  have h2 := hu.abs_sub_le h1 hL (mem_image_of_mem L (Metric.mem_ball_self hr))
    (mem_image_of_mem L hw)
  simp only [L, mul_div_cancel_left₀ _ hc.ne', div_mul_cancel₀ _ hc.ne'] at h2
  rw [hmul]
  refine (mul_le_mul_of_nonneg_left h2 hc.le).trans_eq ?_
  rw [← sub_div, abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne']

end FurtherTheorems.PseudoAnosov

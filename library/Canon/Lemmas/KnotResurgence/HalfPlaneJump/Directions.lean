import Canon.Lemmas.KnotResurgence.HalfPlaneJump.PathSum
import Canon.Lemmas.KnotResurgence.HalfPlaneJump.SectorSum

/-!
# The sums of a family in all directions

Let the Borel transforms of a finite family have one exponential type in all sectors without
singular points.  Off the imaginary axis its Borel sums in the directions just below a given one are
the values of analytic functions of `z = 1/τ`, and on crossing a ray these change by the
automorphism of the ray.

## Main results

* `Resurgence.ExponentialFamily.exists_isDirectionSums`: the analytic functions.
-/

open Complex Filter Set
open scoped Real Topology

noncomputable section

namespace Resurgence.ExponentialFamily

open PowerSeries
open ComplementaryLemmas.StirlingStokes (hasLateralLimit_of_eventually)
open FurtherProofs.StokesIntegrality (eq_of_hasLateralLimit)

variable {J : Type*} (F : ExponentialFamily J)

/-- The weight of a singular point at `z = 1/τ`. -/
def jumpWeight (S : J → J → ℤ → ℂ) (z : ℂ) (a b : J) (k : ℤ) : ℂ :=
  S a b k * cexp (-(F.singularPoint a b k * z))

/-- Off the imaginary axis a ray has finitely many singular points. -/
theorem finite_setOf_mem_ray [Finite J] {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    {q : J × J × ℤ | F.singularPoint q.1 q.2.1 q.2.2 ∈ rays {θ}}.Finite := by
  obtain ⟨B, hB⟩ := (finite_range fun p : J × J =>
    |(F.singularPoint p.1 p.2 0).re| / |Real.cos θ|).bddAbove
  refine (F.finite_setOf_abs_im_le B).subset ?_
  rintro ⟨a, b, k⟩ ⟨x, hx, t, ht, h⟩
  rw [mem_singleton_iff.1 hx] at h
  refine le_trans ?_ (hB (mem_range_self (a, b)))
  have h1 : (F.singularPoint a b 0).re = t * Real.cos θ := by
    rw [← LogLaplace.re_circle, ← re_ofReal_mul, ← h]
    simp [singularPoint]
  have h2 : (F.singularPoint a b k).im = t * Real.sin θ := by
    rw [h, im_ofReal_mul, LogLaplace.im_circle]
  rw [le_div_iff₀ (abs_pos.2 hθ), h1, h2, abs_mul, abs_mul, abs_of_pos ht, mul_right_comm]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)

variable {F}

/-- Finitely many continuous weights have a common local bound. -/
theorem exists_bound_of_finite {H : Set ℂ}
    (hH : {q : J × J × ℤ | F.singularPoint q.1 q.2.1 q.2.2 ∈ H}.Finite) {w : ℂ → J → J → ℤ → ℂ}
    {x : ℂ} (hw : ∀ a b k, ContinuousAt (fun z => w z a b k) x) :
    ∃ m : J → J → ℤ → ℂ, (Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2) ∧
      ∀ᶠ z in 𝓝 x, ∀ a b k, F.singularPoint a b k ∈ H → ‖w z a b k‖ ≤ ‖m a b k‖ := by
  classical
  refine ⟨fun a b k => if F.singularPoint a b k ∈ H then (‖w x a b k‖ + 1 : ℝ) else 0,
    summable_of_hasFiniteSupport (hH.subset fun q hq => by_contra fun h => hq (if_neg h)), ?_⟩
  have h := hH.eventually_all.2 fun q _ =>
    (hw q.1 q.2.1 q.2.2).norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h] with z hz a b k hq
  rw [if_pos hq, norm_real, Real.norm_of_nonneg (by positivity)]
  exact (hz (a, b, k) hq).le

/-! ### Half-planes -/

/-- The Laplace integrals of one direction converge in an open set. -/
theorem isOpen_halfPlane (A x : ℝ) : IsOpen {z : ℂ | A < (Circle.exp x * z).re} :=
  isOpen_lt continuous_const (by fun_prop)

/-- The Laplace integrals of one direction converge in a convex set. -/
theorem convex_halfPlane (A x : ℝ) : Convex ℝ {z : ℂ | A < (Circle.exp x * z).re} :=
  convex_halfSpace_gt (f := fun z : ℂ => (Circle.exp x * z).re)
    ⟨fun z w => by rw [mul_add, add_re], fun c z => by
      rw [real_smul, smul_eq_mul, mul_left_comm, re_ofReal_mul]⟩ A

/-- Two holomorphic functions that agree far out on a ray agree. -/
theorem eqOn_of_eventually_ray {V : Set ℂ} (hV : IsOpen V) (hV' : Convex ℝ V) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ᶠ u : ℝ in atTop, (u : ℂ) * c ∈ V ∧ f (u * c) = g (u * c)) : EqOn f g V := by
  obtain ⟨u₀, h⟩ := eventually_atTop.1 h
  refine (hf.analyticOnNhd hV).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hV)
    hV'.isPreconnected (h (u₀ + 1) (by linarith)).1 ?_
  have h1 : Tendsto (fun u : ℝ => (u : ℂ) * c) (𝓝[≠] (u₀ + 1)) (𝓝[≠] ((u₀ + 1 : ℝ) * c)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu h => hu ?_⟩
    · exact (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    · exact ofReal_injective (mul_right_cancel₀ hc h)
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (lt_add_one u₀))] with u hu
  exact (h u hu.le).2

/-! ### Sums in the directions of a sector -/

/-- `s` gives the **Borel sums of `f` in the directions between `a` and `b`**, analytic in `z = 1/τ`
where the Laplace integrals of transforms of exponential type `A` converge. -/
def _root_.PowerSeries.IsSectorSum (f : PowerSeries ℂ) (A a b : ℝ) (s : ℂ → ℂ) : Prop :=
  ∀ x ∈ Ioo a b, ∀ z : ℂ, A < (Circle.exp x * z).re →
    AnalyticAt ℂ s z ∧ HasBorelSumAlong f z⁻¹ (x - (z⁻¹).arg) (s z)

variable {f : PowerSeries ℂ} {A a b : ℝ} {s : ℂ → ℂ}

/-- The point `τ = 1/z` of a point `z` on the ray of `θ`. -/
theorem ray_inv (u θ : ℝ) : (u * Circle.exp (-θ) : ℂ)⁻¹ = (u⁻¹ : ℝ) * Circle.exp θ := by
  rw [mul_inv, ← Circle.coe_inv, ← Circle.exp_neg, neg_neg, ofReal_inv]

/-- On the ray of `θ` directions are counted from `θ`. -/
theorem hasBorelSumAlong_ray_iff {u θ x : ℝ} (hu : 0 < u) {s : ℂ} :
    HasBorelSumAlong f (u * Circle.exp (-θ))⁻¹ (x - ((u * Circle.exp (-θ) : ℂ)⁻¹).arg) s ↔
      HasBorelSumAlong f (u * Circle.exp (-θ))⁻¹ (x - θ) s := by
  have h : Circle.exp (x - ((u * Circle.exp (-θ) : ℂ)⁻¹).arg) = Circle.exp (x - θ) := by
    rw [ray_inv, arg_real_mul _ (inv_pos.2 hu), Circle.exp_sub, Circle.exp_arg, Circle.exp_sub]
  simp only [HasBorelSumAlong, h]

/-- A point of a half-plane lies in those of the directions nearby. -/
theorem eventually_mem_halfPlane {x : ℝ} {z : ℂ} (hz : A < (Circle.exp x * z).re) :
    ∀ᶠ y in 𝓝 x, A < (Circle.exp y * z).re :=
  continuousAt_const.eventually_lt (by fun_prop) hz

/-- Sums in directions just below `x` agree with sums in the directions around `x`. -/
theorem _root_.PowerSeries.IsSectorSum.eq_of_mem {s' : ℂ → ℂ} {x d : ℝ} (h : f.IsSectorSum A a b s)
    (hx : x ∈ Ioo a b) (hd : 0 < d) (h' : f.IsSectorSum A (x - d) x s') {z : ℂ}
    (hz : A < (Circle.exp x * z).re) : s' z = s z := by
  have e : ∀ᶠ y in 𝓝[<] x, s' z = s z := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2), Ioo_mem_nhdsLT (sub_lt_self x hd),
      nhdsWithin_le_nhds (eventually_mem_halfPlane hz)] with y h1 h2 h3
    exact LogLaplace.sum_unique (h' y h2 z h3).2 (h y h1 z h3).2
  exact e.exists.choose_spec

/-- The sums of a sector are holomorphic in the half-planes of its directions and its sides. -/
theorem _root_.PowerSeries.IsSectorSum.differentiableOn {x : ℝ} (h : f.IsSectorSum A a b s)
    (hx : x ∈ Icc a b) (hab : a < b) : DifferentiableOn ℂ s {z | A < (Circle.exp x * z).re} := by
  intro z hz
  have h1 : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  obtain ⟨y, h2, h3⟩ := mem_closure_iff_nhds.1 h1 _ (eventually_mem_halfPlane hz)
  exact (h y h3 z h2).1.differentiableAt.differentiableWithinAt

/-- On the ray of a side of the sector the sums are lateral sums. -/
theorem _root_.PowerSeries.IsSectorSum.eventually_ray {θ u : ℝ} (h : f.IsSectorSum A a b s)
    (hu : 0 < u) (hA : A < u) {l : Filter ℝ} (hl : l ≤ 𝓝 0) (hab : ∀ᶠ x in l, θ + x ∈ Ioo a b) :
    ∀ᶠ x in l, HasBorelSumAlong f (u * Circle.exp (-θ))⁻¹ x (s (u * Circle.exp (-θ))) := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), A < (Circle.exp (θ + x) * (u * Circle.exp (-θ)) : ℂ).re := by
    refine continuousAt_const.eventually_lt (by fun_prop) ?_
    rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, add_zero, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, mul_one, ofReal_re]
    exact hA
  filter_upwards [hab, hl h1] with x h2 h3
  have h4 := (hasBorelSumAlong_ray_iff hu).1 (h _ h2 _ h3).2
  rwa [add_sub_cancel_left] at h4

section Family

variable {S : J → J → ℤ → ℂ} (hA0 : 0 ≤ A)
  (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
        AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))

include hA0 hF in
/-- In a sector without singular points the sums are the values of one function. -/
theorem exists_isSectorSum {a b : ℝ} (hab : a < b) (hab' : b - a ≤ π)
    (h : ∀ x ∈ Ioo a b, ∀ σ σ' k, F.singularPoint σ σ' k ∉ rays {x}) (σ : J) :
    ∃ s, (F.series σ).IsSectorSum A a b s := by
  obtain ⟨g, hg, hg'⟩ := hF σ a b hab fun x hx t ht σ' k h' => h x hx σ σ' k ⟨x, rfl, t, ht, h'⟩
  obtain ⟨s, hs⟩ := exists_sectorSum hA0 hab' hg hg'
  refine ⟨fun z => s z⁻¹, fun x hx z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_re] at hz
    exact hz.not_ge hA0
  obtain ⟨h1, h2⟩ := hs x hx z⁻¹ (by rwa [inv_inv])
  exact ⟨h1.comp (analyticAt_inv hz0), h2⟩

variable (F) in
/-- On crossing the ray of `θ` the lateral sums change by the **jump with the weights `w`** of the
singular points on this ray, at all points far out in the coordinate `z = 1/τ`. -/
def HasRayJump (w : ℂ → J → J → ℤ → ℂ) (θ : ℝ) : Prop :=
  ∀ᶠ u : ℝ in atTop, ∃ upper lower : J → ℂ,
    (∀ σ, (F.series σ).HasLateralLimit (u * Circle.exp (-θ))⁻¹ (𝓝[>] 0) (upper σ) ∧
      (F.series σ).HasLateralLimit (u * Circle.exp (-θ))⁻¹ (𝓝[<] 0) (lower σ)) ∧
    ∀ σ, HasSum (fun p : F.onRay σ θ => w (u * Circle.exp (-θ)) σ p.1.1 p.1.2 * lower p.1.1)
      (upper σ - lower σ)

/-- Stokes constants give the jumps of all rays. -/
theorem IsStokesData.hasRayJump (hS : F.IsStokesData S) (θ : ℝ) :
    F.HasRayJump (F.jumpWeight S) θ := by
  obtain ⟨r, hr, h⟩ := hS.2.2 θ
  filter_upwards [eventually_gt_atTop r⁻¹] with u hu
  have hu0 : 0 < u := (inv_pos.2 hr).trans hu
  obtain ⟨upper, lower, h1, h2⟩ := h u⁻¹ ⟨inv_pos.2 hu0, inv_lt_of_inv_lt₀ hr hu⟩
  rw [ray_inv]
  refine ⟨upper, lower, h1, fun σ => (h2 σ).congr_fun fun p => ?_⟩
  rw [jumpWeight, ← ray_inv, div_inv_eq_mul, neg_mul]

/-- The jump of a ray as a sum over paths. -/
theorem pathSum_ray {w : J → J → ℤ → ℂ} {θ : ℝ} {upper lower : J → ℂ}
    (h : ∀ σ, HasSum (fun p : F.onRay σ θ => w σ p.1.1 p.1.2 * lower p.1.1) (upper σ - lower σ)) :
    F.pathSum w (rays {θ}) lower = upper := by
  refine funext fun σ => ?_
  rw [pathSum_of_hasSum (R := F.onRay σ θ) (s := upper σ - lower σ) ?_ ?_ (h σ), add_sub_cancel]
  · rintro _ ⟨x, hx, t, ht, rfl⟩ _ ⟨x', hx', t', ht', rfl⟩
    have hθ : θ ∈ Ico θ (θ + π) := ⟨le_rfl, lt_add_of_pos_right θ Real.pi_pos⟩
    rw [mem_singleton_iff.1 hx, mem_singleton_iff.1 hx', im_mul_conj_pos_iff hθ hθ ht ht']
    exact lt_irrefl _
  · ext p
    simp [rays, onRay]

variable (F A) in
/-- `L θ σ` gives the **sums of `φ_σ` in the directions just below `θ`**, as functions of `z = 1/τ`,
for all `θ` in `D`, and on crossing the ray of `θ` these sums change by its jump with the weights
`w`. -/
def IsDirectionSums (D : Set ℝ) (w : ℂ → J → J → ℤ → ℂ) (L : ℝ → J → ℂ → ℂ) : Prop :=
  ∀ θ ∈ D, ∃ δ > 0,
    (∀ x ∈ Ioo (θ - δ) (θ + δ), x ∈ D ∧ (x ≠ θ → ∀ a b k, F.singularPoint a b k ∉ rays {x})) ∧
    (∀ σ, (F.series σ).IsSectorSum A (θ - δ) θ (L θ σ)) ∧
    ∀ x ∈ Ioo θ (θ + δ), ∀ z : ℂ, A < (Circle.exp x * z).re → A < (Circle.exp θ * z).re →
      (fun σ => L x σ z) = F.pathSum (w z) (rays {θ}) fun σ => L θ σ z

include hA0 hF in
/-- Off the imaginary axis the sums on either side of a ray are the values of analytic functions. -/
theorem exists_isSectorSum_beside [Finite J] {D : Set ℝ} {θ : ℝ} (hD : D ∈ 𝓝 θ)
    (hθ : Real.cos θ ≠ 0) : ∃ δ > 0, (∀ x ∈ Ioo (θ - δ) (θ + δ), x ∈ D ∧
        (x ≠ θ → ∀ a b k, F.singularPoint a b k ∉ rays {x})) ∧
      ∀ σ, (∃ s, (F.series σ).IsSectorSum A (θ - δ) θ s) ∧
        ∃ s, (F.series σ).IsSectorSum A θ (θ + δ) s := by
  have h1 := eventually_nhdsWithin_iff.1 (F.eventually_singularPoint_ne hθ)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hD)
  have h2 : ∀ x ∈ Ioo (θ - min δ π) (θ + min δ π), x ∈ D ∧
      (x ≠ θ → ∀ a b k, F.singularPoint a b k ∉ rays {x}) := fun x hx => by
    have hx' : x ∈ Metric.ball θ δ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hx.1, min_le_left δ π], by linarith [hx.2, min_le_left δ π]⟩
    refine ⟨(h x hx').2, fun hne a b k => ?_⟩
    rintro ⟨y, hy, t, ht, h3⟩
    rw [mem_singleton_iff.1 hy] at h3
    exact (h x hx').1 hne a b k t ht h3
  have hm : 0 < min δ π := lt_min hδ Real.pi_pos
  refine ⟨min δ π, hm, h2, fun σ => ⟨?_, ?_⟩⟩
  · exact exists_isSectorSum hA0 hF (by linarith) (by linarith [min_le_right δ π])
      (fun x hx => (h2 x ⟨hx.1, by linarith [hx.2]⟩).2 hx.2.ne) σ
  · exact exists_isSectorSum hA0 hF (by linarith) (by linarith [min_le_right δ π])
      (fun x hx => (h2 x ⟨by linarith [hx.1], hx.2⟩).2 hx.1.ne') σ

include hA0 hF in
/-- **The sums of the family in all directions** of an open set off the imaginary axis exist. -/
theorem exists_isDirectionSums [Finite J] {D : Set ℝ} (hD : IsOpen D)
    (hD' : ∀ θ ∈ D, Real.cos θ ≠ 0) {w : ℂ → J → J → ℤ → ℂ} (hw : ∀ θ ∈ D, ∀ a b k,
      DifferentiableOn ℂ (fun z => w z a b k) {z | A < (Circle.exp θ * z).re})
    (h : ∀ θ ∈ D, F.HasRayJump w θ) : ∃ L, F.IsDirectionSums A D w L := by
  choose! δ hδ hne hsec using fun θ (hθ : θ ∈ D) =>
    exists_isSectorSum_beside hA0 hF (hD.mem_nhds hθ) (hD' θ hθ)
  choose! L hL using fun θ (hθ : θ ∈ D) σ => (hsec θ hθ σ).1
  choose! U hU using fun θ (hθ : θ ∈ D) σ => (hsec θ hθ σ).2
  refine ⟨L, fun θ hθ => ⟨δ θ, hδ θ hθ, hne θ hθ, hL θ hθ, fun x hx z hz hz' => funext fun σ => ?_⟩⟩
  have hx0 := (hne θ hθ x ⟨by linarith [hx.1, hδ θ hθ], hx.2⟩).1
  rw [(hU θ hθ σ).eq_of_mem hx (hδ x hx0) (hL x hx0 σ) hz]
  have hd : θ - δ θ < θ := sub_lt_self θ (hδ θ hθ)
  have hd' : θ < θ + δ θ := lt_add_of_pos_right θ (hδ θ hθ)
  have hL' (a : J) := (hL θ hθ a).differentiableOn ⟨hd.le, le_rfl⟩ hd
  refine eqOn_of_eventually_ray (isOpen_halfPlane A θ) (convex_halfPlane A θ)
    ((hU θ hθ σ).differentiableOn ⟨le_rfl, hd'.le⟩ hd')
    (differentiableOn_pathSum (isOpen_halfPlane A θ) (hw θ hθ) hL'
      (fun x hx => exists_bound_of_finite (F.finite_setOf_mem_ray (hD' θ hθ)) fun a b k =>
        (hw θ hθ a b k).continuousOn.continuousAt ((isOpen_halfPlane A θ).mem_nhds hx)) σ)
    (Circle.coe_ne_zero (Circle.exp (-θ))) ?_ hz'
  filter_upwards [h θ hθ, eventually_gt_atTop A] with u ⟨upper, lower, h1, h2⟩ hu
  have hu0 : 0 < u := hA0.trans_lt hu
  refine ⟨?_, ?_⟩
  · rwa [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, mul_one, ofReal_re]
  · have h3 := eq_of_hasLateralLimit (h1 σ).1 (hasLateralLimit_of_eventually
      ((hU θ hθ σ).eventually_ray hu0 hu nhdsWithin_le_nhds (by
        filter_upwards [Ioo_mem_nhdsGT (hδ θ hθ)] with x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    have h4 (a : J) := eq_of_hasLateralLimit (h1 a).2 (hasLateralLimit_of_eventually
      ((hL θ hθ a).eventually_ray hu0 hu nhdsWithin_le_nhds (by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 (hδ θ hθ))] with x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    rw [← h3, ← pathSum_ray h2, ← funext h4]

/-- The weights with constants are entire functions. -/
theorem differentiable_jumpWeight (S : J → J → ℤ → ℂ) (a b : J) (k : ℤ) :
    Differentiable ℂ fun z => F.jumpWeight S z a b k :=
  (((differentiable_id.const_mul _).neg).cexp).const_mul _

include hA0 hF in
/-- **The sums of a family with Stokes constants in all directions** off the imaginary axis. -/
theorem IsStokesData.exists_isDirectionSums [Finite J] (hS : F.IsStokesData S) :
    ∃ L, F.IsDirectionSums A {θ | Real.cos θ ≠ 0} (F.jumpWeight S) L :=
  ExponentialFamily.exists_isDirectionSums hA0 hF
    (isOpen_ne_fun Real.continuous_cos continuous_const) (fun _ h => h)
    (fun _ _ a b k => (differentiable_jumpWeight S a b k).differentiableOn)
    fun θ _ => hS.hasRayJump θ

end Family

end Resurgence.ExponentialFamily

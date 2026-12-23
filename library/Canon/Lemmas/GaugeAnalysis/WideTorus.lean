/-
An atlas of the three-torus for which a curve marks no connection.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldCone
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointMetric
import Canon.Lemmas.GaugeAnalysis.TwistedTorusStabiliser
import Canon.Lemmas.GaugeAnalysis.WideChart

/-!
# The three-torus with all positive charts

Space wound round two lines one after the other maps a slab onto a neighbourhood of a torus, and
the inverse is a chart of the three-torus.  The third coordinate circle crosses the torus once.  So
with all positive charts this circle marks no connection, although it does so with the balls of
radius one half, which are some of these charts.

## Main definitions and results

* `GaugeAnalysis.WideTorus.Sheet`: the positive charts of the three-torus, by their inverses.
* `GaugeAnalysis.WideTorus.atlas`: the bifold with all of them.
* `GaugeAnalysis.WideTorus.isRestriction_atlas`: the balls of radius one half are among them.
* `GaugeAnalysis.WideTorus.isEmpty_markedConnection`: the third circle marks no connection.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Real
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible.TorusModel (Torus eq_of_proj_eq)
open Manifold.FlatTorus (proj proj_eq_proj_iff)
open GaugeAnalysis.TwistedTorus (dualCircle thirdPhase)

noncomputable section

namespace GaugeAnalysis.WideTorus

/-- A smooth map of positive determinant from an open set of space that takes the same value at two
points if and only if they lie over one point of the torus.  So its inverse is a chart of the
torus. -/
structure Sheet where
  /-- The open set. -/
  domain : Set (Coord 3)
  /-- The map. -/
  map : Coord 3 → Coord 3
  /-- The set is open. -/
  isOpen_domain : IsOpen domain
  /-- The map is smooth. -/
  contDiffOn_map : ContDiffOn ℝ ∞ map domain
  /-- Its determinant is positive. -/
  det_pos : ∀ x ∈ domain, 0 < (jacobian map x).det
  /-- It separates the points of the torus. -/
  map_eq_iff : ∀ x ∈ domain, ∀ y ∈ domain, map x = map y ↔ (proj x : Torus) = proj y

namespace Sheet

variable (c : Sheet) {x : Coord 3}

theorem differentiableAt_map (hx : x ∈ c.domain) : DifferentiableAt ℝ c.map x :=
  (c.contDiffOn_map.contDiffAt (c.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)

/-- The chart of the torus. -/
def chart (r : Coord 3) : Torus := proj (invFunOn c.map c.domain r)

theorem chart_map (hx : x ∈ c.domain) : c.chart (c.map x) = proj x :=
  (c.map_eq_iff _ (invFunOn_mem ⟨x, hx, rfl⟩) _ hx).1 (invFunOn_eq ⟨x, hx, rfl⟩)

/-- Near each value the chart is the projection after a smooth inverse of the map. -/
theorem exists_chart_eq (hx : x ∈ c.domain) : ∃ (U : Set (Coord 3)) (g : Coord 3 → Coord 3),
    IsOpen U ∧ c.map x ∈ U ∧ U ⊆ c.map '' c.domain ∧ g (c.map x) = x ∧ ContDiffOn ℝ ∞ g U ∧
      EqOn c.chart (proj ∘ g) U := by
  have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) c.map x) := by
    rw [mfderiv_eq_fderiv]
    let D : Coord 3 →ₗ[ℝ] Coord 3 := fderiv ℝ c.map x
    have hi : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => WithLp.ofLp_injective 2
      (Matrix.eq_zero_of_mulVec_eq_zero (c.det_pos x hx).ne'
        ((BifoldCone.jacobian_mulVec c.map x v).trans (congrArg WithLp.ofLp hv)))
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩
  obtain ⟨Φ, hΦx, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (by
      filter_upwards [c.isOpen_domain.mem_nhds hx] with y hy
      exact (c.contDiffOn_map.contDiffAt (c.isOpen_domain.mem_nhds hy)).contMDiffAt) hb
  have hs : ContDiffOn ℝ ∞ Φ.symm Φ.target := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun
  have hxx : Φ.symm (c.map x) = x := by
    rw [hΦ hΦx]
    exact Φ.left_inv hΦx
  have he : ∀ r ∈ Φ.target, c.map (Φ.symm r) = r := fun r hr =>
    (hΦ (Φ.map_target hr)).trans (Φ.right_inv hr)
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' c.domain, Φ.symm,
    hs.continuousOn.isOpen_inter_preimage Φ.open_target c.isOpen_domain, ⟨?_, ?_⟩,
    fun r hr => ⟨_, hr.2, he r hr.1⟩, hxx, hs.mono inter_subset_left, fun r hr => ?_⟩
  · rw [hΦ hΦx]
    exact Φ.map_source hΦx
  · rwa [mem_preimage, hxx]
  · conv_lhs => rw [← he r hr.1, c.chart_map hr.2]
    rfl

theorem contMDiffAt_chart (hx : x ∈ c.domain) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.chart (c.map x) := by
  obtain ⟨U, g, hU, hxU, -, -, hg, he⟩ := c.exists_chart_eq hx
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (he.eventuallyEq_of_mem (hU.mem_nhds hxU))
  exact (Manifold.FlatTorus.contMDiff_proj ∞ _).comp _
    (hg.contDiffAt (hU.mem_nhds hxU)).contMDiffAt

/-- The ball of radius one half about a point. -/
def ball (u : Coord 3) : Sheet where
  domain := Metric.ball u (1 / 2)
  map := id
  isOpen_domain := Metric.isOpen_ball
  contDiffOn_map := contDiffOn_id
  det_pos x _ := by
    rw [jacobian_id, Matrix.det_one]
    exact one_pos
  map_eq_iff x hx y hy := ⟨fun h => congrArg proj h, eq_of_proj_eq hx hy⟩

end Sheet

/-- The torus as a bifold with all positive charts. -/
def atlas : BifoldAtlas 3 (𝓡 3) Torus (∅ : Set Torus) where
  Index := Sheet
  axes _ := ∅
  card_axes _ := by simp
  domain c := c.map '' c.domain
  isOpen_domain c := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, g, hU, hxU, hUd, -⟩ := c.exists_chart_eq hx
    exact mem_of_superset (hU.mem_nhds hxU) hUd
  stable_domain _ _ hs _ hx := by simpa [mem_signGroup_empty.1 hs] using hx
  chart := Sheet.chart
  continuousOn_chart c := by
    rintro _ ⟨x, hx, rfl⟩
    exact (c.contMDiffAt_chart hx).continuousAt.continuousWithinAt
  isOpen_image c U hU hs := by
    have e : c.chart '' U = proj '' (c.domain ∩ c.map ⁻¹' U) := by
      ext m
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hs hr
        exact ⟨x, ⟨hx, hr⟩, (c.chart_map hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨c.map x, hx.2, c.chart_map hx.1⟩
    rw [e]
    exact Manifold.FlatTorus.isOpenMap_proj _
      (c.contDiffOn_map.continuousOn.isOpen_inter_preimage c.isOpen_domain hU)
  chart_eq_iff c := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [c.chart_map hx, c.chart_map hy, ← c.map_eq_iff x hx y hy]
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, h⟩
      simpa [mem_signGroup_empty.1 hs] using h.symm
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨.ball (Manifold.FlatTorus.lift p), _, ⟨Manifold.FlatTorus.lift p,
    Metric.mem_ball_self (by norm_num), rfl⟩, (Sheet.chart_map _ (Metric.mem_ball_self
      (by norm_num))).trans (Manifold.FlatTorus.proj_lift p)⟩
  contMDiffAt_chart c := by
    rintro _ ⟨x, hx, rfl⟩ -
    exact c.contMDiffAt_chart hx
  bijective_mfderiv c := by
    rintro _ ⟨x, hx, rfl⟩ -
    have h := mfderiv_comp x ((c.contMDiffAt_chart hx).mdifferentiableAt (by simp))
      (c.differentiableAt_map hx).mdifferentiableAt
    rw [(show (c.chart ∘ c.map : Coord 3 → Torus) =ᶠ[𝓝 x] proj by
      filter_upwards [c.isOpen_domain.mem_nhds hx] with y hy using c.chart_map hy).mfderiv_eq,
      Manifold.FlatTorus.mfderiv_proj] at h
    let D : Coord 3 →ₗ[ℝ] Coord 3 := (mfderiv (𝓡 3) (𝓡 3) c.chart (c.map x)).toLinearMap
    have hs : Surjective D := fun v => ⟨_, (DFunLike.congr_fun h v).symm⟩
    exact ⟨(LinearMap.injective_iff_surjective (f := D)).2 hs, hs⟩
  exists_lift c c' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [c.chart_map hx, c'.chart_map hy] at h
    obtain ⟨U, g, hU, hxU, hUd, hgx, hg, he⟩ := c.exists_chart_eq hx
    have hg' : ContDiffOn ℝ ∞ (fun r => g r + (y - x)) U := hg.add contDiffOn_const
    refine ⟨U ∩ (fun r => g r + (y - x)) ⁻¹' c'.domain, fun r => c'.map (g r + (y - x)),
      hg'.continuousOn.isOpen_inter_preimage hU c'.isOpen_domain, ⟨hxU, ?_⟩,
      inter_subset_left.trans hUd, ?_, fun r hr => ⟨_, hr.2, rfl⟩,
      c'.contDiffOn_map.comp (hg'.mono inter_subset_left) fun r hr => hr.2, fun r hr => ?_⟩
    · rw [mem_preimage, hgx]
      simpa using hy
    · simp [hgx]
    · rw [c'.chart_map hr.2, he hr.1]
      exact Manifold.FlatTorus.exists_translation h (g r)

theorem isOriented_atlas : atlas.IsOriented := by
  rintro c c' U ψ hψ r hr
  obtain ⟨x, hx, rfl⟩ := hψ.2.1 hr
  obtain ⟨y, hy, hyr⟩ := hψ.2.2.1 hr
  have hxy : (proj x : Torus) = proj y := by
    rw [← c.chart_map hx, ← c'.chart_map hy, hyr]
    exact (hψ.2.2.2.2 _ hr).symm
  have hc := c.differentiableAt_map hx
  have hy' : x + (y - x) ∈ c'.domain := by simpa using hy
  have he : ψ ∘ c.map =ᶠ[𝓝 x] fun z => c'.map (z + (y - x)) := by
    filter_upwards [c.isOpen_domain.mem_nhds hx, hc.continuousAt.preimage_mem_nhds
      (hψ.1.mem_nhds hr), (continuous_add_const (y - x)).continuousAt.preimage_mem_nhds
      (c'.isOpen_domain.mem_nhds hy')] with z hz hzU hzy
    obtain ⟨q, hq, e⟩ := hψ.2.2.1 hzU
    rw [comp_apply, ← e, c'.map_eq_iff q hq _ hzy, ← c'.chart_map hq, e]
    exact (hψ.2.2.2.2 _ hzU).trans ((c.chart_map hz).trans
      (Manifold.FlatTorus.exists_translation hxy z).symm)
  have h := congrArg Matrix.det (jacobian_comp (hψ.differentiableAt hr) hc)
  rw [Matrix.det_mul, jacobian, he.fderiv_eq, fderiv_comp_add_right] at h
  exact pos_of_mul_pos_left (h ▸ c'.det_pos _ hy') (c.det_pos x hx).le

/-- The balls of radius one half are among these charts. -/
theorem isRestriction_atlas :
    InstantonFloer.Admissible.TorusModel.atlas.IsRestriction atlas Sheet.ball := fun u =>
  ⟨fun x hx => ⟨x, hx, rfl⟩, fun _ hx => ((Sheet.ball u).chart_map hx).symm⟩

/-- Space wound round a line: the first coordinate becomes the angle round the line and the third
the logarithm of the distance from it. -/
def wind (x : Coord 3) : Coord 3 :=
  !₂[x 1, exp (x 2) * sin (2 * π * x 0), exp (x 2) * cos (2 * π * x 0)]

theorem contDiff_wind : ContDiff ℝ ∞ wind := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [wind] <;> fun_prop

theorem det_jacobian_wind (x : Coord 3) : (jacobian wind x).det = -(2 * π * exp (x 2) ^ 2) := by
  have hp : ∀ m : Fin 3, HasFDerivAt (fun y : Coord 3 => y m)
      (EuclideanSpace.proj m : Coord 3 →L[ℝ] ℝ) x := fun m =>
    (EuclideanSpace.proj m : Coord 3 →L[ℝ] ℝ).hasFDerivAt
  have h (a b : Fin 3) (L : Coord 3 →L[ℝ] ℝ) (hL : HasFDerivAt (fun y => wind y a) L x) :
      jacobian wind x a b = L (EuclideanSpace.single b 1) := by
    rw [← hL.fderiv]
    exact (DFunLike.congr_fun ((EuclideanSpace.proj a : Coord 3 →L[ℝ] ℝ).hasFDerivAt.comp x
      (contDiff_wind.differentiable (by simp) x).hasFDerivAt).fderiv _).symm
  have h0 := fun b => h 0 b _ (hp 1)
  have h1 := fun b => h 1 b _ ((hp 2).exp.mul ((hp 0).const_mul (2 * π)).sin)
  have h2 := fun b => h 2 b _ ((hp 2).exp.mul ((hp 0).const_mul (2 * π)).cos)
  simp only [Matrix.det_fin_three, h0, h1, h2]
  simp
  linear_combination (-(2 * π * exp (x 2) ^ 2)) * sin_sq_add_cos_sq (2 * π * x 0)

/-- Polar coordinates determine the logarithm of the distance, and the angle up to full turns. -/
theorem polar_eq_iff {a b r s : ℝ} :
    exp r * sin (2 * π * a) = exp s * sin (2 * π * b) ∧
      exp r * cos (2 * π * a) = exp s * cos (2 * π * b) ↔ (∃ n : ℤ, b - a = n) ∧ r = s := by
  have h : ∀ a r : ℝ, Complex.exp ⟨r, 2 * π * a⟩ =
      ⟨exp r * cos (2 * π * a), exp r * sin (2 * π * a)⟩ := fun a r =>
    Complex.ext (Complex.exp_re _) (Complex.exp_im _)
  have h' := Complex.exp_eq_exp_iff_exists_int (x := ⟨s, 2 * π * b⟩) (y := ⟨r, 2 * π * a⟩)
  rw [h, h, Complex.mk.injEq] at h'
  rw [and_comm, eq_comm, eq_comm (a := exp r * _), h', ← exists_and_right]
  refine exists_congr fun n => ?_
  have e : 2 * π * b = 2 * π * a + n * (2 * π) ↔ b - a = n := by
    rw [show 2 * π * a + n * (2 * π) = 2 * π * (a + n) by ring, mul_right_inj' two_pi_pos.ne',
      sub_eq_iff_eq_add']
  rw [← e, and_comm, eq_comm (a := r)]
  simp [Complex.ext_iff]

/-- The slab about the torus where the third coordinate is an integer, wound round a line and then
round another: the neighbourhood of a torus in space. -/
def slab : Sheet where
  domain := {x | |x 2| < 1 / 2}
  map := wind ∘ wind
  isOpen_domain := isOpen_lt (by fun_prop) continuous_const
  contDiffOn_map := (contDiff_wind.comp contDiff_wind).contDiffOn
  det_pos x _ := by
    have hd := contDiff_wind.differentiable (by simp)
    rw [jacobian_comp (hd _) (hd _), Matrix.det_mul, det_jacobian_wind, det_jacobian_wind]
    have := pi_pos
    rw [neg_mul_neg]
    positivity
  map_eq_iff x hx y hy := by
    have key : (wind ∘ wind) x = (wind ∘ wind) y ↔
        (∃ n : ℤ, y 1 - x 1 = n) ∧ (∃ n : ℤ, y 0 - x 0 = n) ∧ x 2 = y 2 := by
      rw [← polar_eq_iff]
      simp only [comp_apply, wind, PiLp.ext_iff, Fin.forall_fin_succ]
      simp [polar_eq_iff (r := exp (x 2) * cos (2 * π * x 0)), and_left_comm]
    rw [key, proj_eq_proj_iff]
    have h2 : (∃ n : ℤ, y 2 - x 2 = n) ↔ x 2 = y 2 := by
      refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
      have h : |(n : ℝ)| < 1 := by
        rw [← hn, ← add_halves (1 : ℝ)]
        exact (abs_sub _ _).trans_lt (add_lt_add hy hx)
      obtain rfl := Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast h)
      linarith [show y 2 - x 2 = 0 by simpa using hn]
    simpa [Fin.forall_fin_succ, h2] using and_left_comm

/-- The neighbourhood of the torus in space is not convex. -/
theorem not_convex_domain_slab : ¬ Convex ℝ (atlas.domain slab) := fun h => by
  have h0 : ∀ a : ℝ, slab.map !₂[0, a, 0] ∈ atlas.domain slab := fun a =>
    ⟨_, by simp [slab], rfl⟩
  obtain ⟨x, -, hx⟩ := h (h0 0) (h0 (1 / 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 := congrArg (fun y : Coord 3 => y 1) hx
  have h2 := congrArg (fun y : Coord 3 => y 2) hx
  have hpi : 2 * π * 2⁻¹ = π := by ring
  simp [slab, wind, hpi] at h1 h2
  simpa [h1, h2] using sin_sq_add_cos_sq (2 * π * x 1)

/-- **With all positive charts of the three-torus the third coordinate circle marks no
connection.** -/
theorem isEmpty_markedConnection : IsEmpty (MarkedConnection atlas univ dualCircle) := by
  refine WideChart.isEmpty_markedConnection (i := slab) isOriented_atlas
    TwistedTorus.contMDiff_thirdPhase (fun m => Manifold.FlatTorus.norm_torusPhase _ m)
    (fun m _ => TwistedTorus.angularForm_thirdPhase_ne_zero m)
    TwistedTorus.isTransverseCurve_dualCircle ?_ ?_ fun m hm => ?_
  · rw [TwistedTorus.dualCircle_inter_thirdPhase, ncard_singleton]
    exact odd_one
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    exact (slab.map_eq_iff x hx y hy).2 (by rwa [← slab.chart_map hx, ← slab.chart_map hy])
  · obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective m
    obtain ⟨n, hn⟩ := (TwistedTorus.thirdPhase_proj_eq_one z).1 hm
    have hz : z - EuclideanSpace.single 2 (n : ℝ) ∈ slab.domain := by simp [slab, hn]
    refine ⟨_, ⟨_, hz, rfl⟩, (slab.chart_map hz).trans (proj_eq_proj_iff.2 fun i => ?_)⟩
    by_cases hi : i = 2
    · exact ⟨n, by simp [hi]⟩
    · exact ⟨0, by simp [hi]⟩

end GaugeAnalysis.WideTorus

end
